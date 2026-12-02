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
def q11EdgeS001G008082F02U : Rat := ((6137068225456785035549 : Rat) / 1251731307114131005000)
def q11EdgeS001G008082F02LogArgument : Rat := ((37674955338457810484005804229751501193731401 : Rat) / 1566831265209650953128772956302310025000000)
def q11EdgeS001G008082F02AtanArgument : Rat := ((6137068225456785035549 : Rat) / 106531378225000000000)
theorem q11EdgeS001G008082F02U_exact : q11EdgeS001G008082X + frequencyEdge 2 = q11EdgeS001G008082F02U := by
  have hBridge1 : q11EdgeS001G008082X = N3.frac (3007739957671457523049) (1251731307114131005000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007739957671457523049 : Int) * 2 + (5 : Int) * 1251731307114131005000) * (1251731307114131005000 : Int) = (6137068225456785035549 : Int) * 1251731307114131005000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G008082X + frequencyEdge 2) = N3.frac (6137068225456785035549) (1251731307114131005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G008082F02U = N3.frac (6137068225456785035549) (1251731307114131005000) := rfl
  have hInt9 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6137068225456785035549 : Int) * 1251731307114131005000 = (6137068225456785035549 : Int) * 1251731307114131005000 := rfl
  have hBridge12 : (q11EdgeS001G008082X + frequencyEdge 2) = q11EdgeS001G008082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G008082F02LogArgument_exact : q11EdgeS001G008082F02U ^ 2 + q11EdgeS001G008082Y ^ 2 = q11EdgeS001G008082F02LogArgument := by
  have hBridge1 : q11EdgeS001G008082F02U = N3.frac (6137068225456785035549) (1251731307114131005000) := rfl
  have hInt2 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6137068225456785035549 : Int) * (6137068225456785035549 : Int) * (1566831265209650953128772956302310025000000 : Int) = (37663606403911292479855179229751501193731401 : Int) * 1251731307114131005000 * 1251731307114131005000 := rfl
  have hBridge6 : (q11EdgeS001G008082F02U * q11EdgeS001G008082F02U) = N3.frac (37663606403911292479855179229751501193731401) (1566831265209650953128772956302310025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F02U ^ 2) = (q11EdgeS001G008082F02U * q11EdgeS001G008082F02U) := pow_two q11EdgeS001G008082F02U
  have hBridge8 : (q11EdgeS001G008082F02U ^ 2) = N3.frac (37663606403911292479855179229751501193731401) (1566831265209650953128772956302310025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((37663606403911292479855179229751501193731401 : Int) * 62673250608386038125150918252092401 + (453957381860720166025000000000000 : Int) * 1566831265209650953128772956302310025000000) * (1566831265209650953128772956302310025000000 : Int) = (37674955338457810484005804229751501193731401 : Int) * 1566831265209650953128772956302310025000000 * 62673250608386038125150918252092401 := rfl
  have hBridge21 : ((q11EdgeS001G008082F02U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = N3.frac (37674955338457810484005804229751501193731401) (1566831265209650953128772956302310025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G008082F02LogArgument = N3.frac (37674955338457810484005804229751501193731401) (1566831265209650953128772956302310025000000) := rfl
  have hInt23 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37674955338457810484005804229751501193731401 : Int) * 1566831265209650953128772956302310025000000 = (37674955338457810484005804229751501193731401 : Int) * 1566831265209650953128772956302310025000000 := rfl
  have hBridge26 : ((q11EdgeS001G008082F02U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = q11EdgeS001G008082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G008082F02AtanArgument_exact : q11EdgeS001G008082F02U / q11EdgeS001G008082Y = q11EdgeS001G008082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G008082F02U = N3.frac (6137068225456785035549) (1251731307114131005000) := rfl
  have hBridge2 : q11EdgeS001G008082Y = N3.frac (21306275645000000) (250346261422826201) := rfl
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21306275645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6137068225456785035549 : Int) * 250346261422826201 * (106531378225000000000 : Int) = (6137068225456785035549 : Int) * 1251731307114131005000 * (21306275645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G008082F02U / q11EdgeS001G008082Y) = N3.frac (6137068225456785035549) (106531378225000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G008082F02AtanArgument = N3.frac (6137068225456785035549) (106531378225000000000) := rfl
  have hInt10 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6137068225456785035549 : Int) * 106531378225000000000 = (6137068225456785035549 : Int) * 106531378225000000000 := rfl
  have hBridge13 : (q11EdgeS001G008082F02U / q11EdgeS001G008082Y) = q11EdgeS001G008082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G008082F02LogK : Int := 5
def q11EdgeS001G008082F02LogDown : Rat := ((826190820415 : Rat) / 1099511627776)
def q11EdgeS001G008082F02LogUp : Rat := ((12909231569 : Rat) / 17179869184)
def q11EdgeS001G008082F02LogY : Rat := ((-273320807361 : Rat) / 1925702448191)
theorem q11EdgeS001G008082F02LogK_exact : logRed q11EdgeS001G008082F02LogArgument = q11EdgeS001G008082F02LogK := by
  have hBridge1 : q11EdgeS001G008082F02LogArgument = N3.frac (37674955338457810484005804229751501193731401) (1566831265209650953128772956302310025000000) := rfl
  have hInt2 : (1566831265209650953128772956302310025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-101498405988246505743750576703827441771399 : Int) * 37674955338457810484005804229751501193731401 + (2440561404051494891935902191035256639067922 : Int) * 1566831265209650953128772956302310025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G008082F02LogArgument.num = (37674955338457810484005804229751501193731401 : Int) ∧ q11EdgeS001G008082F02LogArgument.den = (1566831265209650953128772956302310025000000 : Nat) := N3.canonical hInt2 (-101498405988246505743750576703827441771399) (2440561404051494891935902191035256639067922) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 37674955338457810484005804229751501193731401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37674955338457810484005804229751501193731401 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37674955338457810484005804229751501193731401 = 144 := N3.log2 hInt5 hInt6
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
  have hInt21 : (37674955338457810484005804229751501193731401 : Int) * 1 * (25069300243354415250060367300836960400000000 : Int) = (37674955338457810484005804229751501193731401 : Int) * 1566831265209650953128772956302310025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G008082F02LogArgument / pow2z (4 : Int)) = N3.frac (37674955338457810484005804229751501193731401) (25069300243354415250060367300836960400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25069300243354415250060367300836960400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25069300243354415250060367300836960399999999 rfl
  have hInt41 : (4 : Int) * 25069300243354415250060367300836960400000000 < (37674955338457810484005804229751501193731401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12747665041955770451775943485906661981194202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G008082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G008082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G008082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37674955338457810484005804229751501193731401 : Int) - (Nat.log2 1566831265209650953128772956302310025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G008082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G008082F02LogDown_exact : rdn (q11EdgeS001G008082F02LogArgument / pow2z q11EdgeS001G008082F02LogK) = q11EdgeS001G008082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G008082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G008082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F02LogArgument = N3.frac (37674955338457810484005804229751501193731401) (1566831265209650953128772956302310025000000) := rfl
  have hInt10 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50138600486708830500120734601673920800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37674955338457810484005804229751501193731401 : Int) * 1 * (50138600486708830500120734601673920800000000 : Int) = (37674955338457810484005804229751501193731401 : Int) * 1566831265209650953128772956302310025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F02LogArgument / pow2z q11EdgeS001G008082F02LogK) = N3.frac (37674955338457810484005804229751501193731401) (50138600486708830500120734601673920800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50138600486708830500120734601673920800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826190820415 : Int) * 50138600486708830500120734601673920800000000 ≤ (37674955338457810484005804229751501193731401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1961244650215744576604107437486708834994176 rfl
  have hInt18 : (37674955338457810484005804229751501193731401 : Int) * 1099511627776 < ((826190820415 : Int)+1) * 50138600486708830500120734601673920800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48177355836493085923516627164187211965005823 rfl
  have hBridge19 : (rdn (q11EdgeS001G008082F02LogArgument / pow2z q11EdgeS001G008082F02LogK)) = N3.frac (826190820415) 1099511627776 := root129_rdn_cert (826190820415 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082F02LogDown = N3.frac (826190820415) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826190820415 : Int) * 1099511627776 = (826190820415 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G008082F02LogArgument / pow2z q11EdgeS001G008082F02LogK)) = q11EdgeS001G008082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082F02LogUp_exact : rup (q11EdgeS001G008082F02LogArgument / pow2z q11EdgeS001G008082F02LogK) = q11EdgeS001G008082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G008082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G008082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F02LogArgument = N3.frac (37674955338457810484005804229751501193731401) (1566831265209650953128772956302310025000000) := rfl
  have hInt10 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50138600486708830500120734601673920800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37674955338457810484005804229751501193731401 : Int) * 1 * (50138600486708830500120734601673920800000000 : Int) = (37674955338457810484005804229751501193731401 : Int) * 1566831265209650953128772956302310025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F02LogArgument / pow2z q11EdgeS001G008082F02LogK) = N3.frac (37674955338457810484005804229751501193731401) (50138600486708830500120734601673920800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50138600486708830500120734601673920800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826190820416 : Int)-1) * 50138600486708830500120734601673920800000000 < (37674955338457810484005804229751501193731401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1961244650215744576604107437486708834994175 rfl
  have hInt18 : (37674955338457810484005804229751501193731401 : Int) * 1099511627776 ≤ (826190820416 : Int) * 50138600486708830500120734601673920800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48177355836493085923516627164187211965005824 rfl
  have hBridge19 : (rup (q11EdgeS001G008082F02LogArgument / pow2z q11EdgeS001G008082F02LogK)) = N3.frac (826190820416) 1099511627776 := root129_rup_cert (826190820416 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082F02LogUp = N3.frac (12909231569) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826190820416 : Int) * 17179869184 = (12909231569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G008082F02LogArgument / pow2z q11EdgeS001G008082F02LogK)) = q11EdgeS001G008082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082F02LogY_exact : logCoordinate q11EdgeS001G008082F02LogDown = q11EdgeS001G008082F02LogY := by
  have hBridge1 : q11EdgeS001G008082F02LogDown = N3.frac (826190820415) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((826190820415 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-273320807361 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G008082F02LogDown - (1 : Rat)) = N3.frac (-273320807361) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((826190820415 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1925702448191 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G008082F02LogDown + (1 : Rat)) = N3.frac (1925702448191) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-273320807361 : Int) * 1099511627776 * (1925702448191 : Int) = (-273320807361 : Int) * 1099511627776 * (1925702448191 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G008082F02LogDown - (1 : Rat)) / (q11EdgeS001G008082F02LogDown + (1 : Rat))) = N3.frac (-273320807361) (1925702448191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G008082F02LogDown = ((q11EdgeS001G008082F02LogDown - (1 : Rat)) / (q11EdgeS001G008082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G008082F02LogDown = N3.frac (-273320807361) (1925702448191) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G008082F02LogY = N3.frac (-273320807361) (1925702448191) := rfl
  have hInt23 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-273320807361 : Int) * 1925702448191 = (-273320807361 : Int) * 1925702448191 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G008082F02LogDown = q11EdgeS001G008082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G008082F02LogH0 : Rat := ((38832609648956061941233552284001414372883676685222746936518456928724475621733633225527223800740281182050797641916533239150996 : Rat) / 38570433039835141310461684797935724025563364478350834968277230116483123102392573004486375939407336113507220993698840628752055)
def q11EdgeS001G008082F02LogH1 : Rat := ((10528580137505544455422615906714468817593032416210189854996294358795703869760299043775317772333552663 : Rat) / 31203075683104725245068875526739171602496431277102768089875080452163664444269843876843824489651852965)
def q11EdgeS001G008082F02LogH2 : Rat := ((569154973777398350560728736040093041980237109466069913002524486449950765216 : Rat) / 2804773430351587077961637780374066349875145103156581256173799326009340835255)
def q11EdgeS001G008082F02LogH3 : Rat := ((153678012682278069426744065029339012933306199801911 : Rat) / 1058881730669780605883876915087259545629225612542797)
def q11EdgeS001G008082F02LogH4 : Rat := ((41463967482285141276956180 : Rat) / 367124661977912292878075619)
def q11EdgeS001G008082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082F02LogP1 : Rat := ((74704263736468871784321 : Rat) / 3708329918968811039172481)
def q11EdgeS001G008082F02LogP2 : Rat := ((5580727020407898120564789628116644358341431041 : Rat) / 13751710787919228647842557338795578514665267695361)
def q11EdgeS001G008082F02LogP3 : Rat := ((416904103173789720931957838627213556414075801093535554068334246508161 : Rat) / 50995880551847037781120686915892115452275365511937841021341805927442560641)
def q11EdgeS001G008082F02LogP4 : Rat := ((31144514076310816525852659153252905419980717264931145150992602815600969669274008511758343681 : Rat) / 189109549594574092394356821374176797590887462285471321756818669407052511783453599253598936300920321)
def q11EdgeS001G008082F02LogP5 : Rat := ((2326627993500890451543574665362988479325631669349508662029670619827902762157205102697074469063529328526870025225601 : Rat) / 701280600724275296553848814507922255010242990515469726695949638481511329134410418263388653443769747518313108976342556886401)
def q11EdgeS001G008082F02LogP6 : Rat := ((173809031243141904461719280595002222774703006535334017989879333052584735880917349094563149284162011253098717437218378558226113821439601921 : Rat) / 2600579833258250938618146738758451663129752309161144035080054426542720291964270660000926431157875465781623790413184902374854577951497298334962330881)
theorem q11EdgeS001G008082F02LogH6_exact : hsum (q11EdgeS001G008082F02LogY ^ 2) 6 0 = q11EdgeS001G008082F02LogH6 := by
  have hBridge1 : q11EdgeS001G008082F02LogY = N3.frac (-273320807361) (1925702448191) := rfl
  have hInt2 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273320807361 : Int) * (-273320807361 : Int) * (3708329918968811039172481 : Int) = (74704263736468871784321 : Int) * 1925702448191 * 1925702448191 := rfl
  have hBridge6 : (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogY) = N3.frac (74704263736468871784321) (3708329918968811039172481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F02LogY ^ 2) = (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogY) := pow_two q11EdgeS001G008082F02LogY
  have hBridge8 : (q11EdgeS001G008082F02LogY ^ 2) = N3.frac (74704263736468871784321) (3708329918968811039172481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G008082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G008082F02LogH5_exact : hsum (q11EdgeS001G008082F02LogY ^ 2) 5 1 = q11EdgeS001G008082F02LogH5 := by
  have hBridge1 : q11EdgeS001G008082F02LogY = N3.frac (-273320807361) (1925702448191) := rfl
  have hInt2 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273320807361 : Int) * (-273320807361 : Int) * (3708329918968811039172481 : Int) = (74704263736468871784321 : Int) * 1925702448191 * 1925702448191 := rfl
  have hBridge6 : (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogY) = N3.frac (74704263736468871784321) (3708329918968811039172481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F02LogY ^ 2) = (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogY) := pow_two q11EdgeS001G008082F02LogY
  have hBridge8 : (q11EdgeS001G008082F02LogY ^ 2) = N3.frac (74704263736468871784321) (3708329918968811039172481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74704263736468871784321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3708329918968811039172481 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G008082F02LogY ^ 2) * q11EdgeS001G008082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082F02LogY ^ 2) * q11EdgeS001G008082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082F02LogY ^ 2) * q11EdgeS001G008082F02LogH6)) = q11EdgeS001G008082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F02LogY ^ 2) 5 0 q11EdgeS001G008082F02LogH6 q11EdgeS001G008082F02LogH5 q11EdgeS001G008082F02LogH6_exact hBridge32
theorem q11EdgeS001G008082F02LogH4_exact : hsum (q11EdgeS001G008082F02LogY ^ 2) 4 2 = q11EdgeS001G008082F02LogH4 := by
  have hBridge1 : q11EdgeS001G008082F02LogY = N3.frac (-273320807361) (1925702448191) := rfl
  have hInt2 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273320807361 : Int) * (-273320807361 : Int) * (3708329918968811039172481 : Int) = (74704263736468871784321 : Int) * 1925702448191 * 1925702448191 := rfl
  have hBridge6 : (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogY) = N3.frac (74704263736468871784321) (3708329918968811039172481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F02LogY ^ 2) = (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogY) := pow_two q11EdgeS001G008082F02LogY
  have hBridge8 : (q11EdgeS001G008082F02LogY ^ 2) = N3.frac (74704263736468871784321) (3708329918968811039172481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F02LogH4 = N3.frac (41463967482285141276956180) (367124661977912292878075619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40791629108656921430897291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74704263736468871784321 : Int) * (1 : Int) * (40791629108656921430897291 : Int) = (74704263736468871784321 : Int) * 3708329918968811039172481 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G008082F02LogY ^ 2) * q11EdgeS001G008082F02LogH5) = N3.frac (74704263736468871784321) (40791629108656921430897291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40791629108656921430897291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (367124661977912292878075619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40791629108656921430897291 + (74704263736468871784321 : Int) * 9) * (367124661977912292878075619 : Int) = (41463967482285141276956180 : Int) * 9 * 40791629108656921430897291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082F02LogY ^ 2) * q11EdgeS001G008082F02LogH5)) = N3.frac (41463967482285141276956180) (367124661977912292878075619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (367124661977912292878075619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (367124661977912292878075619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41463967482285141276956180 : Int) * 367124661977912292878075619 = (41463967482285141276956180 : Int) * 367124661977912292878075619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082F02LogY ^ 2) * q11EdgeS001G008082F02LogH5)) = q11EdgeS001G008082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F02LogY ^ 2) 4 1 q11EdgeS001G008082F02LogH5 q11EdgeS001G008082F02LogH4 q11EdgeS001G008082F02LogH5_exact hBridge32
theorem q11EdgeS001G008082F02LogH3_exact : hsum (q11EdgeS001G008082F02LogY ^ 2) 3 3 = q11EdgeS001G008082F02LogH3 := by
  have hBridge1 : q11EdgeS001G008082F02LogY = N3.frac (-273320807361) (1925702448191) := rfl
  have hInt2 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273320807361 : Int) * (-273320807361 : Int) * (3708329918968811039172481 : Int) = (74704263736468871784321 : Int) * 1925702448191 * 1925702448191 := rfl
  have hBridge6 : (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogY) = N3.frac (74704263736468871784321) (3708329918968811039172481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F02LogY ^ 2) = (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogY) := pow_two q11EdgeS001G008082F02LogY
  have hBridge8 : (q11EdgeS001G008082F02LogY ^ 2) = N3.frac (74704263736468871784321) (3708329918968811039172481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F02LogH3 = N3.frac (153678012682278069426744065029339012933306199801911) (1058881730669780605883876915087259545629225612542797) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F02LogH4 = N3.frac (41463967482285141276956180) (367124661977912292878075619) := rfl
  have hInt19 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (367124661977912292878075619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (151268818667111515126268130726751363661317944648971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74704263736468871784321 : Int) * (41463967482285141276956180 : Int) * (151268818667111515126268130726751363661317944648971 : Int) = (344170573595222042925133471798235610284036450420 : Int) * 3708329918968811039172481 * 367124661977912292878075619 := rfl
  have hBridge23 : ((q11EdgeS001G008082F02LogY ^ 2) * q11EdgeS001G008082F02LogH4) = N3.frac (344170573595222042925133471798235610284036450420) (151268818667111515126268130726751363661317944648971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (151268818667111515126268130726751363661317944648971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1058881730669780605883876915087259545629225612542797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 151268818667111515126268130726751363661317944648971 + (344170573595222042925133471798235610284036450420 : Int) * 7) * (1058881730669780605883876915087259545629225612542797 : Int) = (153678012682278069426744065029339012933306199801911 : Int) * 7 * 151268818667111515126268130726751363661317944648971 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082F02LogY ^ 2) * q11EdgeS001G008082F02LogH4)) = N3.frac (153678012682278069426744065029339012933306199801911) (1058881730669780605883876915087259545629225612542797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1058881730669780605883876915087259545629225612542797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1058881730669780605883876915087259545629225612542797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153678012682278069426744065029339012933306199801911 : Int) * 1058881730669780605883876915087259545629225612542797 = (153678012682278069426744065029339012933306199801911 : Int) * 1058881730669780605883876915087259545629225612542797 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082F02LogY ^ 2) * q11EdgeS001G008082F02LogH4)) = q11EdgeS001G008082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F02LogY ^ 2) 3 2 q11EdgeS001G008082F02LogH4 q11EdgeS001G008082F02LogH3 q11EdgeS001G008082F02LogH4_exact hBridge32
theorem q11EdgeS001G008082F02LogH2_exact : hsum (q11EdgeS001G008082F02LogY ^ 2) 2 4 = q11EdgeS001G008082F02LogH2 := by
  have hBridge1 : q11EdgeS001G008082F02LogY = N3.frac (-273320807361) (1925702448191) := rfl
  have hInt2 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273320807361 : Int) * (-273320807361 : Int) * (3708329918968811039172481 : Int) = (74704263736468871784321 : Int) * 1925702448191 * 1925702448191 := rfl
  have hBridge6 : (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogY) = N3.frac (74704263736468871784321) (3708329918968811039172481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F02LogY ^ 2) = (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogY) := pow_two q11EdgeS001G008082F02LogY
  have hBridge8 : (q11EdgeS001G008082F02LogY ^ 2) = N3.frac (74704263736468871784321) (3708329918968811039172481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F02LogH2 = N3.frac (569154973777398350560728736040093041980237109466069913002524486449950765216) (2804773430351587077961637780374066349875145103156581256173799326009340835255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F02LogH3 = N3.frac (153678012682278069426744065029339012933306199801911) (1058881730669780605883876915087259545629225612542797) := rfl
  have hInt19 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1058881730669780605883876915087259545629225612542797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (560954686070317415592327556074813269975029020631316251234759865201868167051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74704263736468871784321 : Int) * (153678012682278069426744065029339012933306199801911 : Int) * (560954686070317415592327556074813269975029020631316251234759865201868167051 : Int) = (1640057541416186993680235993055954401041617766950732353552924249616519633 : Int) * 3708329918968811039172481 * 1058881730669780605883876915087259545629225612542797 := rfl
  have hBridge23 : ((q11EdgeS001G008082F02LogY ^ 2) * q11EdgeS001G008082F02LogH3) = N3.frac (1640057541416186993680235993055954401041617766950732353552924249616519633) (560954686070317415592327556074813269975029020631316251234759865201868167051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (560954686070317415592327556074813269975029020631316251234759865201868167051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2804773430351587077961637780374066349875145103156581256173799326009340835255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 560954686070317415592327556074813269975029020631316251234759865201868167051 + (1640057541416186993680235993055954401041617766950732353552924249616519633 : Int) * 5) * (2804773430351587077961637780374066349875145103156581256173799326009340835255 : Int) = (569154973777398350560728736040093041980237109466069913002524486449950765216 : Int) * 5 * 560954686070317415592327556074813269975029020631316251234759865201868167051 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082F02LogY ^ 2) * q11EdgeS001G008082F02LogH3)) = N3.frac (569154973777398350560728736040093041980237109466069913002524486449950765216) (2804773430351587077961637780374066349875145103156581256173799326009340835255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2804773430351587077961637780374066349875145103156581256173799326009340835255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2804773430351587077961637780374066349875145103156581256173799326009340835255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (569154973777398350560728736040093041980237109466069913002524486449950765216 : Int) * 2804773430351587077961637780374066349875145103156581256173799326009340835255 = (569154973777398350560728736040093041980237109466069913002524486449950765216 : Int) * 2804773430351587077961637780374066349875145103156581256173799326009340835255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082F02LogY ^ 2) * q11EdgeS001G008082F02LogH3)) = q11EdgeS001G008082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F02LogY ^ 2) 2 3 q11EdgeS001G008082F02LogH3 q11EdgeS001G008082F02LogH2 q11EdgeS001G008082F02LogH3_exact hBridge32
theorem q11EdgeS001G008082F02LogH1_exact : hsum (q11EdgeS001G008082F02LogY ^ 2) 1 5 = q11EdgeS001G008082F02LogH1 := by
  have hBridge1 : q11EdgeS001G008082F02LogY = N3.frac (-273320807361) (1925702448191) := rfl
  have hInt2 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273320807361 : Int) * (-273320807361 : Int) * (3708329918968811039172481 : Int) = (74704263736468871784321 : Int) * 1925702448191 * 1925702448191 := rfl
  have hBridge6 : (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogY) = N3.frac (74704263736468871784321) (3708329918968811039172481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F02LogY ^ 2) = (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogY) := pow_two q11EdgeS001G008082F02LogY
  have hBridge8 : (q11EdgeS001G008082F02LogY ^ 2) = N3.frac (74704263736468871784321) (3708329918968811039172481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F02LogH1 = N3.frac (10528580137505544455422615906714468817593032416210189854996294358795703869760299043775317772333552663) (31203075683104725245068875526739171602496431277102768089875080452163664444269843876843824489651852965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F02LogH2 = N3.frac (569154973777398350560728736040093041980237109466069913002524486449950765216) (2804773430351587077961637780374066349875145103156581256173799326009340835255) := rfl
  have hInt19 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2804773430351587077961637780374066349875145103156581256173799326009340835255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10401025227701575081689625175579723867498810425700922696625026817387888148089947958947941496550617655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74704263736468871784321 : Int) * (569154973777398350560728736040093041980237109466069913002524486449950765216 : Int) * (10401025227701575081689625175579723867498810425700922696625026817387888148089947958947941496550617655 : Int) = (42518303267989791244330243711581650031407330169755719457089180469271907223450361609125425260978336 : Int) * 3708329918968811039172481 * 2804773430351587077961637780374066349875145103156581256173799326009340835255 := rfl
  have hBridge23 : ((q11EdgeS001G008082F02LogY ^ 2) * q11EdgeS001G008082F02LogH2) = N3.frac (42518303267989791244330243711581650031407330169755719457089180469271907223450361609125425260978336) (10401025227701575081689625175579723867498810425700922696625026817387888148089947958947941496550617655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10401025227701575081689625175579723867498810425700922696625026817387888148089947958947941496550617655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31203075683104725245068875526739171602496431277102768089875080452163664444269843876843824489651852965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10401025227701575081689625175579723867498810425700922696625026817387888148089947958947941496550617655 + (42518303267989791244330243711581650031407330169755719457089180469271907223450361609125425260978336 : Int) * 3) * (31203075683104725245068875526739171602496431277102768089875080452163664444269843876843824489651852965 : Int) = (10528580137505544455422615906714468817593032416210189854996294358795703869760299043775317772333552663 : Int) * 3 * 10401025227701575081689625175579723867498810425700922696625026817387888148089947958947941496550617655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082F02LogY ^ 2) * q11EdgeS001G008082F02LogH2)) = N3.frac (10528580137505544455422615906714468817593032416210189854996294358795703869760299043775317772333552663) (31203075683104725245068875526739171602496431277102768089875080452163664444269843876843824489651852965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31203075683104725245068875526739171602496431277102768089875080452163664444269843876843824489651852965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31203075683104725245068875526739171602496431277102768089875080452163664444269843876843824489651852965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10528580137505544455422615906714468817593032416210189854996294358795703869760299043775317772333552663 : Int) * 31203075683104725245068875526739171602496431277102768089875080452163664444269843876843824489651852965 = (10528580137505544455422615906714468817593032416210189854996294358795703869760299043775317772333552663 : Int) * 31203075683104725245068875526739171602496431277102768089875080452163664444269843876843824489651852965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082F02LogY ^ 2) * q11EdgeS001G008082F02LogH2)) = q11EdgeS001G008082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F02LogY ^ 2) 1 4 q11EdgeS001G008082F02LogH2 q11EdgeS001G008082F02LogH1 q11EdgeS001G008082F02LogH2_exact hBridge32
theorem q11EdgeS001G008082F02LogH0_exact : hsum (q11EdgeS001G008082F02LogY ^ 2) 0 6 = q11EdgeS001G008082F02LogH0 := by
  have hBridge1 : q11EdgeS001G008082F02LogY = N3.frac (-273320807361) (1925702448191) := rfl
  have hInt2 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273320807361 : Int) * (-273320807361 : Int) * (3708329918968811039172481 : Int) = (74704263736468871784321 : Int) * 1925702448191 * 1925702448191 := rfl
  have hBridge6 : (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogY) = N3.frac (74704263736468871784321) (3708329918968811039172481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F02LogY ^ 2) = (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogY) := pow_two q11EdgeS001G008082F02LogY
  have hBridge8 : (q11EdgeS001G008082F02LogY ^ 2) = N3.frac (74704263736468871784321) (3708329918968811039172481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F02LogH0 = N3.frac (38832609648956061941233552284001414372883676685222746936518456928724475621733633225527223800740281182050797641916533239150996) (38570433039835141310461684797935724025563364478350834968277230116483123102392573004486375939407336113507220993698840628752055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F02LogH1 = N3.frac (10528580137505544455422615906714468817593032416210189854996294358795703869760299043775317772333552663) (31203075683104725245068875526739171602496431277102768089875080452163664444269843876843824489651852965) := rfl
  have hInt19 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31203075683104725245068875526739171602496431277102768089875080452163664444269843876843824489651852965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38570433039835141310461684797935724025563364478350834968277230116483123102392573004486375939407336113507220993698840628752055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74704263736468871784321 : Int) * (10528580137505544455422615906714468817593032416210189854996294358795703869760299043775317772333552663 : Int) * (38570433039835141310461684797935724025563364478350834968277230116483123102392573004486375939407336113507220993698840628752055 : Int) = (262176609120920630771867486065690347320312206871911968241226812241352519341060221040847861332945068543576648217692610398941 : Int) * 3708329918968811039172481 * 31203075683104725245068875526739171602496431277102768089875080452163664444269843876843824489651852965 := rfl
  have hBridge23 : ((q11EdgeS001G008082F02LogY ^ 2) * q11EdgeS001G008082F02LogH1) = N3.frac (262176609120920630771867486065690347320312206871911968241226812241352519341060221040847861332945068543576648217692610398941) (38570433039835141310461684797935724025563364478350834968277230116483123102392573004486375939407336113507220993698840628752055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38570433039835141310461684797935724025563364478350834968277230116483123102392573004486375939407336113507220993698840628752055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38570433039835141310461684797935724025563364478350834968277230116483123102392573004486375939407336113507220993698840628752055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38570433039835141310461684797935724025563364478350834968277230116483123102392573004486375939407336113507220993698840628752055 + (262176609120920630771867486065690347320312206871911968241226812241352519341060221040847861332945068543576648217692610398941 : Int) * 1) * (38570433039835141310461684797935724025563364478350834968277230116483123102392573004486375939407336113507220993698840628752055 : Int) = (38832609648956061941233552284001414372883676685222746936518456928724475621733633225527223800740281182050797641916533239150996 : Int) * 1 * 38570433039835141310461684797935724025563364478350834968277230116483123102392573004486375939407336113507220993698840628752055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082F02LogY ^ 2) * q11EdgeS001G008082F02LogH1)) = N3.frac (38832609648956061941233552284001414372883676685222746936518456928724475621733633225527223800740281182050797641916533239150996) (38570433039835141310461684797935724025563364478350834968277230116483123102392573004486375939407336113507220993698840628752055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38570433039835141310461684797935724025563364478350834968277230116483123102392573004486375939407336113507220993698840628752055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38570433039835141310461684797935724025563364478350834968277230116483123102392573004486375939407336113507220993698840628752055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38832609648956061941233552284001414372883676685222746936518456928724475621733633225527223800740281182050797641916533239150996 : Int) * 38570433039835141310461684797935724025563364478350834968277230116483123102392573004486375939407336113507220993698840628752055 = (38832609648956061941233552284001414372883676685222746936518456928724475621733633225527223800740281182050797641916533239150996 : Int) * 38570433039835141310461684797935724025563364478350834968277230116483123102392573004486375939407336113507220993698840628752055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082F02LogY ^ 2) * q11EdgeS001G008082F02LogH1)) = q11EdgeS001G008082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F02LogY ^ 2) 0 5 q11EdgeS001G008082F02LogH1 q11EdgeS001G008082F02LogH0 q11EdgeS001G008082F02LogH1_exact hBridge32
theorem q11EdgeS001G008082F02LogP0_exact : (q11EdgeS001G008082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G008082F02LogP0 := by
  have hBridge1 : q11EdgeS001G008082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G008082F02LogP1_exact : (q11EdgeS001G008082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G008082F02LogP1 := by
  have hBridge1 : q11EdgeS001G008082F02LogP1 = N3.frac (74704263736468871784321) (3708329918968811039172481) := rfl
  have hBridge2 : q11EdgeS001G008082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082F02LogY = N3.frac (-273320807361) (1925702448191) := rfl
  have hInt4 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273320807361 : Int) * (-273320807361 : Int) * (3708329918968811039172481 : Int) = (74704263736468871784321 : Int) * 1925702448191 * 1925702448191 := rfl
  have hBridge8 : (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogY) = N3.frac (74704263736468871784321) (3708329918968811039172481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F02LogY ^ 2) = (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogY) := pow_two q11EdgeS001G008082F02LogY
  have hBridge10 : (q11EdgeS001G008082F02LogY ^ 2) = N3.frac (74704263736468871784321) (3708329918968811039172481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (74704263736468871784321 : Int) * (3708329918968811039172481 : Int) = (74704263736468871784321 : Int) * 1 * 3708329918968811039172481 := rfl
  have hBridge15 : (q11EdgeS001G008082F02LogP0 * (q11EdgeS001G008082F02LogY ^ 2)) = N3.frac (74704263736468871784321) (3708329918968811039172481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74704263736468871784321 : Int) * 3708329918968811039172481 = (74704263736468871784321 : Int) * 3708329918968811039172481 := rfl
  have hBridge19 : (q11EdgeS001G008082F02LogP0 * (q11EdgeS001G008082F02LogY ^ 2)) = q11EdgeS001G008082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F02LogY ^ 2) 0 q11EdgeS001G008082F02LogP0 q11EdgeS001G008082F02LogP1 q11EdgeS001G008082F02LogP0_exact hBridge19
theorem q11EdgeS001G008082F02LogP2_exact : (q11EdgeS001G008082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G008082F02LogP2 := by
  have hBridge1 : q11EdgeS001G008082F02LogP2 = N3.frac (5580727020407898120564789628116644358341431041) (13751710787919228647842557338795578514665267695361) := rfl
  have hBridge2 : q11EdgeS001G008082F02LogP1 = N3.frac (74704263736468871784321) (3708329918968811039172481) := rfl
  have hBridge3 : q11EdgeS001G008082F02LogY = N3.frac (-273320807361) (1925702448191) := rfl
  have hInt4 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273320807361 : Int) * (-273320807361 : Int) * (3708329918968811039172481 : Int) = (74704263736468871784321 : Int) * 1925702448191 * 1925702448191 := rfl
  have hBridge8 : (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogY) = N3.frac (74704263736468871784321) (3708329918968811039172481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F02LogY ^ 2) = (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogY) := pow_two q11EdgeS001G008082F02LogY
  have hBridge10 : (q11EdgeS001G008082F02LogY ^ 2) = N3.frac (74704263736468871784321) (3708329918968811039172481) := hBridge9.trans hBridge8
  have hInt11 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13751710787919228647842557338795578514665267695361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74704263736468871784321 : Int) * (74704263736468871784321 : Int) * (13751710787919228647842557338795578514665267695361 : Int) = (5580727020407898120564789628116644358341431041 : Int) * 3708329918968811039172481 * 3708329918968811039172481 := rfl
  have hBridge15 : (q11EdgeS001G008082F02LogP1 * (q11EdgeS001G008082F02LogY ^ 2)) = N3.frac (5580727020407898120564789628116644358341431041) (13751710787919228647842557338795578514665267695361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13751710787919228647842557338795578514665267695361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13751710787919228647842557338795578514665267695361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5580727020407898120564789628116644358341431041 : Int) * 13751710787919228647842557338795578514665267695361 = (5580727020407898120564789628116644358341431041 : Int) * 13751710787919228647842557338795578514665267695361 := rfl
  have hBridge19 : (q11EdgeS001G008082F02LogP1 * (q11EdgeS001G008082F02LogY ^ 2)) = q11EdgeS001G008082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F02LogY ^ 2) 1 q11EdgeS001G008082F02LogP1 q11EdgeS001G008082F02LogP2 q11EdgeS001G008082F02LogP1_exact hBridge19
theorem q11EdgeS001G008082F02LogP3_exact : (q11EdgeS001G008082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G008082F02LogP3 := by
  have hBridge1 : q11EdgeS001G008082F02LogP3 = N3.frac (416904103173789720931957838627213556414075801093535554068334246508161) (50995880551847037781120686915892115452275365511937841021341805927442560641) := rfl
  have hBridge2 : q11EdgeS001G008082F02LogP2 = N3.frac (5580727020407898120564789628116644358341431041) (13751710787919228647842557338795578514665267695361) := rfl
  have hBridge3 : q11EdgeS001G008082F02LogY = N3.frac (-273320807361) (1925702448191) := rfl
  have hInt4 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273320807361 : Int) * (-273320807361 : Int) * (3708329918968811039172481 : Int) = (74704263736468871784321 : Int) * 1925702448191 * 1925702448191 := rfl
  have hBridge8 : (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogY) = N3.frac (74704263736468871784321) (3708329918968811039172481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F02LogY ^ 2) = (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogY) := pow_two q11EdgeS001G008082F02LogY
  have hBridge10 : (q11EdgeS001G008082F02LogY ^ 2) = N3.frac (74704263736468871784321) (3708329918968811039172481) := hBridge9.trans hBridge8
  have hInt11 : (13751710787919228647842557338795578514665267695361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50995880551847037781120686915892115452275365511937841021341805927442560641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5580727020407898120564789628116644358341431041 : Int) * (74704263736468871784321 : Int) * (50995880551847037781120686915892115452275365511937841021341805927442560641 : Int) = (416904103173789720931957838627213556414075801093535554068334246508161 : Int) * 13751710787919228647842557338795578514665267695361 * 3708329918968811039172481 := rfl
  have hBridge15 : (q11EdgeS001G008082F02LogP2 * (q11EdgeS001G008082F02LogY ^ 2)) = N3.frac (416904103173789720931957838627213556414075801093535554068334246508161) (50995880551847037781120686915892115452275365511937841021341805927442560641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50995880551847037781120686915892115452275365511937841021341805927442560641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50995880551847037781120686915892115452275365511937841021341805927442560641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (416904103173789720931957838627213556414075801093535554068334246508161 : Int) * 50995880551847037781120686915892115452275365511937841021341805927442560641 = (416904103173789720931957838627213556414075801093535554068334246508161 : Int) * 50995880551847037781120686915892115452275365511937841021341805927442560641 := rfl
  have hBridge19 : (q11EdgeS001G008082F02LogP2 * (q11EdgeS001G008082F02LogY ^ 2)) = q11EdgeS001G008082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F02LogY ^ 2) 2 q11EdgeS001G008082F02LogP2 q11EdgeS001G008082F02LogP3 q11EdgeS001G008082F02LogP2_exact hBridge19
theorem q11EdgeS001G008082F02LogP4_exact : (q11EdgeS001G008082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G008082F02LogP4 := by
  have hBridge1 : q11EdgeS001G008082F02LogP4 = N3.frac (31144514076310816525852659153252905419980717264931145150992602815600969669274008511758343681) (189109549594574092394356821374176797590887462285471321756818669407052511783453599253598936300920321) := rfl
  have hBridge2 : q11EdgeS001G008082F02LogP3 = N3.frac (416904103173789720931957838627213556414075801093535554068334246508161) (50995880551847037781120686915892115452275365511937841021341805927442560641) := rfl
  have hBridge3 : q11EdgeS001G008082F02LogY = N3.frac (-273320807361) (1925702448191) := rfl
  have hInt4 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273320807361 : Int) * (-273320807361 : Int) * (3708329918968811039172481 : Int) = (74704263736468871784321 : Int) * 1925702448191 * 1925702448191 := rfl
  have hBridge8 : (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogY) = N3.frac (74704263736468871784321) (3708329918968811039172481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F02LogY ^ 2) = (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogY) := pow_two q11EdgeS001G008082F02LogY
  have hBridge10 : (q11EdgeS001G008082F02LogY ^ 2) = N3.frac (74704263736468871784321) (3708329918968811039172481) := hBridge9.trans hBridge8
  have hInt11 : (50995880551847037781120686915892115452275365511937841021341805927442560641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189109549594574092394356821374176797590887462285471321756818669407052511783453599253598936300920321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (416904103173789720931957838627213556414075801093535554068334246508161 : Int) * (74704263736468871784321 : Int) * (189109549594574092394356821374176797590887462285471321756818669407052511783453599253598936300920321 : Int) = (31144514076310816525852659153252905419980717264931145150992602815600969669274008511758343681 : Int) * 50995880551847037781120686915892115452275365511937841021341805927442560641 * 3708329918968811039172481 := rfl
  have hBridge15 : (q11EdgeS001G008082F02LogP3 * (q11EdgeS001G008082F02LogY ^ 2)) = N3.frac (31144514076310816525852659153252905419980717264931145150992602815600969669274008511758343681) (189109549594574092394356821374176797590887462285471321756818669407052511783453599253598936300920321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189109549594574092394356821374176797590887462285471321756818669407052511783453599253598936300920321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (189109549594574092394356821374176797590887462285471321756818669407052511783453599253598936300920321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31144514076310816525852659153252905419980717264931145150992602815600969669274008511758343681 : Int) * 189109549594574092394356821374176797590887462285471321756818669407052511783453599253598936300920321 = (31144514076310816525852659153252905419980717264931145150992602815600969669274008511758343681 : Int) * 189109549594574092394356821374176797590887462285471321756818669407052511783453599253598936300920321 := rfl
  have hBridge19 : (q11EdgeS001G008082F02LogP3 * (q11EdgeS001G008082F02LogY ^ 2)) = q11EdgeS001G008082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F02LogY ^ 2) 3 q11EdgeS001G008082F02LogP3 q11EdgeS001G008082F02LogP4 q11EdgeS001G008082F02LogP3_exact hBridge19
theorem q11EdgeS001G008082F02LogP5_exact : (q11EdgeS001G008082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G008082F02LogP5 := by
  have hBridge1 : q11EdgeS001G008082F02LogP5 = N3.frac (2326627993500890451543574665362988479325631669349508662029670619827902762157205102697074469063529328526870025225601) (701280600724275296553848814507922255010242990515469726695949638481511329134410418263388653443769747518313108976342556886401) := rfl
  have hBridge2 : q11EdgeS001G008082F02LogP4 = N3.frac (31144514076310816525852659153252905419980717264931145150992602815600969669274008511758343681) (189109549594574092394356821374176797590887462285471321756818669407052511783453599253598936300920321) := rfl
  have hBridge3 : q11EdgeS001G008082F02LogY = N3.frac (-273320807361) (1925702448191) := rfl
  have hInt4 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273320807361 : Int) * (-273320807361 : Int) * (3708329918968811039172481 : Int) = (74704263736468871784321 : Int) * 1925702448191 * 1925702448191 := rfl
  have hBridge8 : (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogY) = N3.frac (74704263736468871784321) (3708329918968811039172481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F02LogY ^ 2) = (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogY) := pow_two q11EdgeS001G008082F02LogY
  have hBridge10 : (q11EdgeS001G008082F02LogY ^ 2) = N3.frac (74704263736468871784321) (3708329918968811039172481) := hBridge9.trans hBridge8
  have hInt11 : (189109549594574092394356821374176797590887462285471321756818669407052511783453599253598936300920321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (701280600724275296553848814507922255010242990515469726695949638481511329134410418263388653443769747518313108976342556886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31144514076310816525852659153252905419980717264931145150992602815600969669274008511758343681 : Int) * (74704263736468871784321 : Int) * (701280600724275296553848814507922255010242990515469726695949638481511329134410418263388653443769747518313108976342556886401 : Int) = (2326627993500890451543574665362988479325631669349508662029670619827902762157205102697074469063529328526870025225601 : Int) * 189109549594574092394356821374176797590887462285471321756818669407052511783453599253598936300920321 * 3708329918968811039172481 := rfl
  have hBridge15 : (q11EdgeS001G008082F02LogP4 * (q11EdgeS001G008082F02LogY ^ 2)) = N3.frac (2326627993500890451543574665362988479325631669349508662029670619827902762157205102697074469063529328526870025225601) (701280600724275296553848814507922255010242990515469726695949638481511329134410418263388653443769747518313108976342556886401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (701280600724275296553848814507922255010242990515469726695949638481511329134410418263388653443769747518313108976342556886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (701280600724275296553848814507922255010242990515469726695949638481511329134410418263388653443769747518313108976342556886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2326627993500890451543574665362988479325631669349508662029670619827902762157205102697074469063529328526870025225601 : Int) * 701280600724275296553848814507922255010242990515469726695949638481511329134410418263388653443769747518313108976342556886401 = (2326627993500890451543574665362988479325631669349508662029670619827902762157205102697074469063529328526870025225601 : Int) * 701280600724275296553848814507922255010242990515469726695949638481511329134410418263388653443769747518313108976342556886401 := rfl
  have hBridge19 : (q11EdgeS001G008082F02LogP4 * (q11EdgeS001G008082F02LogY ^ 2)) = q11EdgeS001G008082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F02LogY ^ 2) 4 q11EdgeS001G008082F02LogP4 q11EdgeS001G008082F02LogP5 q11EdgeS001G008082F02LogP4_exact hBridge19
theorem q11EdgeS001G008082F02LogP6_exact : (q11EdgeS001G008082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G008082F02LogP6 := by
  have hBridge1 : q11EdgeS001G008082F02LogP6 = N3.frac (173809031243141904461719280595002222774703006535334017989879333052584735880917349094563149284162011253098717437218378558226113821439601921) (2600579833258250938618146738758451663129752309161144035080054426542720291964270660000926431157875465781623790413184902374854577951497298334962330881) := rfl
  have hBridge2 : q11EdgeS001G008082F02LogP5 = N3.frac (2326627993500890451543574665362988479325631669349508662029670619827902762157205102697074469063529328526870025225601) (701280600724275296553848814507922255010242990515469726695949638481511329134410418263388653443769747518313108976342556886401) := rfl
  have hBridge3 : q11EdgeS001G008082F02LogY = N3.frac (-273320807361) (1925702448191) := rfl
  have hInt4 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273320807361 : Int) * (-273320807361 : Int) * (3708329918968811039172481 : Int) = (74704263736468871784321 : Int) * 1925702448191 * 1925702448191 := rfl
  have hBridge8 : (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogY) = N3.frac (74704263736468871784321) (3708329918968811039172481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F02LogY ^ 2) = (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogY) := pow_two q11EdgeS001G008082F02LogY
  have hBridge10 : (q11EdgeS001G008082F02LogY ^ 2) = N3.frac (74704263736468871784321) (3708329918968811039172481) := hBridge9.trans hBridge8
  have hInt11 : (701280600724275296553848814507922255010242990515469726695949638481511329134410418263388653443769747518313108976342556886401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2600579833258250938618146738758451663129752309161144035080054426542720291964270660000926431157875465781623790413184902374854577951497298334962330881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2326627993500890451543574665362988479325631669349508662029670619827902762157205102697074469063529328526870025225601 : Int) * (74704263736468871784321 : Int) * (2600579833258250938618146738758451663129752309161144035080054426542720291964270660000926431157875465781623790413184902374854577951497298334962330881 : Int) = (173809031243141904461719280595002222774703006535334017989879333052584735880917349094563149284162011253098717437218378558226113821439601921 : Int) * 701280600724275296553848814507922255010242990515469726695949638481511329134410418263388653443769747518313108976342556886401 * 3708329918968811039172481 := rfl
  have hBridge15 : (q11EdgeS001G008082F02LogP5 * (q11EdgeS001G008082F02LogY ^ 2)) = N3.frac (173809031243141904461719280595002222774703006535334017989879333052584735880917349094563149284162011253098717437218378558226113821439601921) (2600579833258250938618146738758451663129752309161144035080054426542720291964270660000926431157875465781623790413184902374854577951497298334962330881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2600579833258250938618146738758451663129752309161144035080054426542720291964270660000926431157875465781623790413184902374854577951497298334962330881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2600579833258250938618146738758451663129752309161144035080054426542720291964270660000926431157875465781623790413184902374854577951497298334962330881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (173809031243141904461719280595002222774703006535334017989879333052584735880917349094563149284162011253098717437218378558226113821439601921 : Int) * 2600579833258250938618146738758451663129752309161144035080054426542720291964270660000926431157875465781623790413184902374854577951497298334962330881 = (173809031243141904461719280595002222774703006535334017989879333052584735880917349094563149284162011253098717437218378558226113821439601921 : Int) * 2600579833258250938618146738758451663129752309161144035080054426542720291964270660000926431157875465781623790413184902374854577951497298334962330881 := rfl
  have hBridge19 : (q11EdgeS001G008082F02LogP5 * (q11EdgeS001G008082F02LogY ^ 2)) = q11EdgeS001G008082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F02LogY ^ 2) 5 q11EdgeS001G008082F02LogP5 q11EdgeS001G008082F02LogP6 q11EdgeS001G008082F02LogP5_exact hBridge19
def q11EdgeS001G008082F02LogPositive : QI := ⟨((3496381315277 : Rat) / 1099511627776), ((1748190657661 : Rat) / 549755813888)⟩
theorem q11EdgeS001G008082F02LogPositive_exact : logPos q11EdgeS001G008082F02LogArgument q11EdgeS001G008082F02LogK = q11EdgeS001G008082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G008082F02LogArgument q11EdgeS001G008082F02LogK q11EdgeS001G008082F02LogDown q11EdgeS001G008082F02LogUp q11EdgeS001G008082F02LogY q11EdgeS001G008082F02LogH0 q11EdgeS001G008082F02LogP6 q11EdgeS001G008082F02LogPositive
    q11EdgeS001G008082F02LogDown_exact q11EdgeS001G008082F02LogUp_exact q11EdgeS001G008082F02LogY_exact q11EdgeS001G008082F02LogH0_exact q11EdgeS001G008082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F02LogDown = N3.frac (826190820415) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G008082F02LogUp = N3.frac (12909231569) (17179869184) := rfl
  have hBridge6 : q11EdgeS001G008082F02LogY = N3.frac (-273320807361) (1925702448191) := rfl
  have hBridge7 : q11EdgeS001G008082F02LogH0 = N3.frac (38832609648956061941233552284001414372883676685222746936518456928724475621733633225527223800740281182050797641916533239150996) (38570433039835141310461684797935724025563364478350834968277230116483123102392573004486375939407336113507220993698840628752055) := rfl
  have hBridge8 : q11EdgeS001G008082F02LogP6 = N3.frac (173809031243141904461719280595002222774703006535334017989879333052584735880917349094563149284162011253098717437218378558226113821439601921) (2600579833258250938618146738758451663129752309161144035080054426542720291964270660000926431157875465781623790413184902374854577951497298334962330881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (826190820415 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 826190820414 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G008082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1925702448191 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1925702448190 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-273320807361 : Int) * 1 < (0 : Int) * 1925702448191 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273320807360 rfl
  have hBridge16 : q11EdgeS001G008082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G008082F02LogY) = N3.frac (273320807361) (1925702448191) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-273320807361) (1925702448191))
  have hInt18 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (38570433039835141310461684797935724025563364478350834968277230116483123102392573004486375939407336113507220993698840628752055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (74275177332597565848590506415887390899085508843959048516620473856911826261211009004315110573021904627366462530922729183346170058622282505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-273320807361 : Int) * (38832609648956061941233552284001414372883676685222746936518456928724475621733633225527223800740281182050797641916533239150996 : Int) * (74275177332597565848590506415887390899085508843959048516620473856911826261211009004315110573021904627366462530922729183346170058622282505 : Int) = (-10613760221187229640593079446525272140062476017343173450811414062236878108853599071688955404103268642152279433202661840298942720907281556 : Int) * 1925702448191 * 38570433039835141310461684797935724025563364478350834968277230116483123102392573004486375939407336113507220993698840628752055 := rfl
  have hBridge22 : (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogH0) = N3.frac (-10613760221187229640593079446525272140062476017343173450811414062236878108853599071688955404103268642152279433202661840298942720907281556) (74275177332597565848590506415887390899085508843959048516620473856911826261211009004315110573021904627366462530922729183346170058622282505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (74275177332597565848590506415887390899085508843959048516620473856911826261211009004315110573021904627366462530922729183346170058622282505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74275177332597565848590506415887390899085508843959048516620473856911826261211009004315110573021904627366462530922729183346170058622282505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10613760221187229640593079446525272140062476017343173450811414062236878108853599071688955404103268642152279433202661840298942720907281556 : Int) * (74275177332597565848590506415887390899085508843959048516620473856911826261211009004315110573021904627366462530922729183346170058622282505 : Int) = (-21227520442374459281186158893050544280124952034686346901622828124473756217707198143377910808206537284304558866405323680597885441814563112 : Int) * 1 * 74275177332597565848590506415887390899085508843959048516620473856911826261211009004315110573021904627366462530922729183346170058622282505 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogH0)) = N3.frac (-21227520442374459281186158893050544280124952034686346901622828124473756217707198143377910808206537284304558866405323680597885441814563112) (74275177332597565848590506415887390899085508843959048516620473856911826261211009004315110573021904627366462530922729183346170058622282505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2600579833258250938618146738758451663129752309161144035080054426542720291964270660000926431157875465781623790413184902374854577951497298334962330881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5007942951621556396847588841326432875481499631043050585884037195866843038284530314263535406808801207285967380577999241948816790758802397057759268547305501886271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (273320807361 : Int) * (173809031243141904461719280595002222774703006535334017989879333052584735880917349094563149284162011253098717437218378558226113821439601921 : Int) * (5007942951621556396847588841326432875481499631043050585884037195866843038284530314263535406808801207285967380577999241948816790758802397057759268547305501886271 : Int) = (47505624746008818821768241890366107990371407353231553170801917636900672678837275407837882297945930126022508762974136057601692577669352988346166540481 : Int) * 1925702448191 * 2600579833258250938618146738758451663129752309161144035080054426542720291964270660000926431157875465781623790413184902374854577951497298334962330881 := rfl
  have hBridge32 : ((-q11EdgeS001G008082F02LogY) * q11EdgeS001G008082F02LogP6) = N3.frac (47505624746008818821768241890366107990371407353231553170801917636900672678837275407837882297945930126022508762974136057601692577669352988346166540481) (5007942951621556396847588841326432875481499631043050585884037195866843038284530314263535406808801207285967380577999241948816790758802397057759268547305501886271) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1925702448191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-273320807361 : Int) * (-273320807361 : Int) * (3708329918968811039172481 : Int) = (74704263736468871784321 : Int) * 1925702448191 * 1925702448191 := rfl
  have hBridge37 : (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogY) = N3.frac (74704263736468871784321) (3708329918968811039172481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G008082F02LogY ^ 2) = (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogY) := pow_two q11EdgeS001G008082F02LogY
  have hBridge39 : (q11EdgeS001G008082F02LogY ^ 2) = N3.frac (74704263736468871784321) (3708329918968811039172481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3708329918968811039172481 - (74704263736468871784321 : Int) * 1) * (3708329918968811039172481 : Int) = (3633625655232342167388160 : Int) * 1 * 3708329918968811039172481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G008082F02LogY ^ 2)) = N3.frac (3633625655232342167388160) (3708329918968811039172481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5007942951621556396847588841326432875481499631043050585884037195866843038284530314263535406808801207285967380577999241948816790758802397057759268547305501886271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3708329918968811039172481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4907057998230149795319744740433060117782076210436353555524981618349318030187858153823119269821179889590135776701288972562569086818518830676438787211867518402560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3633625655232342167388160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (47505624746008818821768241890366107990371407353231553170801917636900672678837275407837882297945930126022508762974136057601692577669352988346166540481 : Int) * 3708329918968811039172481 * (4907057998230149795319744740433060117782076210436353555524981618349318030187858153823119269821179889590135776701288972562569086818518830676438787211867518402560 : Int) = (47505624746008818821768241890366107990371407353231553170801917636900672678837275407837882297945930126022508762974136057601692577669352988346166540481 : Int) * 5007942951621556396847588841326432875481499631043050585884037195866843038284530314263535406808801207285967380577999241948816790758802397057759268547305501886271 * (3633625655232342167388160 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G008082F02LogY) * q11EdgeS001G008082F02LogP6) / ((1 : Rat) - (q11EdgeS001G008082F02LogY ^ 2))) = N3.frac (47505624746008818821768241890366107990371407353231553170801917636900672678837275407837882297945930126022508762974136057601692577669352988346166540481) (4907057998230149795319744740433060117782076210436353555524981618349318030187858153823119269821179889590135776701288972562569086818518830676438787211867518402560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4907057998230149795319744740433060117782076210436353555524981618349318030187858153823119269821179889590135776701288972562569086818518830676438787211867518402560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2453528999115074897659872370216530058891038105218176777762490809174659015093929076911559634910589944795067888350644486281284543409259415338219393605933759201280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (47505624746008818821768241890366107990371407353231553170801917636900672678837275407837882297945930126022508762974136057601692577669352988346166540481 : Int) * (2453528999115074897659872370216530058891038105218176777762490809174659015093929076911559634910589944795067888350644486281284543409259415338219393605933759201280 : Int) = (47505624746008818821768241890366107990371407353231553170801917636900672678837275407837882297945930126022508762974136057601692577669352988346166540481 : Int) * 1 * 4907057998230149795319744740433060117782076210436353555524981618349318030187858153823119269821179889590135776701288972562569086818518830676438787211867518402560 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G008082F02LogY) * q11EdgeS001G008082F02LogP6) / ((1 : Rat) - (q11EdgeS001G008082F02LogY ^ 2)))) = N3.frac (47505624746008818821768241890366107990371407353231553170801917636900672678837275407837882297945930126022508762974136057601692577669352988346166540481) (2453528999115074897659872370216530058891038105218176777762490809174659015093929076911559634910589944795067888350644486281284543409259415338219393605933759201280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G008082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G008082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G008082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G008082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((12909231569 : Int) * 1099511627776 - (826190820415 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G008082F02LogUp - q11EdgeS001G008082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826190820415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (826190820415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (826190820415 : Int) = (1 : Int) * 1099511627776 * (826190820415 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G008082F02LogUp - q11EdgeS001G008082F02LogDown) / q11EdgeS001G008082F02LogDown) = N3.frac (1) (826190820415) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (74275177332597565848590506415887390899085508843959048516620473856911826261211009004315110573021904627366462530922729183346170058622282505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2453528999115074897659872370216530058891038105218176777762490809174659015093929076911559634910589944795067888350644486281284543409259415338219393605933759201280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (26988818990265823874258596072381830647801419157399944555387398900921249166033219846027155984016489392745746771857089349094129977501853568720413329665271351214080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-21227520442374459281186158893050544280124952034686346901622828124473756217707198143377910808206537284304558866405323680597885441814563112 : Int) * 2453528999115074897659872370216530058891038105218176777762490809174659015093929076911559634910589944795067888350644486281284543409259415338219393605933759201280 - (47505624746008818821768241890366107990371407353231553170801917636900672678837275407837882297945930126022508762974136057601692577669352988346166540481 : Int) * 74275177332597565848590506415887390899085508843959048516620473856911826261211009004315110573021904627366462530922729183346170058622282505) * (26988818990265823874258596072381830647801419157399944555387398900921249166033219846027155984016489392745746771857089349094129977501853568720413329665271351214080 : Int) = (-7713286288160645119078961068484549011811870833232180044310532664175222102337840966566599276945925199618212435980564352560199122033501145895329040741316284100683 : Int) * 74275177332597565848590506415887390899085508843959048516620473856911826261211009004315110573021904627366462530922729183346170058622282505 * 2453528999115074897659872370216530058891038105218176777762490809174659015093929076911559634910589944795067888350644486281284543409259415338219393605933759201280 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082F02LogY) * q11EdgeS001G008082F02LogP6) / ((1 : Rat) - (q11EdgeS001G008082F02LogY ^ 2))))) = N3.frac (-7713286288160645119078961068484549011811870833232180044310532664175222102337840966566599276945925199618212435980564352560199122033501145895329040741316284100683) (26988818990265823874258596072381830647801419157399944555387398900921249166033219846027155984016489392745746771857089349094129977501853568720413329665271351214080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G008082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (26988818990265823874258596072381830647801419157399944555387398900921249166033219846027155984016489392745746771857089349094129977501853568720413329665271351214080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (514770870023075559125110551307331669765499480388640299899814584749627097435631176872771377258615291457095084607259547216303443479573317884834543793969561600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7713286288160645119078961068484549011811870833232180044310532664175222102337840966566599276945925199618212435980564352560199122033501145895329040741316284100683 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 26988818990265823874258596072381830647801419157399944555387398900921249166033219846027155984016489392745746771857089349094129977501853568720413329665271351214080) * (514770870023075559125110551307331669765499480388640299899814584749627097435631176872771377258615291457095084607259547216303443479573317884834543793969561600000000000000000000 : Int) = (1636940625392278370409682322023943641054212361579453553459457988944879571239935352316385461000102101498853741089043387050517914517946315351783327576809638867592250832484598561 : Int) * 26988818990265823874258596072381830647801419157399944555387398900921249166033219846027155984016489392745746771857089349094129977501853568720413329665271351214080 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082F02LogY) * q11EdgeS001G008082F02LogP6) / ((1 : Rat) - (q11EdgeS001G008082F02LogY ^ 2))))) + ((q11EdgeS001G008082F02LogK : Rat) * L2.lo)) = N3.frac (1636940625392278370409682322023943641054212361579453553459457988944879571239935352316385461000102101498853741089043387050517914517946315351783327576809638867592250832484598561) (514770870023075559125110551307331669765499480388640299899814584749627097435631176872771377258615291457095084607259547216303443479573317884834543793969561600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (74275177332597565848590506415887390899085508843959048516620473856911826261211009004315110573021904627366462530922729183346170058622282505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2453528999115074897659872370216530058891038105218176777762490809174659015093929076911559634910589944795067888350644486281284543409259415338219393605933759201280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (26988818990265823874258596072381830647801419157399944555387398900921249166033219846027155984016489392745746771857089349094129977501853568720413329665271351214080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-21227520442374459281186158893050544280124952034686346901622828124473756217707198143377910808206537284304558866405323680597885441814563112 : Int) * 2453528999115074897659872370216530058891038105218176777762490809174659015093929076911559634910589944795067888350644486281284543409259415338219393605933759201280 + (47505624746008818821768241890366107990371407353231553170801917636900672678837275407837882297945930126022508762974136057601692577669352988346166540481 : Int) * 74275177332597565848590506415887390899085508843959048516620473856911826261211009004315110573021904627366462530922729183346170058622282505) * (26988818990265823874258596072381830647801419157399944555387398900921249166033219846027155984016489392745746771857089349094129977501853568720413329665271351214080 : Int) = (-7713286287115521374666767054405647690223816457444009082539438494417579914326026167632179217973491789063401973208069159774768128766263909186603274997700620210101 : Int) * 74275177332597565848590506415887390899085508843959048516620473856911826261211009004315110573021904627366462530922729183346170058622282505 * 2453528999115074897659872370216530058891038105218176777762490809174659015093929076911559634910589944795067888350644486281284543409259415338219393605933759201280 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082F02LogY) * q11EdgeS001G008082F02LogP6) / ((1 : Rat) - (q11EdgeS001G008082F02LogY ^ 2))))) = N3.frac (-7713286287115521374666767054405647690223816457444009082539438494417579914326026167632179217973491789063401973208069159774768128766263909186603274997700620210101) (26988818990265823874258596072381830647801419157399944555387398900921249166033219846027155984016489392745746771857089349094129977501853568720413329665271351214080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (26988818990265823874258596072381830647801419157399944555387398900921249166033219846027155984016489392745746771857089349094129977501853568720413329665271351214080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826190820415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (26988818990265823874258596072381830647801419157399944555387398900921249166033219846027155984016489392745746771857089349094129977501853568720413329665271351214080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7713286287115521374666767054405647690223816457444009082539438494417579914326026167632179217973491789063401973208069159774768128766263909186603274997700620210101 : Int) * 826190820415 + (1 : Int) * 26988818990265823874258596072381830647801419157399944555387398900921249166033219846027155984016489392745746771857089349094129977501853568720413329665271351214080) * (26988818990265823874258596072381830647801419157399944555387398900921249166033219846027155984016489392745746771857089349094129977501853568720413329665271351214080 : Int) = (-7713286287082854806213840891456640052437979450726022236147904631450062500165697537631791609701753428969731276220813349401389823686400962549942835325293789466549 : Int) * 26988818990265823874258596072381830647801419157399944555387398900921249166033219846027155984016489392745746771857089349094129977501853568720413329665271351214080 * 826190820415 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082F02LogY) * q11EdgeS001G008082F02LogP6) / ((1 : Rat) - (q11EdgeS001G008082F02LogY ^ 2))))) + ((q11EdgeS001G008082F02LogUp - q11EdgeS001G008082F02LogDown) / q11EdgeS001G008082F02LogDown)) = N3.frac (-7713286287082854806213840891456640052437979450726022236147904631450062500165697537631791609701753428969731276220813349401389823686400962549942835325293789466549) (26988818990265823874258596072381830647801419157399944555387398900921249166033219846027155984016489392745746771857089349094129977501853568720413329665271351214080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G008082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (26988818990265823874258596072381830647801419157399944555387398900921249166033219846027155984016489392745746771857089349094129977501853568720413329665271351214080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (514770870023075559125110551307331669765499480388640299899814584749627097435631176872771377258615291457095084607259547216303443479573317884834543793969561600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7713286287082854806213840891456640052437979450726022236147904631450062500165697537631791609701753428969731276220813349401389823686400962549942835325293789466549 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 26988818990265823874258596072381830647801419157399944555387398900921249166033219846027155984016489392745746771857089349094129977501853568720413329665271351214080) * (514770870023075559125110551307331669765499480388640299899814584749627097435631176872771377258615291457095084607259547216303443479573317884834543793969561600000000000000000000 : Int) = (1636940625412835589209274612367785920083013027680300167560899088655575969497173366984648208060388392046770476541310718176207192781160152595642749408007983336238034574403665119 : Int) * 26988818990265823874258596072381830647801419157399944555387398900921249166033219846027155984016489392745746771857089349094129977501853568720413329665271351214080 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082F02LogY) * q11EdgeS001G008082F02LogP6) / ((1 : Rat) - (q11EdgeS001G008082F02LogY ^ 2))))) + ((q11EdgeS001G008082F02LogUp - q11EdgeS001G008082F02LogDown) / q11EdgeS001G008082F02LogDown)) + ((q11EdgeS001G008082F02LogK : Rat) * L2.hi)) = N3.frac (1636940625412835589209274612367785920083013027680300167560899088655575969497173366984648208060388392046770476541310718176207192781160152595642749408007983336238034574403665119) (514770870023075559125110551307331669765499480388640299899814584749627097435631176872771377258615291457095084607259547216303443479573317884834543793969561600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (514770870023075559125110551307331669765499480388640299899814584749627097435631176872771377258615291457095084607259547216303443479573317884834543793969561600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3496381315277 : Int) * 514770870023075559125110551307331669765499480388640299899814584749627097435631176872771377258615291457095084607259547216303443479573317884834543793969561600000000000000000000 ≤ (1636940625392278370409682322023943641054212361579453553459457988944879571239935352316385461000102101498853741089043387050517914517946315351783327576809638867592250832484598561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160894835860273101638792234427606943711820027434640292143173447038305843309218673286327196700232530179616775948834004421188888088074726552242212282000483468832062255017230336 rfl
  have hInt115 : (1636940625392278370409682322023943641054212361579453553459457988944879571239935352316385461000102101498853741089043387050517914517946315351783327576809638867592250832484598561 : Int) * 1099511627776 < ((3496381315277 : Int)+1) * 514770870023075559125110551307331669765499480388640299899814584749627097435631176872771377258615291457095084607259547216303443479573317884834543793969561600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 353876034162802457486318316879724726053679452954000007756641137711321254126412503586444180558382761277478308658425542795114555391498591332592331511969078131167937744982769663 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082F02LogY) * q11EdgeS001G008082F02LogP6) / ((1 : Rat) - (q11EdgeS001G008082F02LogY ^ 2))))) + ((q11EdgeS001G008082F02LogK : Rat) * L2.lo))) = N3.frac (3496381315277) 1099511627776 := root129_rdn_cert (3496381315277 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (514770870023075559125110551307331669765499480388640299899814584749627097435631176872771377258615291457095084607259547216303443479573317884834543793969561600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3496381315322 : Int)-1) * 514770870023075559125110551307331669765499480388640299899814584749627097435631176872771377258615291457095084607259547216303443479573317884834543793969561600000000000000000000 < (1636940625412835589209274612367785920083013027680300167560899088655575969497173366984648208060388392046770476541310718176207192781160152595642749408007983336238034574403665119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113877659732056381231958930071222243604766532708086226846651244410852637909584557201124722237972428901853849143222720080697744149855097754644712784431249505541219492082745343 rfl
  have hInt119 : (1636940625412835589209274612367785920083013027680300167560899088655575969497173366984648208060388392046770476541310718176207192781160152595642749408007983336238034574403665119 : Int) * 1099511627776 ≤ (3496381315322 : Int) * 514770870023075559125110551307331669765499480388640299899814584749627097435631176872771377258615291457095084607259547216303443479573317884834543793969561600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 400893210291019177893151621236109426160732947680554073053163340338774459526046619671646655020642862555241235464036827135605699329718220130189831009538312094458780507917254656 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082F02LogY) * q11EdgeS001G008082F02LogP6) / ((1 : Rat) - (q11EdgeS001G008082F02LogY ^ 2))))) + ((q11EdgeS001G008082F02LogUp - q11EdgeS001G008082F02LogDown) / q11EdgeS001G008082F02LogDown)) + ((q11EdgeS001G008082F02LogK : Rat) * L2.hi))) = N3.frac (3496381315322) 1099511627776 := root129_rup_cert (3496381315322 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G008082F02LogPositive.lo = N3.frac (3496381315277) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G008082F02LogPositive.hi = N3.frac (1748190657661) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3496381315277 : Int) * 1099511627776 = (3496381315277 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082F02LogY) * q11EdgeS001G008082F02LogP6) / ((1 : Rat) - (q11EdgeS001G008082F02LogY ^ 2))))) + ((q11EdgeS001G008082F02LogK : Rat) * L2.lo))) = q11EdgeS001G008082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3496381315322 : Int) * 549755813888 = (1748190657661 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G008082F02LogY * q11EdgeS001G008082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082F02LogY) * q11EdgeS001G008082F02LogP6) / ((1 : Rat) - (q11EdgeS001G008082F02LogY ^ 2))))) + ((q11EdgeS001G008082F02LogUp - q11EdgeS001G008082F02LogDown) / q11EdgeS001G008082F02LogDown)) + ((q11EdgeS001G008082F02LogK : Rat) * L2.hi))) = q11EdgeS001G008082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G008082F02LogValue : QI := ⟨((3496381315277 : Rat) / 1099511627776), ((1748190657661 : Rat) / 549755813888)⟩
theorem q11EdgeS001G008082F02LogValue_exact : logI q11EdgeS001G008082F02LogArgument = q11EdgeS001G008082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G008082F02LogArgument q11EdgeS001G008082F02LogK q11EdgeS001G008082F02LogPositive q11EdgeS001G008082F02LogValue q11EdgeS001G008082F02LogK_exact q11EdgeS001G008082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F02LogArgument = N3.frac (37674955338457810484005804229751501193731401) (1566831265209650953128772956302310025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1566831265209650953128772956302310025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1566831265209650953128772956302310024999999 rfl
  have hInt7 : (0 : Int) * 1566831265209650953128772956302310025000000 < (37674955338457810484005804229751501193731401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37674955338457810484005804229751501193731400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G008082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082F02LogPositive.lo = N3.frac (3496381315277) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G008082F02LogPositive.hi = N3.frac (1748190657661) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G008082F02LogValue.lo = N3.frac (3496381315277) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G008082F02LogValue.hi = N3.frac (1748190657661) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3496381315277 : Int) * 1099511627776 = (3496381315277 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G008082F02LogPositive.lo = q11EdgeS001G008082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1748190657661 : Int) * 549755813888 = (1748190657661 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G008082F02LogPositive.hi = q11EdgeS001G008082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G008082F02AtanMagnitude : Rat := ((6137068225456785035549 : Rat) / 106531378225000000000)
def q11EdgeS001G008082F02AtanReduced : Rat := ((106531378225000000000 : Rat) / 6137068225456785035549)
def q11EdgeS001G008082F02AtanRatio : Rat := ((106531378225000000000 : Rat) / 6137068225456785035549)
def q11EdgeS001G008082F02AtanDown : Rat := ((19086065981 : Rat) / 1099511627776)
def q11EdgeS001G008082F02AtanUp : Rat := ((9543032991 : Rat) / 549755813888)
def q11EdgeS001G008082F02AtanIndex : Nat := 0
theorem q11EdgeS001G008082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G008082F02AtanArgument = q11EdgeS001G008082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G008082F02AtanArgument = N3.frac (6137068225456785035549) (106531378225000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt5 : (0 : Int) * 106531378225000000000 ≤ (6137068225456785035549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6137068225456785035549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G008082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G008082F02AtanMagnitude = N3.frac (6137068225456785035549) (106531378225000000000) := rfl
  have hInt8 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6137068225456785035549 : Int) * 106531378225000000000 = (6137068225456785035549 : Int) * 106531378225000000000 := rfl
  have hBridge11 : q11EdgeS001G008082F02AtanArgument = q11EdgeS001G008082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G008082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G008082F02AtanMagnitude = q11EdgeS001G008082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G008082F02AtanMagnitude = N3.frac (6137068225456785035549) (106531378225000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt5 : (1 : Int) * 106531378225000000000 < (6137068225456785035549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030536847231785035548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G008082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6137068225456785035549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6137068225456785035549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 106531378225000000000 * (6137068225456785035549 : Int) = (106531378225000000000 : Int) * 1 * (6137068225456785035549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G008082F02AtanMagnitude) = N3.frac (106531378225000000000) (6137068225456785035549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G008082F02AtanReduced = N3.frac (106531378225000000000) (6137068225456785035549) := rfl
  have hInt14 : (6137068225456785035549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6137068225456785035549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (106531378225000000000 : Int) * 6137068225456785035549 = (106531378225000000000 : Int) * 6137068225456785035549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G008082F02AtanMagnitude) = q11EdgeS001G008082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G008082F02AtanIndex_exact : atIdx q11EdgeS001G008082F02AtanReduced = q11EdgeS001G008082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G008082F02AtanReduced = N3.frac (106531378225000000000) (6137068225456785035549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6137068225456785035549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6137068225456785035548 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (106531378225000000000 : Int) * 8 < (1 : Int) * 6137068225456785035549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5284817199656785035548 rfl
  have hBridge13 : q11EdgeS001G008082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G008082F02AtanIndex]
theorem q11EdgeS001G008082F02AtanRatio_exact : (q11EdgeS001G008082F02AtanReduced - (q11EdgeS001G008082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G008082F02AtanReduced * ((q11EdgeS001G008082F02AtanIndex : Rat) / 4)) = q11EdgeS001G008082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G008082F02AtanReduced = N3.frac (106531378225000000000) (6137068225456785035549) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G008082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G008082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G008082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G008082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6137068225456785035549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6137068225456785035549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((106531378225000000000 : Int) * 1 - (0 : Int) * 6137068225456785035549) * (6137068225456785035549 : Int) = (106531378225000000000 : Int) * 6137068225456785035549 * 1 := rfl
  have hBridge16 : (q11EdgeS001G008082F02AtanReduced - ((q11EdgeS001G008082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (106531378225000000000) (6137068225456785035549) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6137068225456785035549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (106531378225000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6137068225456785035549 * 1 := rfl
  have hBridge22 : (q11EdgeS001G008082F02AtanReduced * ((q11EdgeS001G008082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G008082F02AtanReduced * ((q11EdgeS001G008082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6137068225456785035549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6137068225456785035549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (106531378225000000000 : Int) * 1 * (6137068225456785035549 : Int) = (106531378225000000000 : Int) * 6137068225456785035549 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082F02AtanReduced - ((q11EdgeS001G008082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082F02AtanReduced * ((q11EdgeS001G008082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (106531378225000000000) (6137068225456785035549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G008082F02AtanRatio = N3.frac (106531378225000000000) (6137068225456785035549) := rfl
  have hInt35 : (6137068225456785035549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6137068225456785035549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (106531378225000000000 : Int) * 6137068225456785035549 = (106531378225000000000 : Int) * 6137068225456785035549 := rfl
  have hBridge38 : ((q11EdgeS001G008082F02AtanReduced - ((q11EdgeS001G008082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082F02AtanReduced * ((q11EdgeS001G008082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G008082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G008082F02AtanDown_exact : rdn q11EdgeS001G008082F02AtanRatio = q11EdgeS001G008082F02AtanDown := by
  have hBridge1 : q11EdgeS001G008082F02AtanRatio = N3.frac (106531378225000000000) (6137068225456785035549) := rfl
  have hInt2 : 0 < (6137068225456785035549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (19086065981 : Int) * 6137068225456785035549 ≤ (106531378225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 423688524978355441431 rfl
  have hInt4 : (106531378225000000000 : Int) * 1099511627776 < ((19086065981 : Int)+1) * 6137068225456785035549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5713379700478429594117 rfl
  have hBridge5 : (rdn q11EdgeS001G008082F02AtanRatio) = N3.frac (19086065981) 1099511627776 := root129_rdn_cert (19086065981 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082F02AtanDown = N3.frac (19086065981) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19086065981 : Int) * 1099511627776 = (19086065981 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G008082F02AtanRatio) = q11EdgeS001G008082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G008082F02AtanUp_exact : rup q11EdgeS001G008082F02AtanRatio = q11EdgeS001G008082F02AtanUp := by
  have hBridge1 : q11EdgeS001G008082F02AtanRatio = N3.frac (106531378225000000000) (6137068225456785035549) := rfl
  have hInt2 : 0 < (6137068225456785035549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((19086065982 : Int)-1) * 6137068225456785035549 < (106531378225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 423688524978355441430 rfl
  have hInt4 : (106531378225000000000 : Int) * 1099511627776 ≤ (19086065982 : Int) * 6137068225456785035549 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5713379700478429594118 rfl
  have hBridge5 : (rup q11EdgeS001G008082F02AtanRatio) = N3.frac (19086065982) 1099511627776 := root129_rup_cert (19086065982 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082F02AtanUp = N3.frac (9543032991) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19086065982 : Int) * 549755813888 = (9543032991 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G008082F02AtanRatio) = q11EdgeS001G008082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G008082F02AtanH0 : Rat := ((8946597292712306703766316631034291513848458579132331328566136222755826934099927118955525113333234742048949133700525299446413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G008082F02AtanH1 : Rat := ((2466619091474515986256203656294048368930143509682870316633703114860220952345078380986044832800730907 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G008082F02AtanH2 : Rat := ((1224161543218369038467284971341410369035779373911032992573712827713002976893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G008082F02AtanH3 : Rat := ((144654760812567038687604257665607523812090051918575 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G008082F02AtanH4 : Rat := ((13294905514529241152336687 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G008082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082F02AtanP1 : Rat := ((364277914631085492361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G008082F02AtanP2 : Rat := ((132698399087972409824124928576525789354321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G008082F02AtanP3 : Rat := ((48339096094650126464234877464297357879886197407879840567841881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G008082F02AtanP4 : Rat := ((17608865120510796887405644086452434705901007845674079474505907018398909294081371041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G008082F02AtanP5 : Rat := ((6414520665119731019117816753144185753115985434700529363256578338444318775432335546836209460607412117801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G008082F02AtanP6 : Rat := ((2336668211247819108092227056285468616898983035036735309140542791704198011754825850326495751192424682481225457602481817618161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G008082F02AtanH6_exact : hsum (-q11EdgeS001G008082F02AtanDown ^ 2) 6 0 = q11EdgeS001G008082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G008082F02AtanDown = N3.frac (19086065981) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19086065981 : Int) * (19086065981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (364277914631085492361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanDown) = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F02AtanDown ^ 2) = (q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanDown) := pow_two q11EdgeS001G008082F02AtanDown
  have hBridge8 : (q11EdgeS001G008082F02AtanDown ^ 2) = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F02AtanDown ^ 2)) = N3.frac (-364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G008082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G008082F02AtanH5_exact : hsum (-q11EdgeS001G008082F02AtanDown ^ 2) 5 1 = q11EdgeS001G008082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G008082F02AtanDown = N3.frac (19086065981) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19086065981 : Int) * (19086065981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (364277914631085492361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanDown) = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F02AtanDown ^ 2) = (q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanDown) := pow_two q11EdgeS001G008082F02AtanDown
  have hBridge8 : (q11EdgeS001G008082F02AtanDown ^ 2) = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F02AtanDown ^ 2)) = N3.frac (-364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-364277914631085492361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F02AtanDown ^ 2)) * q11EdgeS001G008082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082F02AtanDown ^ 2)) * q11EdgeS001G008082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082F02AtanDown ^ 2)) * q11EdgeS001G008082F02AtanH6)) = q11EdgeS001G008082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F02AtanDown ^ 2) 5 0 q11EdgeS001G008082F02AtanH6 q11EdgeS001G008082F02AtanH5 q11EdgeS001G008082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0029eb4ff4dc1c9d : q11EdgeS001G008082F02AtanH4 = N3.frac (13294905514529241152336687) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G008082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F02AtanH4_exact : hsum (-q11EdgeS001G008082F02AtanDown ^ 2) 4 2 = q11EdgeS001G008082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G008082F02AtanDown = N3.frac (19086065981) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19086065981 : Int) * (19086065981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (364277914631085492361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanDown) = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F02AtanDown ^ 2) = (q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanDown) := pow_two q11EdgeS001G008082F02AtanDown
  have hBridge8 : (q11EdgeS001G008082F02AtanDown ^ 2) = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F02AtanDown ^ 2)) = N3.frac (-364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F02AtanH4 = N3.frac (13294905514529241152336687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0029eb4ff4dc1c9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-364277914631085492361 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-364277914631085492361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F02AtanDown ^ 2)) * q11EdgeS001G008082F02AtanH5) = N3.frac (-364277914631085492361) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-364277914631085492361 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294905514529241152336687 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082F02AtanDown ^ 2)) * q11EdgeS001G008082F02AtanH5)) = N3.frac (13294905514529241152336687) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294905514529241152336687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294905514529241152336687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082F02AtanDown ^ 2)) * q11EdgeS001G008082F02AtanH5)) = q11EdgeS001G008082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F02AtanDown ^ 2) 4 1 q11EdgeS001G008082F02AtanH5 q11EdgeS001G008082F02AtanH4 q11EdgeS001G008082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a753d02b1b0ef8a7 : q11EdgeS001G008082F02AtanH3 = N3.frac (144654760812567038687604257665607523812090051918575) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G008082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F02AtanH3_exact : hsum (-q11EdgeS001G008082F02AtanDown ^ 2) 3 3 = q11EdgeS001G008082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G008082F02AtanDown = N3.frac (19086065981) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19086065981 : Int) * (19086065981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (364277914631085492361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanDown) = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F02AtanDown ^ 2) = (q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanDown) := pow_two q11EdgeS001G008082F02AtanDown
  have hBridge8 : (q11EdgeS001G008082F02AtanDown ^ 2) = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F02AtanDown ^ 2)) = N3.frac (-364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F02AtanH3 = N3.frac (144654760812567038687604257665607523812090051918575) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a753d02b1b0ef8a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F02AtanH4 = N3.frac (13294905514529241152336687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0029eb4ff4dc1c9d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-364277914631085492361 : Int) * (13294905514529241152336687 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-4843040456050030651505824757785019121038548007 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F02AtanDown ^ 2)) * q11EdgeS001G008082F02AtanH4) = N3.frac (-4843040456050030651505824757785019121038548007) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-4843040456050030651505824757785019121038548007 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144654760812567038687604257665607523812090051918575 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082F02AtanDown ^ 2)) * q11EdgeS001G008082F02AtanH4)) = N3.frac (144654760812567038687604257665607523812090051918575) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144654760812567038687604257665607523812090051918575 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144654760812567038687604257665607523812090051918575 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082F02AtanDown ^ 2)) * q11EdgeS001G008082F02AtanH4)) = q11EdgeS001G008082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F02AtanDown ^ 2) 3 2 q11EdgeS001G008082F02AtanH4 q11EdgeS001G008082F02AtanH3 q11EdgeS001G008082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_58a8ad462b2bbb51 : q11EdgeS001G008082F02AtanH2 = N3.frac (1224161543218369038467284971341410369035779373911032992573712827713002976893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G008082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F02AtanH2_exact : hsum (-q11EdgeS001G008082F02AtanDown ^ 2) 2 4 = q11EdgeS001G008082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G008082F02AtanDown = N3.frac (19086065981) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19086065981 : Int) * (19086065981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (364277914631085492361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanDown) = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F02AtanDown ^ 2) = (q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanDown) := pow_two q11EdgeS001G008082F02AtanDown
  have hBridge8 : (q11EdgeS001G008082F02AtanDown ^ 2) = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F02AtanDown ^ 2)) = N3.frac (-364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F02AtanH2 = N3.frac (1224161543218369038467284971341410369035779373911032992573712827713002976893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_58a8ad462b2bbb51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F02AtanH3 = N3.frac (144654760812567038687604257665607523812090051918575) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a753d02b1b0ef8a7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-364277914631085492361 : Int) * (144654760812567038687604257665607523812090051918575 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-52694534610260386788039334686432486533393324754189080912053956556505575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F02AtanDown ^ 2)) * q11EdgeS001G008082F02AtanH3) = N3.frac (-52694534610260386788039334686432486533393324754189080912053956556505575) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-52694534610260386788039334686432486533393324754189080912053956556505575 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224161543218369038467284971341410369035779373911032992573712827713002976893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082F02AtanDown ^ 2)) * q11EdgeS001G008082F02AtanH3)) = N3.frac (1224161543218369038467284971341410369035779373911032992573712827713002976893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224161543218369038467284971341410369035779373911032992573712827713002976893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224161543218369038467284971341410369035779373911032992573712827713002976893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082F02AtanDown ^ 2)) * q11EdgeS001G008082F02AtanH3)) = q11EdgeS001G008082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F02AtanDown ^ 2) 2 3 q11EdgeS001G008082F02AtanH3 q11EdgeS001G008082F02AtanH2 q11EdgeS001G008082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_44e029bb9ec97318 : q11EdgeS001G008082F02AtanH1 = N3.frac (2466619091474515986256203656294048368930143509682870316633703114860220952345078380986044832800730907) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G008082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F02AtanH1_exact : hsum (-q11EdgeS001G008082F02AtanDown ^ 2) 1 5 = q11EdgeS001G008082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G008082F02AtanDown = N3.frac (19086065981) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19086065981 : Int) * (19086065981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (364277914631085492361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanDown) = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F02AtanDown ^ 2) = (q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanDown) := pow_two q11EdgeS001G008082F02AtanDown
  have hBridge8 : (q11EdgeS001G008082F02AtanDown ^ 2) = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F02AtanDown ^ 2)) = N3.frac (-364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F02AtanH1 = N3.frac (2466619091474515986256203656294048368930143509682870316633703114860220952345078380986044832800730907) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_44e029bb9ec97318
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F02AtanH2 = N3.frac (1224161543218369038467284971341410369035779373911032992573712827713002976893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_58a8ad462b2bbb51
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-364277914631085492361 : Int) * (1224161543218369038467284971341410369035779373911032992573712827713002976893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-445935014135158910046414331784323435980213639063632655129942174442830931561454290476377611014373 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F02AtanDown ^ 2)) * q11EdgeS001G008082F02AtanH2) = N3.frac (-445935014135158910046414331784323435980213639063632655129942174442830931561454290476377611014373) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-445935014135158910046414331784323435980213639063632655129942174442830931561454290476377611014373 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466619091474515986256203656294048368930143509682870316633703114860220952345078380986044832800730907 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082F02AtanDown ^ 2)) * q11EdgeS001G008082F02AtanH2)) = N3.frac (2466619091474515986256203656294048368930143509682870316633703114860220952345078380986044832800730907) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466619091474515986256203656294048368930143509682870316633703114860220952345078380986044832800730907 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466619091474515986256203656294048368930143509682870316633703114860220952345078380986044832800730907 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082F02AtanDown ^ 2)) * q11EdgeS001G008082F02AtanH2)) = q11EdgeS001G008082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F02AtanDown ^ 2) 1 4 q11EdgeS001G008082F02AtanH2 q11EdgeS001G008082F02AtanH1 q11EdgeS001G008082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ce1ed650e818938d : q11EdgeS001G008082F02AtanH0 = N3.frac (8946597292712306703766316631034291513848458579132331328566136222755826934099927118955525113333234742048949133700525299446413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G008082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F02AtanH0_exact : hsum (-q11EdgeS001G008082F02AtanDown ^ 2) 0 6 = q11EdgeS001G008082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G008082F02AtanDown = N3.frac (19086065981) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19086065981 : Int) * (19086065981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (364277914631085492361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanDown) = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F02AtanDown ^ 2) = (q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanDown) := pow_two q11EdgeS001G008082F02AtanDown
  have hBridge8 : (q11EdgeS001G008082F02AtanDown ^ 2) = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F02AtanDown ^ 2)) = N3.frac (-364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F02AtanH0 = N3.frac (8946597292712306703766316631034291513848458579132331328566136222755826934099927118955525113333234742048949133700525299446413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce1ed650e818938d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F02AtanH1 = N3.frac (2466619091474515986256203656294048368930143509682870316633703114860220952345078380986044832800730907) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_44e029bb9ec97318
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-364277914631085492361 : Int) * (2466619091474515986256203656294048368930143509682870316633703114860220952345078380986044832800730907 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-898534858831559391443299956144630703971993020928143392098447657517076188427620436196035782442843876455357185044765101427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F02AtanDown ^ 2)) * q11EdgeS001G008082F02AtanH1) = N3.frac (-898534858831559391443299956144630703971993020928143392098447657517076188427620436196035782442843876455357185044765101427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-898534858831559391443299956144630703971993020928143392098447657517076188427620436196035782442843876455357185044765101427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946597292712306703766316631034291513848458579132331328566136222755826934099927118955525113333234742048949133700525299446413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082F02AtanDown ^ 2)) * q11EdgeS001G008082F02AtanH1)) = N3.frac (8946597292712306703766316631034291513848458579132331328566136222755826934099927118955525113333234742048949133700525299446413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946597292712306703766316631034291513848458579132331328566136222755826934099927118955525113333234742048949133700525299446413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946597292712306703766316631034291513848458579132331328566136222755826934099927118955525113333234742048949133700525299446413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082F02AtanDown ^ 2)) * q11EdgeS001G008082F02AtanH1)) = q11EdgeS001G008082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F02AtanDown ^ 2) 0 5 q11EdgeS001G008082F02AtanH1 q11EdgeS001G008082F02AtanH0 q11EdgeS001G008082F02AtanH1_exact hBridge33
theorem q11EdgeS001G008082F02AtanP0_exact : (q11EdgeS001G008082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G008082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G008082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4ce5c94a0033f42b : q11EdgeS001G008082F02AtanP1 = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G008082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F02AtanP1_exact : (q11EdgeS001G008082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G008082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G008082F02AtanP1 = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4ce5c94a0033f42b
  have hBridge2 : q11EdgeS001G008082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082F02AtanDown = N3.frac (19086065981) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19086065981 : Int) * (19086065981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (364277914631085492361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanDown) = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F02AtanDown ^ 2) = (q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanDown) := pow_two q11EdgeS001G008082F02AtanDown
  have hBridge10 : (q11EdgeS001G008082F02AtanDown ^ 2) = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (364277914631085492361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (364277914631085492361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F02AtanP0 * (q11EdgeS001G008082F02AtanDown ^ 2)) = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (364277914631085492361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (364277914631085492361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F02AtanP0 * (q11EdgeS001G008082F02AtanDown ^ 2)) = q11EdgeS001G008082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F02AtanDown ^ 2) 0 q11EdgeS001G008082F02AtanP0 q11EdgeS001G008082F02AtanP1 q11EdgeS001G008082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d23757da222039d6 : q11EdgeS001G008082F02AtanP2 = N3.frac (132698399087972409824124928576525789354321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G008082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F02AtanP2_exact : (q11EdgeS001G008082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G008082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G008082F02AtanP2 = N3.frac (132698399087972409824124928576525789354321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d23757da222039d6
  have hBridge2 : q11EdgeS001G008082F02AtanP1 = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4ce5c94a0033f42b
  have hBridge3 : q11EdgeS001G008082F02AtanDown = N3.frac (19086065981) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19086065981 : Int) * (19086065981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (364277914631085492361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanDown) = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F02AtanDown ^ 2) = (q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanDown) := pow_two q11EdgeS001G008082F02AtanDown
  have hBridge10 : (q11EdgeS001G008082F02AtanDown ^ 2) = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (364277914631085492361 : Int) * (364277914631085492361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (132698399087972409824124928576525789354321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F02AtanP1 * (q11EdgeS001G008082F02AtanDown ^ 2)) = N3.frac (132698399087972409824124928576525789354321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (132698399087972409824124928576525789354321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (132698399087972409824124928576525789354321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F02AtanP1 * (q11EdgeS001G008082F02AtanDown ^ 2)) = q11EdgeS001G008082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F02AtanDown ^ 2) 1 q11EdgeS001G008082F02AtanP1 q11EdgeS001G008082F02AtanP2 q11EdgeS001G008082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_09250409b4579ddb : q11EdgeS001G008082F02AtanP3 = N3.frac (48339096094650126464234877464297357879886197407879840567841881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G008082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F02AtanP3_exact : (q11EdgeS001G008082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G008082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G008082F02AtanP3 = N3.frac (48339096094650126464234877464297357879886197407879840567841881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_09250409b4579ddb
  have hBridge2 : q11EdgeS001G008082F02AtanP2 = N3.frac (132698399087972409824124928576525789354321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d23757da222039d6
  have hBridge3 : q11EdgeS001G008082F02AtanDown = N3.frac (19086065981) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19086065981 : Int) * (19086065981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (364277914631085492361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanDown) = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F02AtanDown ^ 2) = (q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanDown) := pow_two q11EdgeS001G008082F02AtanDown
  have hBridge10 : (q11EdgeS001G008082F02AtanDown ^ 2) = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (132698399087972409824124928576525789354321 : Int) * (364277914631085492361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (48339096094650126464234877464297357879886197407879840567841881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F02AtanP2 * (q11EdgeS001G008082F02AtanDown ^ 2)) = N3.frac (48339096094650126464234877464297357879886197407879840567841881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48339096094650126464234877464297357879886197407879840567841881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (48339096094650126464234877464297357879886197407879840567841881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F02AtanP2 * (q11EdgeS001G008082F02AtanDown ^ 2)) = q11EdgeS001G008082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F02AtanDown ^ 2) 2 q11EdgeS001G008082F02AtanP2 q11EdgeS001G008082F02AtanP3 q11EdgeS001G008082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_27dd2e37246c19cd : q11EdgeS001G008082F02AtanP4 = N3.frac (17608865120510796887405644086452434705901007845674079474505907018398909294081371041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G008082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F02AtanP4_exact : (q11EdgeS001G008082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G008082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G008082F02AtanP4 = N3.frac (17608865120510796887405644086452434705901007845674079474505907018398909294081371041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27dd2e37246c19cd
  have hBridge2 : q11EdgeS001G008082F02AtanP3 = N3.frac (48339096094650126464234877464297357879886197407879840567841881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_09250409b4579ddb
  have hBridge3 : q11EdgeS001G008082F02AtanDown = N3.frac (19086065981) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19086065981 : Int) * (19086065981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (364277914631085492361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanDown) = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F02AtanDown ^ 2) = (q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanDown) := pow_two q11EdgeS001G008082F02AtanDown
  have hBridge10 : (q11EdgeS001G008082F02AtanDown ^ 2) = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48339096094650126464234877464297357879886197407879840567841881 : Int) * (364277914631085492361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (17608865120510796887405644086452434705901007845674079474505907018398909294081371041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F02AtanP3 * (q11EdgeS001G008082F02AtanDown ^ 2)) = N3.frac (17608865120510796887405644086452434705901007845674079474505907018398909294081371041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17608865120510796887405644086452434705901007845674079474505907018398909294081371041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (17608865120510796887405644086452434705901007845674079474505907018398909294081371041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F02AtanP3 * (q11EdgeS001G008082F02AtanDown ^ 2)) = q11EdgeS001G008082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F02AtanDown ^ 2) 3 q11EdgeS001G008082F02AtanP3 q11EdgeS001G008082F02AtanP4 q11EdgeS001G008082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c51697b5c970eb30 : q11EdgeS001G008082F02AtanP5 = N3.frac (6414520665119731019117816753144185753115985434700529363256578338444318775432335546836209460607412117801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G008082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F02AtanP5_exact : (q11EdgeS001G008082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G008082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G008082F02AtanP5 = N3.frac (6414520665119731019117816753144185753115985434700529363256578338444318775432335546836209460607412117801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c51697b5c970eb30
  have hBridge2 : q11EdgeS001G008082F02AtanP4 = N3.frac (17608865120510796887405644086452434705901007845674079474505907018398909294081371041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27dd2e37246c19cd
  have hBridge3 : q11EdgeS001G008082F02AtanDown = N3.frac (19086065981) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19086065981 : Int) * (19086065981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (364277914631085492361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanDown) = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F02AtanDown ^ 2) = (q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanDown) := pow_two q11EdgeS001G008082F02AtanDown
  have hBridge10 : (q11EdgeS001G008082F02AtanDown ^ 2) = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17608865120510796887405644086452434705901007845674079474505907018398909294081371041 : Int) * (364277914631085492361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6414520665119731019117816753144185753115985434700529363256578338444318775432335546836209460607412117801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F02AtanP4 * (q11EdgeS001G008082F02AtanDown ^ 2)) = N3.frac (6414520665119731019117816753144185753115985434700529363256578338444318775432335546836209460607412117801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6414520665119731019117816753144185753115985434700529363256578338444318775432335546836209460607412117801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6414520665119731019117816753144185753115985434700529363256578338444318775432335546836209460607412117801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F02AtanP4 * (q11EdgeS001G008082F02AtanDown ^ 2)) = q11EdgeS001G008082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F02AtanDown ^ 2) 4 q11EdgeS001G008082F02AtanP4 q11EdgeS001G008082F02AtanP5 q11EdgeS001G008082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_429ffa73546cd81e : q11EdgeS001G008082F02AtanP6 = N3.frac (2336668211247819108092227056285468616898983035036735309140542791704198011754825850326495751192424682481225457602481817618161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G008082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F02AtanP6_exact : (q11EdgeS001G008082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G008082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G008082F02AtanP6 = N3.frac (2336668211247819108092227056285468616898983035036735309140542791704198011754825850326495751192424682481225457602481817618161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_429ffa73546cd81e
  have hBridge2 : q11EdgeS001G008082F02AtanP5 = N3.frac (6414520665119731019117816753144185753115985434700529363256578338444318775432335546836209460607412117801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c51697b5c970eb30
  have hBridge3 : q11EdgeS001G008082F02AtanDown = N3.frac (19086065981) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19086065981 : Int) * (19086065981 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (364277914631085492361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanDown) = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F02AtanDown ^ 2) = (q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanDown) := pow_two q11EdgeS001G008082F02AtanDown
  have hBridge10 : (q11EdgeS001G008082F02AtanDown ^ 2) = N3.frac (364277914631085492361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6414520665119731019117816753144185753115985434700529363256578338444318775432335546836209460607412117801 : Int) * (364277914631085492361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2336668211247819108092227056285468616898983035036735309140542791704198011754825850326495751192424682481225457602481817618161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F02AtanP5 * (q11EdgeS001G008082F02AtanDown ^ 2)) = N3.frac (2336668211247819108092227056285468616898983035036735309140542791704198011754825850326495751192424682481225457602481817618161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2336668211247819108092227056285468616898983035036735309140542791704198011754825850326495751192424682481225457602481817618161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2336668211247819108092227056285468616898983035036735309140542791704198011754825850326495751192424682481225457602481817618161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F02AtanP5 * (q11EdgeS001G008082F02AtanDown ^ 2)) = q11EdgeS001G008082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F02AtanDown ^ 2) 5 q11EdgeS001G008082F02AtanP5 q11EdgeS001G008082F02AtanP6 q11EdgeS001G008082F02AtanP5_exact hBridge19
def q11EdgeS001G008082F02AtanSeries : QI := ⟨((2683597109695985307640856252241419961240370067478760408585411725435786091720038216310663896103816781177327978153607014079897430182854693851974507237510464611499 : Rat) / (45045 * 2 ^ 520)), ((2683597109836604471090149185083337185630750291380448432055475267822839096566905871892423856882557168014860230777618857396297454343251485466708110340863780510549 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G008082F02AtanShifted : QI := ⟨((2683597109695985307640856252241419961240370067478760408585411725435786091720038216310663896103816781177327978153607014079897430182854693851974507237510464611499 : Rat) / (45045 * 2 ^ 520)), ((2683597109836604471090149185083337185630750291380448432055475267822839096566905871892423856882557168014860230777618857396297454343251485466708110340863780510549 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G008082F02AtanPositive : QI := ⟨((4581089042907435146662582518277026049387009031899154468375814764822155436593949724749847260384960434469415210041000923268255379561534670472512900118286469577626026762591311807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4581089042910117244368849969741552712421806309876873611616739940014500883853133640305406265025904131998391345297920782093724984149604012699312655271503239872776659482793437249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G008082F02AtanValue : QI := ⟨((1708024676877 : Rat) / 1099511627776), ((1708024676879 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_494a856cf5ae0edf : q11EdgeS001G008082F02AtanSeries.lo = N3.frac (2683597109695985307640856252241419961240370067478760408585411725435786091720038216310663896103816781177327978153607014079897430182854693851974507237510464611499) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4e7e34570fb02470 : q11EdgeS001G008082F02AtanSeries.hi = N3.frac (2683597109836604471090149185083337185630750291380448432055475267822839096566905871892423856882557168014860230777618857396297454343251485466708110340863780510549) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F02AtanSeries_exact : atser q11EdgeS001G008082F02AtanRatio = q11EdgeS001G008082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G008082F02AtanRatio q11EdgeS001G008082F02AtanDown q11EdgeS001G008082F02AtanUp q11EdgeS001G008082F02AtanH0 q11EdgeS001G008082F02AtanP6 q11EdgeS001G008082F02AtanSeries
    q11EdgeS001G008082F02AtanDown_exact q11EdgeS001G008082F02AtanUp_exact q11EdgeS001G008082F02AtanH0_exact q11EdgeS001G008082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F02AtanDown = N3.frac (19086065981) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G008082F02AtanUp = N3.frac (9543032991) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G008082F02AtanH0 = N3.frac (8946597292712306703766316631034291513848458579132331328566136222755826934099927118955525113333234742048949133700525299446413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce1ed650e818938d
  have hBridge7 : q11EdgeS001G008082F02AtanP6 = N3.frac (2336668211247819108092227056285468616898983035036735309140542791704198011754825850326495751192424682481225457602481817618161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_429ffa73546cd81e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (19086065981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19086065981 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G008082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (19086065981 : Int) * (8946597292712306703766316631034291513848458579132331328566136222755826934099927118955525113333234742048949133700525299446413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (170755346234143056198792540425258120106900055676465185467366666069751826516448147839676388117580621126907758297521016559594021291776153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanH0) = N3.frac (170755346234143056198792540425258120106900055676465185467366666069751826516448147839676388117580621126907758297521016559594021291776153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19086065981 : Int) * (2336668211247819108092227056285468616898983035036735309140542791704198011754825850326495751192424682481225457602481817618161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (44597803655581121839400816629497854793638801818510764869088832124620262687041619774495928299774776917209643877537886040413029109880941 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanP6) = N3.frac (44597803655581121839400816629497854793638801818510764869088832124620262687041619774495928299774776917209643877537886040413029109880941) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (44597803655581121839400816629497854793638801818510764869088832124620262687041619774495928299774776917209643877537886040413029109880941 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (44597803655581121839400816629497854793638801818510764869088832124620262687041619774495928299774776917209643877537886040413029109880941 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanP6) / (13 : Rat)) = N3.frac (44597803655581121839400816629497854793638801818510764869088832124620262687041619774495928299774776917209643877537886040413029109880941) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((170755346234143056198792540425258120106900055676465185467366666069751826516448147839676388117580621126907758297521016559594021291776153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (44597803655581121839400816629497854793638801818510764869088832124620262687041619774495928299774776917209643877537886040413029109880941 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2683597109695985307640856252241419961240370067478760408585411725435786091720038216310663896103816781177327978153607014079897430182854693851974507237510464611499 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanH0) - ((q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanP6) / (13 : Rat))) = N3.frac (2683597109695985307640856252241419961240370067478760408585411725435786091720038216310663896103816781177327978153607014079897430182854693851974507237510464611499) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((170755346234143056198792540425258120106900055676465185467366666069751826516448147839676388117580621126907758297521016559594021291776153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (44597803655581121839400816629497854793638801818510764869088832124620262687041619774495928299774776917209643877537886040413029109880941 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2683597109695985307641165315020753138414717115138002828719131642332388371320581001917287514524237979602365234936724453283933693014926031402234569529241939532629 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanH0) + ((q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanP6) / (13 : Rat))) = N3.frac (2683597109695985307641165315020753138414717115138002828719131642332388371320581001917287514524237979602365234936724453283933693014926031402234569529241939532629) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9543032991 : Int) * 1099511627776 - (19086065981 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G008082F02AtanUp - q11EdgeS001G008082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2683597109695985307641165315020753138414717115138002828719131642332388371320581001917287514524237979602365234936724453283933693014926031402234569529241939532629 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2683597109836604471090149185083337185630750291380448432055475267822839096566905871892423856882557168014860230777618857396297454343251485466708110340863780510549 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanH0) + ((q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G008082F02AtanUp - q11EdgeS001G008082F02AtanDown)) = N3.frac (2683597109836604471090149185083337185630750291380448432055475267822839096566905871892423856882557168014860230777618857396297454343251485466708110340863780510549) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G008082F02AtanSeries.lo = N3.frac (2683597109695985307640856252241419961240370067478760408585411725435786091720038216310663896103816781177327978153607014079897430182854693851974507237510464611499) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_494a856cf5ae0edf
  have hBridge52 : q11EdgeS001G008082F02AtanSeries.hi = N3.frac (2683597109836604471090149185083337185630750291380448432055475267822839096566905871892423856882557168014860230777618857396297454343251485466708110340863780510549) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e7e34570fb02470
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2683597109695985307640856252241419961240370067478760408585411725435786091720038216310663896103816781177327978153607014079897430182854693851974507237510464611499 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2683597109695985307640856252241419961240370067478760408585411725435786091720038216310663896103816781177327978153607014079897430182854693851974507237510464611499 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanH0) - ((q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanP6) / (13 : Rat))) = q11EdgeS001G008082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2683597109836604471090149185083337185630750291380448432055475267822839096566905871892423856882557168014860230777618857396297454343251485466708110340863780510549 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2683597109836604471090149185083337185630750291380448432055475267822839096566905871892423856882557168014860230777618857396297454343251485466708110340863780510549 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanH0) + ((q11EdgeS001G008082F02AtanDown * q11EdgeS001G008082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G008082F02AtanUp - q11EdgeS001G008082F02AtanDown)) = q11EdgeS001G008082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_287c37a7dfefe6b1 : q11EdgeS001G008082F02AtanShifted.lo = N3.frac (2683597109695985307640856252241419961240370067478760408585411725435786091720038216310663896103816781177327978153607014079897430182854693851974507237510464611499) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_04013d0187f82f9c : q11EdgeS001G008082F02AtanShifted.hi = N3.frac (2683597109836604471090149185083337185630750291380448432055475267822839096566905871892423856882557168014860230777618857396297454343251485466708110340863780510549) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F02AtanShifted_exact : atanS q11EdgeS001G008082F02AtanReduced = q11EdgeS001G008082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G008082F02AtanReduced q11EdgeS001G008082F02AtanRatio q11EdgeS001G008082F02AtanIndex q11EdgeS001G008082F02AtanSeries q11EdgeS001G008082F02AtanShifted
    q11EdgeS001G008082F02AtanIndex_exact q11EdgeS001G008082F02AtanRatio_exact q11EdgeS001G008082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F02AtanSeries.lo = N3.frac (2683597109695985307640856252241419961240370067478760408585411725435786091720038216310663896103816781177327978153607014079897430182854693851974507237510464611499) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_494a856cf5ae0edf
  have hBridge5 : q11EdgeS001G008082F02AtanSeries.hi = N3.frac (2683597109836604471090149185083337185630750291380448432055475267822839096566905871892423856882557168014860230777618857396297454343251485466708110340863780510549) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e7e34570fb02470
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2683597109695985307640856252241419961240370067478760408585411725435786091720038216310663896103816781177327978153607014079897430182854693851974507237510464611499 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2683597109695985307640856252241419961240370067478760408585411725435786091720038216310663896103816781177327978153607014079897430182854693851974507237510464611499 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G008082F02AtanSeries.lo) = N3.frac (2683597109695985307640856252241419961240370067478760408585411725435786091720038216310663896103816781177327978153607014079897430182854693851974507237510464611499) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2683597109836604471090149185083337185630750291380448432055475267822839096566905871892423856882557168014860230777618857396297454343251485466708110340863780510549 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2683597109836604471090149185083337185630750291380448432055475267822839096566905871892423856882557168014860230777618857396297454343251485466708110340863780510549 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G008082F02AtanSeries.hi) = N3.frac (2683597109836604471090149185083337185630750291380448432055475267822839096566905871892423856882557168014860230777618857396297454343251485466708110340863780510549) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G008082F02AtanShifted.lo = N3.frac (2683597109695985307640856252241419961240370067478760408585411725435786091720038216310663896103816781177327978153607014079897430182854693851974507237510464611499) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_287c37a7dfefe6b1
  have hBridge17 : q11EdgeS001G008082F02AtanShifted.hi = N3.frac (2683597109836604471090149185083337185630750291380448432055475267822839096566905871892423856882557168014860230777618857396297454343251485466708110340863780510549) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04013d0187f82f9c
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2683597109695985307640856252241419961240370067478760408585411725435786091720038216310663896103816781177327978153607014079897430182854693851974507237510464611499 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2683597109695985307640856252241419961240370067478760408585411725435786091720038216310663896103816781177327978153607014079897430182854693851974507237510464611499 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G008082F02AtanSeries.lo) = q11EdgeS001G008082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2683597109836604471090149185083337185630750291380448432055475267822839096566905871892423856882557168014860230777618857396297454343251485466708110340863780510549 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2683597109836604471090149185083337185630750291380448432055475267822839096566905871892423856882557168014860230777618857396297454343251485466708110340863780510549 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G008082F02AtanSeries.hi) = q11EdgeS001G008082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G008082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bed4d3356a9d6791 : q11EdgeS001G008082F02AtanPositive.lo = N3.frac (4581089042907435146662582518277026049387009031899154468375814764822155436593949724749847260384960434469415210041000923268255379561534670472512900118286469577626026762591311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_70a68132c179da40 : q11EdgeS001G008082F02AtanPositive.hi = N3.frac (4581089042910117244368849969741552712421806309876873611616739940014500883853133640305406265025904131998391345297920782093724984149604012699312655271503239872776659482793437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F02AtanPositive_exact : atanP q11EdgeS001G008082F02AtanMagnitude = q11EdgeS001G008082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G008082F02AtanMagnitude q11EdgeS001G008082F02AtanReduced q11EdgeS001G008082F02AtanShifted q11EdgeS001G008082F02AtanPositive
    q11EdgeS001G008082F02AtanReduced_exact q11EdgeS001G008082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F02AtanMagnitude = N3.frac (6137068225456785035549) (106531378225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt7 : (1 : Int) * 106531378225000000000 < (6137068225456785035549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6030536847231785035548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G008082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G008082F02AtanShifted.lo = N3.frac (2683597109695985307640856252241419961240370067478760408585411725435786091720038216310663896103816781177327978153607014079897430182854693851974507237510464611499) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_287c37a7dfefe6b1
  have hBridge24 : q11EdgeS001G008082F02AtanShifted.hi = N3.frac (2683597109836604471090149185083337185630750291380448432055475267822839096566905871892423856882557168014860230777618857396297454343251485466708110340863780510549) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04013d0187f82f9c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2683597109836604471090149185083337185630750291380448432055475267822839096566905871892423856882557168014860230777618857396297454343251485466708110340863780510549 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4581089042907435146662582518277026049387009031899154468375814764822155436593949724749847260384960434469415210041000923268255379561534670472512900118286469577626026762591311807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082F02AtanShifted.hi) = N3.frac (4581089042907435146662582518277026049387009031899154468375814764822155436593949724749847260384960434469415210041000923268255379561534670472512900118286469577626026762591311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2683597109695985307640856252241419961240370067478760408585411725435786091720038216310663896103816781177327978153607014079897430182854693851974507237510464611499 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4581089042910117244368849969741552712421806309876873611616739940014500883853133640305406265025904131998391345297920782093724984149604012699312655271503239872776659482793437249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082F02AtanShifted.lo) = N3.frac (4581089042910117244368849969741552712421806309876873611616739940014500883853133640305406265025904131998391345297920782093724984149604012699312655271503239872776659482793437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G008082F02AtanPositive.lo = N3.frac (4581089042907435146662582518277026049387009031899154468375814764822155436593949724749847260384960434469415210041000923268255379561534670472512900118286469577626026762591311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bed4d3356a9d6791
  have hBridge46 : q11EdgeS001G008082F02AtanPositive.hi = N3.frac (4581089042910117244368849969741552712421806309876873611616739940014500883853133640305406265025904131998391345297920782093724984149604012699312655271503239872776659482793437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70a68132c179da40
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4581089042907435146662582518277026049387009031899154468375814764822155436593949724749847260384960434469415210041000923268255379561534670472512900118286469577626026762591311807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4581089042907435146662582518277026049387009031899154468375814764822155436593949724749847260384960434469415210041000923268255379561534670472512900118286469577626026762591311807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082F02AtanShifted.hi) = q11EdgeS001G008082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4581089042910117244368849969741552712421806309876873611616739940014500883853133640305406265025904131998391345297920782093724984149604012699312655271503239872776659482793437249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4581089042910117244368849969741552712421806309876873611616739940014500883853133640305406265025904131998391345297920782093724984149604012699312655271503239872776659482793437249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082F02AtanShifted.lo) = q11EdgeS001G008082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G008082F02AtanValue_exact : atanI q11EdgeS001G008082F02AtanArgument = q11EdgeS001G008082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G008082F02AtanArgument q11EdgeS001G008082F02AtanMagnitude q11EdgeS001G008082F02AtanPositive q11EdgeS001G008082F02AtanValue
    q11EdgeS001G008082F02AtanMagnitude_exact q11EdgeS001G008082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F02AtanArgument = N3.frac (6137068225456785035549) (106531378225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt7 : (0 : Int) * 106531378225000000000 ≤ (6137068225456785035549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6137068225456785035549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G008082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082F02AtanPositive.lo = N3.frac (4581089042907435146662582518277026049387009031899154468375814764822155436593949724749847260384960434469415210041000923268255379561534670472512900118286469577626026762591311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bed4d3356a9d6791
  have hBridge10 : q11EdgeS001G008082F02AtanPositive.hi = N3.frac (4581089042910117244368849969741552712421806309876873611616739940014500883853133640305406265025904131998391345297920782093724984149604012699312655271503239872776659482793437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70a68132c179da40
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1708024676877 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4581089042907435146662582518277026049387009031899154468375814764822155436593949724749847260384960434469415210041000923268255379561534670472512900118286469577626026762591311807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2529422836249611634948252848860157304147923962243139585200214414104065964811476883270339472905001815245969421223081447030795773050975946673896074994766198720112748749737951232 rfl
  have hInt13 : (4581089042907435146662582518277026049387009031899154468375814764822155436593949724749847260384960434469415210041000923268255379561534670472512900118286469577626026762591311807 : Int) * 1099511627776 < ((1708024676877 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 419574762404022575746629749011826772084048857037057483645282779413740972369494423223998553271405239931264392507437420941408053371212203927847595510502639679887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G008082F02AtanPositive.lo) = N3.frac (1708024676877) 1099511627776 := root129_rdn_cert (1708024676877 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1708024676879 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4581089042910117244368849969741552712421806309876873611616739940014500883853133640305406265025904131998391345297920782093724984149604012699312655271503239872776659482793437249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2529422852468378901222156645731576467371883787548690032308433831834323785480514135154344733581334163062233552664767007297792367578999155783767794292053501625878453218101428223 rfl
  have hInt17 : (4581089042910117244368849969741552712421806309876873611616739940014500883853133640305406265025904131998391345297920782093724984149604012699312655271503239872776659482793437249 : Int) * 1099511627776 ≤ (1708024676879 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 419574746185255309472725952140407608860089031731507036537063361683483151700457171339993292595072892115000261065751860674411458843188994817975876213215336774121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G008082F02AtanPositive.hi) = N3.frac (1708024676879) 1099511627776 := root129_rup_cert (1708024676879 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G008082F02AtanValue.lo = N3.frac (1708024676877) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G008082F02AtanValue.hi = N3.frac (1708024676879) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1708024676877 : Int) * 1099511627776 = (1708024676877 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G008082F02AtanPositive.lo) = q11EdgeS001G008082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1708024676879 : Int) * 1099511627776 = (1708024676879 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G008082F02AtanPositive.hi) = q11EdgeS001G008082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G008082F02 : EV := ⟨⟨((3325750232417 : Rat) / 1099511627776), ((3325750232529 : Rat) / 1099511627776)⟩, ⟨((3496381315277 : Rat) / 2199023255552), ((1748190657661 : Rat) / 1099511627776)⟩, ⟨((1708024676877 : Rat) / 1099511627776), ((1708024676879 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G008082F02AtU_exact : edge q11EdgeS001G008082F02U q11EdgeS001G008082Y = q11EdgeS001G008082F02 := by
  refine q11Edge082_exact q11EdgeS001G008082F02U q11EdgeS001G008082Y q11EdgeS001G008082F02LogArgument q11EdgeS001G008082F02AtanArgument q11EdgeS001G008082F02LogValue q11EdgeS001G008082F02AtanValue q11EdgeS001G008082F02
    q11EdgeS001G008082F02LogArgument_exact q11EdgeS001G008082F02AtanArgument_exact q11EdgeS001G008082F02LogValue_exact q11EdgeS001G008082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F02U = N3.frac (6137068225456785035549) (1251731307114131005000) := rfl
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
  have hInt18 : (0 : Int) * 1251731307114131005000 ≤ (6137068225456785035549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6137068225456785035549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G008082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250346261422826201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250346261422826200 rfl
  have hInt22 : (0 : Int) * 250346261422826201 ≤ (21306275645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21306275645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G008082F02LogValue.lo = N3.frac (3496381315277) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G008082F02LogValue.hi = N3.frac (1748190657661) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3496381315277 : Int) * (2199023255552 : Int) = (3496381315277 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F02LogValue.lo) = N3.frac (3496381315277) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1748190657661 : Int) * (1099511627776 : Int) = (1748190657661 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F02LogValue.hi) = N3.frac (1748190657661) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G008082F02AtanValue.lo = N3.frac (1708024676877) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G008082F02AtanValue.hi = N3.frac (1708024676879) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3496381315277 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1297358059725 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F02LogValue.lo) - (1 : Rat)) = N3.frac (1297358059725) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110103450161859068025540863590400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6137068225456785035549 : Int) * (1297358059725 : Int) * (110103450161859068025540863590400 : Int) = (318478997015142539422250631606561 : Int) * 1251731307114131005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F02LogValue.lo) - (1 : Rat))) = N3.frac (318478997015142539422250631606561) (110103450161859068025540863590400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (21306275645000000 : Int) * (1708024676877 : Int) * (4300916021947619844747689984 : Int) = (568619446468803433760390625 : Int) * 250346261422826201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G008082Y * q11EdgeS001G008082F02AtanValue.lo) = N3.frac (568619446468803433760390625) (4300916021947619844747689984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110103450161859068025540863590400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6476673538932886354443580211200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((318478997015142539422250631606561 : Int) * 4300916021947619844747689984 + (568619446468803433760390625 : Int) * 110103450161859068025540863590400) * (6476673538932886354443580211200 : Int) = (19590332637926112195677448918033 : Int) * 110103450161859068025540863590400 * 4300916021947619844747689984 := rfl
  have hBridge57 : ((q11EdgeS001G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F02AtanValue.lo)) = N3.frac (19590332637926112195677448918033) (6476673538932886354443580211200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1748190657661 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (648679029885 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F02LogValue.hi) - (1 : Rat)) = N3.frac (648679029885) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (275258625404647670063852158976000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6137068225456785035549 : Int) * (648679029885 : Int) * (275258625404647670063852158976000 : Int) = (796197492565473155570182111676373 : Int) * 1251731307114131005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F02LogValue.hi) - (1 : Rat))) = N3.frac (796197492565473155570182111676373) (275258625404647670063852158976000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (21306275645000000 : Int) * (1708024676879 : Int) * (4300916021947619844747689984 : Int) = (568619446469469254874296875 : Int) * 250346261422826201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G008082Y * q11EdgeS001G008082F02AtanValue.hi) = N3.frac (568619446469469254874296875) (4300916021947619844747689984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (275258625404647670063852158976000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (275258625404647670063852158976000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((796197492565473155570182111676373 : Int) * 4300916021947619844747689984 + (568619446469469254874296875 : Int) * 275258625404647670063852158976000) * (275258625404647670063852158976000 : Int) = (832589137139519187882137111676373 : Int) * 275258625404647670063852158976000 * 4300916021947619844747689984 := rfl
  have hBridge77 : ((q11EdgeS001G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F02AtanValue.hi)) = N3.frac (832589137139519187882137111676373) (275258625404647670063852158976000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6476673538932886354443580211200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3325750232417 : Int) * 6476673538932886354443580211200 ≤ (19590332637926112195677448918033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4358961629132562809571883614208 rfl
  have hInt80 : (19590332637926112195677448918033 : Int) * 1099511627776 < ((3325750232417 : Int)+1) * 6476673538932886354443580211200 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2117711909800323544871696596991 rfl
  have hBridge81 : (rdn ((q11EdgeS001G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F02AtanValue.lo))) = N3.frac (3325750232417) 1099511627776 := root129_rdn_cert (3325750232417 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (275258625404647670063852158976000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3325750232529 : Int)-1) * 275258625404647670063852158976000 < (832589137139519187882137111676373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43401879504407371061150978408447 rfl
  have hInt84 : (832589137139519187882137111676373 : Int) * 1099511627776 ≤ (3325750232529 : Int) * 275258625404647670063852158976000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231856745900240299002701180567552 rfl
  have hBridge85 : (rup ((q11EdgeS001G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F02AtanValue.hi))) = N3.frac (3325750232529) 1099511627776 := root129_rup_cert (3325750232529 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G008082F02.g.lo = N3.frac (3325750232417) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3325750232417 : Int) * 1099511627776 = (3325750232417 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F02AtanValue.lo))) = q11EdgeS001G008082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G008082F02.g.hi = N3.frac (3325750232529) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3325750232529 : Int) * 1099511627776 = (3325750232529 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G008082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F02AtanValue.hi))) = q11EdgeS001G008082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G008082F02.l.lo = N3.frac (3496381315277) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3496381315277 : Int) * 2199023255552 = (3496381315277 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F02LogValue.lo) = q11EdgeS001G008082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G008082F02.l.hi = N3.frac (1748190657661) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1748190657661 : Int) * 1099511627776 = (1748190657661 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F02LogValue.hi) = q11EdgeS001G008082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G008082F02.a.lo = N3.frac (1708024676877) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1708024676877 : Int) * 1099511627776 = (1708024676877 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G008082F02AtanValue.lo = q11EdgeS001G008082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G008082F02.a.hi = N3.frac (1708024676879) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1708024676879 : Int) * 1099511627776 = (1708024676879 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G008082F02AtanValue.hi = q11EdgeS001G008082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G008082F02_exact : edge (q11EdgeS001G008082X + frequencyEdge 2) q11EdgeS001G008082Y = q11EdgeS001G008082F02 := by
  rw [q11EdgeS001G008082F02U_exact]
  exact q11EdgeS001G008082F02AtU_exact

end Li2Lean.P0.Q11Data
end
