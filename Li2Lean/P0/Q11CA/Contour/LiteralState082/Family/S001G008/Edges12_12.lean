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
def q11EdgeS001G008082F03U : Rat := ((7388799532570916040549 : Rat) / 1251731307114131005000)
def q11EdgeS001G008082F03LogArgument : Rat := ((54605707467066705374916058571492147412221401 : Rat) / 1566831265209650953128772956302310025000000)
def q11EdgeS001G008082F03AtanArgument : Rat := ((7388799532570916040549 : Rat) / 106531378225000000000)
theorem q11EdgeS001G008082F03U_exact : q11EdgeS001G008082X + frequencyEdge 3 = q11EdgeS001G008082F03U := by
  have hBridge1 : q11EdgeS001G008082X = N3.frac (3007739957671457523049) (1251731307114131005000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007739957671457523049 : Int) * 2 + (7 : Int) * 1251731307114131005000) * (1251731307114131005000 : Int) = (7388799532570916040549 : Int) * 1251731307114131005000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G008082X + frequencyEdge 3) = N3.frac (7388799532570916040549) (1251731307114131005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G008082F03U = N3.frac (7388799532570916040549) (1251731307114131005000) := rfl
  have hInt9 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7388799532570916040549 : Int) * 1251731307114131005000 = (7388799532570916040549 : Int) * 1251731307114131005000 := rfl
  have hBridge12 : (q11EdgeS001G008082X + frequencyEdge 3) = q11EdgeS001G008082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G008082F03LogArgument_exact : q11EdgeS001G008082F03U ^ 2 + q11EdgeS001G008082Y ^ 2 = q11EdgeS001G008082F03LogArgument := by
  have hBridge1 : q11EdgeS001G008082F03U = N3.frac (7388799532570916040549) (1251731307114131005000) := rfl
  have hInt2 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7388799532570916040549 : Int) * (7388799532570916040549 : Int) * (1566831265209650953128772956302310025000000 : Int) = (54594358532520187370765433571492147412221401 : Int) * 1251731307114131005000 * 1251731307114131005000 := rfl
  have hBridge6 : (q11EdgeS001G008082F03U * q11EdgeS001G008082F03U) = N3.frac (54594358532520187370765433571492147412221401) (1566831265209650953128772956302310025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F03U ^ 2) = (q11EdgeS001G008082F03U * q11EdgeS001G008082F03U) := pow_two q11EdgeS001G008082F03U
  have hBridge8 : (q11EdgeS001G008082F03U ^ 2) = N3.frac (54594358532520187370765433571492147412221401) (1566831265209650953128772956302310025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((54594358532520187370765433571492147412221401 : Int) * 62673250608386038125150918252092401 + (453957381860720166025000000000000 : Int) * 1566831265209650953128772956302310025000000) * (1566831265209650953128772956302310025000000 : Int) = (54605707467066705374916058571492147412221401 : Int) * 1566831265209650953128772956302310025000000 * 62673250608386038125150918252092401 := rfl
  have hBridge21 : ((q11EdgeS001G008082F03U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = N3.frac (54605707467066705374916058571492147412221401) (1566831265209650953128772956302310025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G008082F03LogArgument = N3.frac (54605707467066705374916058571492147412221401) (1566831265209650953128772956302310025000000) := rfl
  have hInt23 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54605707467066705374916058571492147412221401 : Int) * 1566831265209650953128772956302310025000000 = (54605707467066705374916058571492147412221401 : Int) * 1566831265209650953128772956302310025000000 := rfl
  have hBridge26 : ((q11EdgeS001G008082F03U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = q11EdgeS001G008082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G008082F03AtanArgument_exact : q11EdgeS001G008082F03U / q11EdgeS001G008082Y = q11EdgeS001G008082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G008082F03U = N3.frac (7388799532570916040549) (1251731307114131005000) := rfl
  have hBridge2 : q11EdgeS001G008082Y = N3.frac (21306275645000000) (250346261422826201) := rfl
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21306275645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7388799532570916040549 : Int) * 250346261422826201 * (106531378225000000000 : Int) = (7388799532570916040549 : Int) * 1251731307114131005000 * (21306275645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G008082F03U / q11EdgeS001G008082Y) = N3.frac (7388799532570916040549) (106531378225000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G008082F03AtanArgument = N3.frac (7388799532570916040549) (106531378225000000000) := rfl
  have hInt10 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7388799532570916040549 : Int) * 106531378225000000000 = (7388799532570916040549 : Int) * 106531378225000000000 := rfl
  have hBridge13 : (q11EdgeS001G008082F03U / q11EdgeS001G008082Y) = q11EdgeS001G008082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G008082F03LogK : Int := 5
def q11EdgeS001G008082F03LogDown : Rat := ((598736399901 : Rat) / 549755813888)
def q11EdgeS001G008082F03LogUp : Rat := ((1197472799803 : Rat) / 1099511627776)
def q11EdgeS001G008082F03LogY : Rat := ((48980586013 : Rat) / 1148492213789)
theorem q11EdgeS001G008082F03LogK_exact : logRed q11EdgeS001G008082F03LogArgument = q11EdgeS001G008082F03LogK := by
  have hBridge1 : q11EdgeS001G008082F03LogArgument = N3.frac (54605707467066705374916058571492147412221401) (1566831265209650953128772956302310025000000) := rfl
  have hInt2 : (1566831265209650953128772956302310025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-442665412302439042223816596009269338261399 : Int) * 54605707467066705374916058571492147412221401 + (15427352355482323303641190998708484689623592 : Int) * 1566831265209650953128772956302310025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G008082F03LogArgument.num = (54605707467066705374916058571492147412221401 : Int) ∧ q11EdgeS001G008082F03LogArgument.den = (1566831265209650953128772956302310025000000 : Nat) := N3.canonical hInt2 (-442665412302439042223816596009269338261399) (15427352355482323303641190998708484689623592) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 54605707467066705374916058571492147412221401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (54605707467066705374916058571492147412221401 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 54605707467066705374916058571492147412221401 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1566831265209650953128772956302310025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1566831265209650953128772956302310025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1566831265209650953128772956302310025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50138600486708830500120734601673920800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54605707467066705374916058571492147412221401 : Int) * 1 * (50138600486708830500120734601673920800000000 : Int) = (54605707467066705374916058571492147412221401 : Int) * 1566831265209650953128772956302310025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G008082F03LogArgument / pow2z (5 : Int)) = N3.frac (54605707467066705374916058571492147412221401) (50138600486708830500120734601673920800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50138600486708830500120734601673920800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50138600486708830500120734601673920799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (54605707467066705374916058571492147412221401 : Int) * 3 ≤ (4 : Int) * 50138600486708830500120734601673920800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36737279545635205875734762692219240963335797 rfl
  have hBridge42 : (q11EdgeS001G008082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50138600486708830500120734601673920800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50138600486708830500120734601673920799999999 rfl
  have hInt45 : (2 : Int) * 50138600486708830500120734601673920800000000 ≤ (54605707467066705374916058571492147412221401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63539921427782455124506706511128600636664203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G008082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G008082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G008082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 54605707467066705374916058571492147412221401 : Int) - (Nat.log2 1566831265209650953128772956302310025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G008082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G008082F03LogDown_exact : rdn (q11EdgeS001G008082F03LogArgument / pow2z q11EdgeS001G008082F03LogK) = q11EdgeS001G008082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G008082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G008082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F03LogArgument = N3.frac (54605707467066705374916058571492147412221401) (1566831265209650953128772956302310025000000) := rfl
  have hInt10 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50138600486708830500120734601673920800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54605707467066705374916058571492147412221401 : Int) * 1 * (50138600486708830500120734601673920800000000 : Int) = (54605707467066705374916058571492147412221401 : Int) * 1566831265209650953128772956302310025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F03LogArgument / pow2z q11EdgeS001G008082F03LogK) = N3.frac (54605707467066705374916058571492147412221401) (50138600486708830500120734601673920800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50138600486708830500120734601673920800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1197472799802 : Int) * 50138600486708830500120734601673920800000000 ≤ (54605707467066705374916058571492147412221401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1447991410735956804039094190495008013234176 rfl
  have hInt18 : (54605707467066705374916058571492147412221401 : Int) * 1099511627776 < ((1197472799802 : Int)+1) * 50138600486708830500120734601673920800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48690609075972873696081640411178912786765823 rfl
  have hBridge19 : (rdn (q11EdgeS001G008082F03LogArgument / pow2z q11EdgeS001G008082F03LogK)) = N3.frac (1197472799802) 1099511627776 := root129_rdn_cert (1197472799802 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082F03LogDown = N3.frac (598736399901) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197472799802 : Int) * 549755813888 = (598736399901 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G008082F03LogArgument / pow2z q11EdgeS001G008082F03LogK)) = q11EdgeS001G008082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082F03LogUp_exact : rup (q11EdgeS001G008082F03LogArgument / pow2z q11EdgeS001G008082F03LogK) = q11EdgeS001G008082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G008082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G008082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F03LogArgument = N3.frac (54605707467066705374916058571492147412221401) (1566831265209650953128772956302310025000000) := rfl
  have hInt10 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50138600486708830500120734601673920800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54605707467066705374916058571492147412221401 : Int) * 1 * (50138600486708830500120734601673920800000000 : Int) = (54605707467066705374916058571492147412221401 : Int) * 1566831265209650953128772956302310025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F03LogArgument / pow2z q11EdgeS001G008082F03LogK) = N3.frac (54605707467066705374916058571492147412221401) (50138600486708830500120734601673920800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50138600486708830500120734601673920800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1197472799803 : Int)-1) * 50138600486708830500120734601673920800000000 < (54605707467066705374916058571492147412221401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1447991410735956804039094190495008013234175 rfl
  have hInt18 : (54605707467066705374916058571492147412221401 : Int) * 1099511627776 ≤ (1197472799803 : Int) * 50138600486708830500120734601673920800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48690609075972873696081640411178912786765824 rfl
  have hBridge19 : (rup (q11EdgeS001G008082F03LogArgument / pow2z q11EdgeS001G008082F03LogK)) = N3.frac (1197472799803) 1099511627776 := root129_rup_cert (1197472799803 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082F03LogUp = N3.frac (1197472799803) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197472799803 : Int) * 1099511627776 = (1197472799803 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G008082F03LogArgument / pow2z q11EdgeS001G008082F03LogK)) = q11EdgeS001G008082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082F03LogY_exact : logCoordinate q11EdgeS001G008082F03LogDown = q11EdgeS001G008082F03LogY := by
  have hBridge1 : q11EdgeS001G008082F03LogDown = N3.frac (598736399901) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((598736399901 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (48980586013 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G008082F03LogDown - (1 : Rat)) = N3.frac (48980586013) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((598736399901 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1148492213789 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G008082F03LogDown + (1 : Rat)) = N3.frac (1148492213789) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48980586013 : Int) * 549755813888 * (1148492213789 : Int) = (48980586013 : Int) * 549755813888 * (1148492213789 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G008082F03LogDown - (1 : Rat)) / (q11EdgeS001G008082F03LogDown + (1 : Rat))) = N3.frac (48980586013) (1148492213789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G008082F03LogDown = ((q11EdgeS001G008082F03LogDown - (1 : Rat)) / (q11EdgeS001G008082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G008082F03LogDown = N3.frac (48980586013) (1148492213789) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G008082F03LogY = N3.frac (48980586013) (1148492213789) := rfl
  have hInt23 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48980586013 : Int) * 1148492213789 = (48980586013 : Int) * 1148492213789 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G008082F03LogDown = q11EdgeS001G008082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G008082F03LogH0 : Rat := ((13843544514559243585286564225909747885112463121896805414638735099327587170284192260852242218405095482120776880077426910829388 : Rat) / 13835147427001609642550718311391318803541281892953734129658908782167738259395159937251824345351667004053271919985688257772465)
def q11EdgeS001G008082F03LogH1 : Rat := ((3500102220098818817149455198379167732986978871675822360547353241947001288118058825893501023902614467 : Rat) / 10488845319505033550751149158668744720588432285471928564610318031369398965415022680579835721780666665)
def q11EdgeS001G008082F03LogH2 : Rat := ((1592451512663593972621565444948002481583691566936567050686859270906751281248 : Rat) / 7951912093237851813363151616117758174216489756866309203393838358952225456865)
def q11EdgeS001G008082F03LogH3 : Rat := ((172489342510036098446770043083064873726320426303775 : Rat) / 1205717197888210289143446527308344899678741572124613)
def q11EdgeS001G008082F03LogH4 : Rat := ((14530969896729130920227252 : Rat) / 130584402148261850091915579)
def q11EdgeS001G008082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082F03LogP1 : Rat := ((2399097806176891236169 : Rat) / 1319034365133958081736521)
def q11EdgeS001G008082F03LogP2 : Rat := ((5755670283602772389218641999861396933796561 : Rat) / 1739851656404343851577844916750858441094865183441)
def q11EdgeS001G008082F03LogP3 : Rat := ((13808415950468936645939495295051356879341401575727625929651014809 : Rat) / 2294924125032569065905671462083047092125971069802686638786100536494148761)
def q11EdgeS001G008082F03LogP4 : Rat := ((33127740413548018345440629249640214943672557152020572924725964190284994894329335426721 : Rat) / 3027083786292938975685757332949132675494497052084250667997205781058989600408375953991294580600481)
def q11EdgeS001G008082F03LogP5 : Rat := ((79476689349740590441432611976436548933699321965703270309955285040921685356896650350954194545958922804271849 : Rat) / 3992827540260204803044940349607884214586228540534988204807765882299491561153004310895187401255892353262127538235407866601)
def q11EdgeS001G008082F03LogP6 : Rat := ((190672351061164947022880760712179208372872058232080654932309050806353781715556471499623652571862873027782351901806585403537306481 : Rat) / 5266676739656502695152341569370783021716673483799156800939862781804627930271644001268750524355784757165916725491314222754299544015854789997835121)
theorem q11EdgeS001G008082F03LogH6_exact : hsum (q11EdgeS001G008082F03LogY ^ 2) 6 0 = q11EdgeS001G008082F03LogH6 := by
  have hBridge1 : q11EdgeS001G008082F03LogY = N3.frac (48980586013) (1148492213789) := rfl
  have hInt2 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48980586013 : Int) * (48980586013 : Int) * (1319034365133958081736521 : Int) = (2399097806176891236169 : Int) * 1148492213789 * 1148492213789 := rfl
  have hBridge6 : (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogY) = N3.frac (2399097806176891236169) (1319034365133958081736521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F03LogY ^ 2) = (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogY) := pow_two q11EdgeS001G008082F03LogY
  have hBridge8 : (q11EdgeS001G008082F03LogY ^ 2) = N3.frac (2399097806176891236169) (1319034365133958081736521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G008082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G008082F03LogH5_exact : hsum (q11EdgeS001G008082F03LogY ^ 2) 5 1 = q11EdgeS001G008082F03LogH5 := by
  have hBridge1 : q11EdgeS001G008082F03LogY = N3.frac (48980586013) (1148492213789) := rfl
  have hInt2 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48980586013 : Int) * (48980586013 : Int) * (1319034365133958081736521 : Int) = (2399097806176891236169 : Int) * 1148492213789 * 1148492213789 := rfl
  have hBridge6 : (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogY) = N3.frac (2399097806176891236169) (1319034365133958081736521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F03LogY ^ 2) = (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogY) := pow_two q11EdgeS001G008082F03LogY
  have hBridge8 : (q11EdgeS001G008082F03LogY ^ 2) = N3.frac (2399097806176891236169) (1319034365133958081736521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2399097806176891236169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1319034365133958081736521 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G008082F03LogY ^ 2) * q11EdgeS001G008082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082F03LogY ^ 2) * q11EdgeS001G008082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082F03LogY ^ 2) * q11EdgeS001G008082F03LogH6)) = q11EdgeS001G008082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F03LogY ^ 2) 5 0 q11EdgeS001G008082F03LogH6 q11EdgeS001G008082F03LogH5 q11EdgeS001G008082F03LogH6_exact hBridge32
theorem q11EdgeS001G008082F03LogH4_exact : hsum (q11EdgeS001G008082F03LogY ^ 2) 4 2 = q11EdgeS001G008082F03LogH4 := by
  have hBridge1 : q11EdgeS001G008082F03LogY = N3.frac (48980586013) (1148492213789) := rfl
  have hInt2 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48980586013 : Int) * (48980586013 : Int) * (1319034365133958081736521 : Int) = (2399097806176891236169 : Int) * 1148492213789 * 1148492213789 := rfl
  have hBridge6 : (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogY) = N3.frac (2399097806176891236169) (1319034365133958081736521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F03LogY ^ 2) = (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogY) := pow_two q11EdgeS001G008082F03LogY
  have hBridge8 : (q11EdgeS001G008082F03LogY ^ 2) = N3.frac (2399097806176891236169) (1319034365133958081736521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F03LogH4 = N3.frac (14530969896729130920227252) (130584402148261850091915579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14509378016473538899101731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2399097806176891236169 : Int) * (1 : Int) * (14509378016473538899101731 : Int) = (2399097806176891236169 : Int) * 1319034365133958081736521 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G008082F03LogY ^ 2) * q11EdgeS001G008082F03LogH5) = N3.frac (2399097806176891236169) (14509378016473538899101731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14509378016473538899101731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130584402148261850091915579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14509378016473538899101731 + (2399097806176891236169 : Int) * 9) * (130584402148261850091915579 : Int) = (14530969896729130920227252 : Int) * 9 * 14509378016473538899101731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082F03LogY ^ 2) * q11EdgeS001G008082F03LogH5)) = N3.frac (14530969896729130920227252) (130584402148261850091915579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130584402148261850091915579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130584402148261850091915579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14530969896729130920227252 : Int) * 130584402148261850091915579 = (14530969896729130920227252 : Int) * 130584402148261850091915579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082F03LogY ^ 2) * q11EdgeS001G008082F03LogH5)) = q11EdgeS001G008082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F03LogY ^ 2) 4 1 q11EdgeS001G008082F03LogH5 q11EdgeS001G008082F03LogH4 q11EdgeS001G008082F03LogH5_exact hBridge32
theorem q11EdgeS001G008082F03LogH3_exact : hsum (q11EdgeS001G008082F03LogY ^ 2) 3 3 = q11EdgeS001G008082F03LogH3 := by
  have hBridge1 : q11EdgeS001G008082F03LogY = N3.frac (48980586013) (1148492213789) := rfl
  have hInt2 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48980586013 : Int) * (48980586013 : Int) * (1319034365133958081736521 : Int) = (2399097806176891236169 : Int) * 1148492213789 * 1148492213789 := rfl
  have hBridge6 : (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogY) = N3.frac (2399097806176891236169) (1319034365133958081736521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F03LogY ^ 2) = (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogY) := pow_two q11EdgeS001G008082F03LogY
  have hBridge8 : (q11EdgeS001G008082F03LogY ^ 2) = N3.frac (2399097806176891236169) (1319034365133958081736521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F03LogH3 = N3.frac (172489342510036098446770043083064873726320426303775) (1205717197888210289143446527308344899678741572124613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F03LogH4 = N3.frac (14530969896729130920227252) (130584402148261850091915579) := rfl
  have hInt19 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130584402148261850091915579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (172245313984030041306206646758334985668391653160659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2399097806176891236169 : Int) * (14530969896729130920227252 : Int) * (172245313984030041306206646758334985668391653160659 : Int) = (34861218000865305794770903532841151132681877588 : Int) * 1319034365133958081736521 * 130584402148261850091915579 := rfl
  have hBridge23 : ((q11EdgeS001G008082F03LogY ^ 2) * q11EdgeS001G008082F03LogH4) = N3.frac (34861218000865305794770903532841151132681877588) (172245313984030041306206646758334985668391653160659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (172245313984030041306206646758334985668391653160659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1205717197888210289143446527308344899678741572124613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 172245313984030041306206646758334985668391653160659 + (34861218000865305794770903532841151132681877588 : Int) * 7) * (1205717197888210289143446527308344899678741572124613 : Int) = (172489342510036098446770043083064873726320426303775 : Int) * 7 * 172245313984030041306206646758334985668391653160659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082F03LogY ^ 2) * q11EdgeS001G008082F03LogH4)) = N3.frac (172489342510036098446770043083064873726320426303775) (1205717197888210289143446527308344899678741572124613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1205717197888210289143446527308344899678741572124613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1205717197888210289143446527308344899678741572124613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (172489342510036098446770043083064873726320426303775 : Int) * 1205717197888210289143446527308344899678741572124613 = (172489342510036098446770043083064873726320426303775 : Int) * 1205717197888210289143446527308344899678741572124613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082F03LogY ^ 2) * q11EdgeS001G008082F03LogH4)) = q11EdgeS001G008082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F03LogY ^ 2) 3 2 q11EdgeS001G008082F03LogH4 q11EdgeS001G008082F03LogH3 q11EdgeS001G008082F03LogH4_exact hBridge32
theorem q11EdgeS001G008082F03LogH2_exact : hsum (q11EdgeS001G008082F03LogY ^ 2) 2 4 = q11EdgeS001G008082F03LogH2 := by
  have hBridge1 : q11EdgeS001G008082F03LogY = N3.frac (48980586013) (1148492213789) := rfl
  have hInt2 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48980586013 : Int) * (48980586013 : Int) * (1319034365133958081736521 : Int) = (2399097806176891236169 : Int) * 1148492213789 * 1148492213789 := rfl
  have hBridge6 : (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogY) = N3.frac (2399097806176891236169) (1319034365133958081736521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F03LogY ^ 2) = (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogY) := pow_two q11EdgeS001G008082F03LogY
  have hBridge8 : (q11EdgeS001G008082F03LogY ^ 2) = N3.frac (2399097806176891236169) (1319034365133958081736521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F03LogH2 = N3.frac (1592451512663593972621565444948002481583691566936567050686859270906751281248) (7951912093237851813363151616117758174216489756866309203393838358952225456865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F03LogH3 = N3.frac (172489342510036098446770043083064873726320426303775) (1205717197888210289143446527308344899678741572124613) := rfl
  have hInt19 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1205717197888210289143446527308344899678741572124613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1590382418647570362672630323223551634843297951373261840678767671790445091373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2399097806176891236169 : Int) * (172489342510036098446770043083064873726320426303775 : Int) * (1590382418647570362672630323223551634843297951373261840678767671790445091373 : Int) = (413818803204721989787024344890169348078723112661042001618319823261237975 : Int) * 1319034365133958081736521 * 1205717197888210289143446527308344899678741572124613 := rfl
  have hBridge23 : ((q11EdgeS001G008082F03LogY ^ 2) * q11EdgeS001G008082F03LogH3) = N3.frac (413818803204721989787024344890169348078723112661042001618319823261237975) (1590382418647570362672630323223551634843297951373261840678767671790445091373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1590382418647570362672630323223551634843297951373261840678767671790445091373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7951912093237851813363151616117758174216489756866309203393838358952225456865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1590382418647570362672630323223551634843297951373261840678767671790445091373 + (413818803204721989787024344890169348078723112661042001618319823261237975 : Int) * 5) * (7951912093237851813363151616117758174216489756866309203393838358952225456865 : Int) = (1592451512663593972621565444948002481583691566936567050686859270906751281248 : Int) * 5 * 1590382418647570362672630323223551634843297951373261840678767671790445091373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082F03LogY ^ 2) * q11EdgeS001G008082F03LogH3)) = N3.frac (1592451512663593972621565444948002481583691566936567050686859270906751281248) (7951912093237851813363151616117758174216489756866309203393838358952225456865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7951912093237851813363151616117758174216489756866309203393838358952225456865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7951912093237851813363151616117758174216489756866309203393838358952225456865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1592451512663593972621565444948002481583691566936567050686859270906751281248 : Int) * 7951912093237851813363151616117758174216489756866309203393838358952225456865 = (1592451512663593972621565444948002481583691566936567050686859270906751281248 : Int) * 7951912093237851813363151616117758174216489756866309203393838358952225456865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082F03LogY ^ 2) * q11EdgeS001G008082F03LogH3)) = q11EdgeS001G008082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F03LogY ^ 2) 2 3 q11EdgeS001G008082F03LogH3 q11EdgeS001G008082F03LogH2 q11EdgeS001G008082F03LogH3_exact hBridge32
theorem q11EdgeS001G008082F03LogH1_exact : hsum (q11EdgeS001G008082F03LogY ^ 2) 1 5 = q11EdgeS001G008082F03LogH1 := by
  have hBridge1 : q11EdgeS001G008082F03LogY = N3.frac (48980586013) (1148492213789) := rfl
  have hInt2 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48980586013 : Int) * (48980586013 : Int) * (1319034365133958081736521 : Int) = (2399097806176891236169 : Int) * 1148492213789 * 1148492213789 := rfl
  have hBridge6 : (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogY) = N3.frac (2399097806176891236169) (1319034365133958081736521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F03LogY ^ 2) = (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogY) := pow_two q11EdgeS001G008082F03LogY
  have hBridge8 : (q11EdgeS001G008082F03LogY ^ 2) = N3.frac (2399097806176891236169) (1319034365133958081736521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F03LogH1 = N3.frac (3500102220098818817149455198379167732986978871675822360547353241947001288118058825893501023902614467) (10488845319505033550751149158668744720588432285471928564610318031369398965415022680579835721780666665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F03LogH2 = N3.frac (1592451512663593972621565444948002481583691566936567050686859270906751281248) (7951912093237851813363151616117758174216489756866309203393838358952225456865) := rfl
  have hInt19 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7951912093237851813363151616117758174216489756866309203393838358952225456865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10488845319505033550751149158668744720588432285471928564610318031369398965415022680579835721780666665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2399097806176891236169 : Int) * (1592451512663593972621565444948002481583691566936567050686859270906751281248 : Int) * (10488845319505033550751149158668744720588432285471928564610318031369398965415022680579835721780666665 : Int) = (3820446930474300232405478822919492790834776518512839010580564823868299646384599033555783309058912 : Int) * 1319034365133958081736521 * 7951912093237851813363151616117758174216489756866309203393838358952225456865 := rfl
  have hBridge23 : ((q11EdgeS001G008082F03LogY ^ 2) * q11EdgeS001G008082F03LogH2) = N3.frac (3820446930474300232405478822919492790834776518512839010580564823868299646384599033555783309058912) (10488845319505033550751149158668744720588432285471928564610318031369398965415022680579835721780666665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10488845319505033550751149158668744720588432285471928564610318031369398965415022680579835721780666665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10488845319505033550751149158668744720588432285471928564610318031369398965415022680579835721780666665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10488845319505033550751149158668744720588432285471928564610318031369398965415022680579835721780666665 + (3820446930474300232405478822919492790834776518512839010580564823868299646384599033555783309058912 : Int) * 3) * (10488845319505033550751149158668744720588432285471928564610318031369398965415022680579835721780666665 : Int) = (3500102220098818817149455198379167732986978871675822360547353241947001288118058825893501023902614467 : Int) * 3 * 10488845319505033550751149158668744720588432285471928564610318031369398965415022680579835721780666665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082F03LogY ^ 2) * q11EdgeS001G008082F03LogH2)) = N3.frac (3500102220098818817149455198379167732986978871675822360547353241947001288118058825893501023902614467) (10488845319505033550751149158668744720588432285471928564610318031369398965415022680579835721780666665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10488845319505033550751149158668744720588432285471928564610318031369398965415022680579835721780666665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10488845319505033550751149158668744720588432285471928564610318031369398965415022680579835721780666665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3500102220098818817149455198379167732986978871675822360547353241947001288118058825893501023902614467 : Int) * 10488845319505033550751149158668744720588432285471928564610318031369398965415022680579835721780666665 = (3500102220098818817149455198379167732986978871675822360547353241947001288118058825893501023902614467 : Int) * 10488845319505033550751149158668744720588432285471928564610318031369398965415022680579835721780666665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082F03LogY ^ 2) * q11EdgeS001G008082F03LogH2)) = q11EdgeS001G008082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F03LogY ^ 2) 1 4 q11EdgeS001G008082F03LogH2 q11EdgeS001G008082F03LogH1 q11EdgeS001G008082F03LogH2_exact hBridge32
theorem q11EdgeS001G008082F03LogH0_exact : hsum (q11EdgeS001G008082F03LogY ^ 2) 0 6 = q11EdgeS001G008082F03LogH0 := by
  have hBridge1 : q11EdgeS001G008082F03LogY = N3.frac (48980586013) (1148492213789) := rfl
  have hInt2 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48980586013 : Int) * (48980586013 : Int) * (1319034365133958081736521 : Int) = (2399097806176891236169 : Int) * 1148492213789 * 1148492213789 := rfl
  have hBridge6 : (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogY) = N3.frac (2399097806176891236169) (1319034365133958081736521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F03LogY ^ 2) = (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogY) := pow_two q11EdgeS001G008082F03LogY
  have hBridge8 : (q11EdgeS001G008082F03LogY ^ 2) = N3.frac (2399097806176891236169) (1319034365133958081736521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F03LogH0 = N3.frac (13843544514559243585286564225909747885112463121896805414638735099327587170284192260852242218405095482120776880077426910829388) (13835147427001609642550718311391318803541281892953734129658908782167738259395159937251824345351667004053271919985688257772465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F03LogH1 = N3.frac (3500102220098818817149455198379167732986978871675822360547353241947001288118058825893501023902614467) (10488845319505033550751149158668744720588432285471928564610318031369398965415022680579835721780666665) := rfl
  have hInt19 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10488845319505033550751149158668744720588432285471928564610318031369398965415022680579835721780666665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13835147427001609642550718311391318803541281892953734129658908782167738259395159937251824345351667004053271919985688257772465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2399097806176891236169 : Int) * (3500102220098818817149455198379167732986978871675822360547353241947001288118058825893501023902614467 : Int) * (13835147427001609642550718311391318803541281892953734129658908782167738259395159937251824345351667004053271919985688257772465 : Int) = (8397087557633942735845914518429081571181228943071284979826317159848910889032323600417873053428478067504960091738653056923 : Int) * 1319034365133958081736521 * 10488845319505033550751149158668744720588432285471928564610318031369398965415022680579835721780666665 := rfl
  have hBridge23 : ((q11EdgeS001G008082F03LogY ^ 2) * q11EdgeS001G008082F03LogH1) = N3.frac (8397087557633942735845914518429081571181228943071284979826317159848910889032323600417873053428478067504960091738653056923) (13835147427001609642550718311391318803541281892953734129658908782167738259395159937251824345351667004053271919985688257772465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13835147427001609642550718311391318803541281892953734129658908782167738259395159937251824345351667004053271919985688257772465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13835147427001609642550718311391318803541281892953734129658908782167738259395159937251824345351667004053271919985688257772465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13835147427001609642550718311391318803541281892953734129658908782167738259395159937251824345351667004053271919985688257772465 + (8397087557633942735845914518429081571181228943071284979826317159848910889032323600417873053428478067504960091738653056923 : Int) * 1) * (13835147427001609642550718311391318803541281892953734129658908782167738259395159937251824345351667004053271919985688257772465 : Int) = (13843544514559243585286564225909747885112463121896805414638735099327587170284192260852242218405095482120776880077426910829388 : Int) * 1 * 13835147427001609642550718311391318803541281892953734129658908782167738259395159937251824345351667004053271919985688257772465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082F03LogY ^ 2) * q11EdgeS001G008082F03LogH1)) = N3.frac (13843544514559243585286564225909747885112463121896805414638735099327587170284192260852242218405095482120776880077426910829388) (13835147427001609642550718311391318803541281892953734129658908782167738259395159937251824345351667004053271919985688257772465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13835147427001609642550718311391318803541281892953734129658908782167738259395159937251824345351667004053271919985688257772465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13835147427001609642550718311391318803541281892953734129658908782167738259395159937251824345351667004053271919985688257772465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13843544514559243585286564225909747885112463121896805414638735099327587170284192260852242218405095482120776880077426910829388 : Int) * 13835147427001609642550718311391318803541281892953734129658908782167738259395159937251824345351667004053271919985688257772465 = (13843544514559243585286564225909747885112463121896805414638735099327587170284192260852242218405095482120776880077426910829388 : Int) * 13835147427001609642550718311391318803541281892953734129658908782167738259395159937251824345351667004053271919985688257772465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082F03LogY ^ 2) * q11EdgeS001G008082F03LogH1)) = q11EdgeS001G008082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F03LogY ^ 2) 0 5 q11EdgeS001G008082F03LogH1 q11EdgeS001G008082F03LogH0 q11EdgeS001G008082F03LogH1_exact hBridge32
theorem q11EdgeS001G008082F03LogP0_exact : (q11EdgeS001G008082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G008082F03LogP0 := by
  have hBridge1 : q11EdgeS001G008082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G008082F03LogP1_exact : (q11EdgeS001G008082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G008082F03LogP1 := by
  have hBridge1 : q11EdgeS001G008082F03LogP1 = N3.frac (2399097806176891236169) (1319034365133958081736521) := rfl
  have hBridge2 : q11EdgeS001G008082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082F03LogY = N3.frac (48980586013) (1148492213789) := rfl
  have hInt4 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48980586013 : Int) * (48980586013 : Int) * (1319034365133958081736521 : Int) = (2399097806176891236169 : Int) * 1148492213789 * 1148492213789 := rfl
  have hBridge8 : (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogY) = N3.frac (2399097806176891236169) (1319034365133958081736521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F03LogY ^ 2) = (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogY) := pow_two q11EdgeS001G008082F03LogY
  have hBridge10 : (q11EdgeS001G008082F03LogY ^ 2) = N3.frac (2399097806176891236169) (1319034365133958081736521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2399097806176891236169 : Int) * (1319034365133958081736521 : Int) = (2399097806176891236169 : Int) * 1 * 1319034365133958081736521 := rfl
  have hBridge15 : (q11EdgeS001G008082F03LogP0 * (q11EdgeS001G008082F03LogY ^ 2)) = N3.frac (2399097806176891236169) (1319034365133958081736521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2399097806176891236169 : Int) * 1319034365133958081736521 = (2399097806176891236169 : Int) * 1319034365133958081736521 := rfl
  have hBridge19 : (q11EdgeS001G008082F03LogP0 * (q11EdgeS001G008082F03LogY ^ 2)) = q11EdgeS001G008082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F03LogY ^ 2) 0 q11EdgeS001G008082F03LogP0 q11EdgeS001G008082F03LogP1 q11EdgeS001G008082F03LogP0_exact hBridge19
theorem q11EdgeS001G008082F03LogP2_exact : (q11EdgeS001G008082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G008082F03LogP2 := by
  have hBridge1 : q11EdgeS001G008082F03LogP2 = N3.frac (5755670283602772389218641999861396933796561) (1739851656404343851577844916750858441094865183441) := rfl
  have hBridge2 : q11EdgeS001G008082F03LogP1 = N3.frac (2399097806176891236169) (1319034365133958081736521) := rfl
  have hBridge3 : q11EdgeS001G008082F03LogY = N3.frac (48980586013) (1148492213789) := rfl
  have hInt4 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48980586013 : Int) * (48980586013 : Int) * (1319034365133958081736521 : Int) = (2399097806176891236169 : Int) * 1148492213789 * 1148492213789 := rfl
  have hBridge8 : (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogY) = N3.frac (2399097806176891236169) (1319034365133958081736521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F03LogY ^ 2) = (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogY) := pow_two q11EdgeS001G008082F03LogY
  have hBridge10 : (q11EdgeS001G008082F03LogY ^ 2) = N3.frac (2399097806176891236169) (1319034365133958081736521) := hBridge9.trans hBridge8
  have hInt11 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1739851656404343851577844916750858441094865183441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2399097806176891236169 : Int) * (2399097806176891236169 : Int) * (1739851656404343851577844916750858441094865183441 : Int) = (5755670283602772389218641999861396933796561 : Int) * 1319034365133958081736521 * 1319034365133958081736521 := rfl
  have hBridge15 : (q11EdgeS001G008082F03LogP1 * (q11EdgeS001G008082F03LogY ^ 2)) = N3.frac (5755670283602772389218641999861396933796561) (1739851656404343851577844916750858441094865183441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1739851656404343851577844916750858441094865183441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1739851656404343851577844916750858441094865183441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5755670283602772389218641999861396933796561 : Int) * 1739851656404343851577844916750858441094865183441 = (5755670283602772389218641999861396933796561 : Int) * 1739851656404343851577844916750858441094865183441 := rfl
  have hBridge19 : (q11EdgeS001G008082F03LogP1 * (q11EdgeS001G008082F03LogY ^ 2)) = q11EdgeS001G008082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F03LogY ^ 2) 1 q11EdgeS001G008082F03LogP1 q11EdgeS001G008082F03LogP2 q11EdgeS001G008082F03LogP1_exact hBridge19
theorem q11EdgeS001G008082F03LogP3_exact : (q11EdgeS001G008082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G008082F03LogP3 := by
  have hBridge1 : q11EdgeS001G008082F03LogP3 = N3.frac (13808415950468936645939495295051356879341401575727625929651014809) (2294924125032569065905671462083047092125971069802686638786100536494148761) := rfl
  have hBridge2 : q11EdgeS001G008082F03LogP2 = N3.frac (5755670283602772389218641999861396933796561) (1739851656404343851577844916750858441094865183441) := rfl
  have hBridge3 : q11EdgeS001G008082F03LogY = N3.frac (48980586013) (1148492213789) := rfl
  have hInt4 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48980586013 : Int) * (48980586013 : Int) * (1319034365133958081736521 : Int) = (2399097806176891236169 : Int) * 1148492213789 * 1148492213789 := rfl
  have hBridge8 : (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogY) = N3.frac (2399097806176891236169) (1319034365133958081736521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F03LogY ^ 2) = (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogY) := pow_two q11EdgeS001G008082F03LogY
  have hBridge10 : (q11EdgeS001G008082F03LogY ^ 2) = N3.frac (2399097806176891236169) (1319034365133958081736521) := hBridge9.trans hBridge8
  have hInt11 : (1739851656404343851577844916750858441094865183441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2294924125032569065905671462083047092125971069802686638786100536494148761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5755670283602772389218641999861396933796561 : Int) * (2399097806176891236169 : Int) * (2294924125032569065905671462083047092125971069802686638786100536494148761 : Int) = (13808415950468936645939495295051356879341401575727625929651014809 : Int) * 1739851656404343851577844916750858441094865183441 * 1319034365133958081736521 := rfl
  have hBridge15 : (q11EdgeS001G008082F03LogP2 * (q11EdgeS001G008082F03LogY ^ 2)) = N3.frac (13808415950468936645939495295051356879341401575727625929651014809) (2294924125032569065905671462083047092125971069802686638786100536494148761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2294924125032569065905671462083047092125971069802686638786100536494148761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2294924125032569065905671462083047092125971069802686638786100536494148761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13808415950468936645939495295051356879341401575727625929651014809 : Int) * 2294924125032569065905671462083047092125971069802686638786100536494148761 = (13808415950468936645939495295051356879341401575727625929651014809 : Int) * 2294924125032569065905671462083047092125971069802686638786100536494148761 := rfl
  have hBridge19 : (q11EdgeS001G008082F03LogP2 * (q11EdgeS001G008082F03LogY ^ 2)) = q11EdgeS001G008082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F03LogY ^ 2) 2 q11EdgeS001G008082F03LogP2 q11EdgeS001G008082F03LogP3 q11EdgeS001G008082F03LogP2_exact hBridge19
theorem q11EdgeS001G008082F03LogP4_exact : (q11EdgeS001G008082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G008082F03LogP4 := by
  have hBridge1 : q11EdgeS001G008082F03LogP4 = N3.frac (33127740413548018345440629249640214943672557152020572924725964190284994894329335426721) (3027083786292938975685757332949132675494497052084250667997205781058989600408375953991294580600481) := rfl
  have hBridge2 : q11EdgeS001G008082F03LogP3 = N3.frac (13808415950468936645939495295051356879341401575727625929651014809) (2294924125032569065905671462083047092125971069802686638786100536494148761) := rfl
  have hBridge3 : q11EdgeS001G008082F03LogY = N3.frac (48980586013) (1148492213789) := rfl
  have hInt4 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48980586013 : Int) * (48980586013 : Int) * (1319034365133958081736521 : Int) = (2399097806176891236169 : Int) * 1148492213789 * 1148492213789 := rfl
  have hBridge8 : (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogY) = N3.frac (2399097806176891236169) (1319034365133958081736521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F03LogY ^ 2) = (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogY) := pow_two q11EdgeS001G008082F03LogY
  have hBridge10 : (q11EdgeS001G008082F03LogY ^ 2) = N3.frac (2399097806176891236169) (1319034365133958081736521) := hBridge9.trans hBridge8
  have hInt11 : (2294924125032569065905671462083047092125971069802686638786100536494148761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3027083786292938975685757332949132675494497052084250667997205781058989600408375953991294580600481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13808415950468936645939495295051356879341401575727625929651014809 : Int) * (2399097806176891236169 : Int) * (3027083786292938975685757332949132675494497052084250667997205781058989600408375953991294580600481 : Int) = (33127740413548018345440629249640214943672557152020572924725964190284994894329335426721 : Int) * 2294924125032569065905671462083047092125971069802686638786100536494148761 * 1319034365133958081736521 := rfl
  have hBridge15 : (q11EdgeS001G008082F03LogP3 * (q11EdgeS001G008082F03LogY ^ 2)) = N3.frac (33127740413548018345440629249640214943672557152020572924725964190284994894329335426721) (3027083786292938975685757332949132675494497052084250667997205781058989600408375953991294580600481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3027083786292938975685757332949132675494497052084250667997205781058989600408375953991294580600481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3027083786292938975685757332949132675494497052084250667997205781058989600408375953991294580600481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33127740413548018345440629249640214943672557152020572924725964190284994894329335426721 : Int) * 3027083786292938975685757332949132675494497052084250667997205781058989600408375953991294580600481 = (33127740413548018345440629249640214943672557152020572924725964190284994894329335426721 : Int) * 3027083786292938975685757332949132675494497052084250667997205781058989600408375953991294580600481 := rfl
  have hBridge19 : (q11EdgeS001G008082F03LogP3 * (q11EdgeS001G008082F03LogY ^ 2)) = q11EdgeS001G008082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F03LogY ^ 2) 3 q11EdgeS001G008082F03LogP3 q11EdgeS001G008082F03LogP4 q11EdgeS001G008082F03LogP3_exact hBridge19
theorem q11EdgeS001G008082F03LogP5_exact : (q11EdgeS001G008082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G008082F03LogP5 := by
  have hBridge1 : q11EdgeS001G008082F03LogP5 = N3.frac (79476689349740590441432611976436548933699321965703270309955285040921685356896650350954194545958922804271849) (3992827540260204803044940349607884214586228540534988204807765882299491561153004310895187401255892353262127538235407866601) := rfl
  have hBridge2 : q11EdgeS001G008082F03LogP4 = N3.frac (33127740413548018345440629249640214943672557152020572924725964190284994894329335426721) (3027083786292938975685757332949132675494497052084250667997205781058989600408375953991294580600481) := rfl
  have hBridge3 : q11EdgeS001G008082F03LogY = N3.frac (48980586013) (1148492213789) := rfl
  have hInt4 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48980586013 : Int) * (48980586013 : Int) * (1319034365133958081736521 : Int) = (2399097806176891236169 : Int) * 1148492213789 * 1148492213789 := rfl
  have hBridge8 : (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogY) = N3.frac (2399097806176891236169) (1319034365133958081736521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F03LogY ^ 2) = (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogY) := pow_two q11EdgeS001G008082F03LogY
  have hBridge10 : (q11EdgeS001G008082F03LogY ^ 2) = N3.frac (2399097806176891236169) (1319034365133958081736521) := hBridge9.trans hBridge8
  have hInt11 : (3027083786292938975685757332949132675494497052084250667997205781058989600408375953991294580600481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3992827540260204803044940349607884214586228540534988204807765882299491561153004310895187401255892353262127538235407866601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33127740413548018345440629249640214943672557152020572924725964190284994894329335426721 : Int) * (2399097806176891236169 : Int) * (3992827540260204803044940349607884214586228540534988204807765882299491561153004310895187401255892353262127538235407866601 : Int) = (79476689349740590441432611976436548933699321965703270309955285040921685356896650350954194545958922804271849 : Int) * 3027083786292938975685757332949132675494497052084250667997205781058989600408375953991294580600481 * 1319034365133958081736521 := rfl
  have hBridge15 : (q11EdgeS001G008082F03LogP4 * (q11EdgeS001G008082F03LogY ^ 2)) = N3.frac (79476689349740590441432611976436548933699321965703270309955285040921685356896650350954194545958922804271849) (3992827540260204803044940349607884214586228540534988204807765882299491561153004310895187401255892353262127538235407866601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3992827540260204803044940349607884214586228540534988204807765882299491561153004310895187401255892353262127538235407866601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3992827540260204803044940349607884214586228540534988204807765882299491561153004310895187401255892353262127538235407866601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79476689349740590441432611976436548933699321965703270309955285040921685356896650350954194545958922804271849 : Int) * 3992827540260204803044940349607884214586228540534988204807765882299491561153004310895187401255892353262127538235407866601 = (79476689349740590441432611976436548933699321965703270309955285040921685356896650350954194545958922804271849 : Int) * 3992827540260204803044940349607884214586228540534988204807765882299491561153004310895187401255892353262127538235407866601 := rfl
  have hBridge19 : (q11EdgeS001G008082F03LogP4 * (q11EdgeS001G008082F03LogY ^ 2)) = q11EdgeS001G008082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F03LogY ^ 2) 4 q11EdgeS001G008082F03LogP4 q11EdgeS001G008082F03LogP5 q11EdgeS001G008082F03LogP4_exact hBridge19
theorem q11EdgeS001G008082F03LogP6_exact : (q11EdgeS001G008082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G008082F03LogP6 := by
  have hBridge1 : q11EdgeS001G008082F03LogP6 = N3.frac (190672351061164947022880760712179208372872058232080654932309050806353781715556471499623652571862873027782351901806585403537306481) (5266676739656502695152341569370783021716673483799156800939862781804627930271644001268750524355784757165916725491314222754299544015854789997835121) := rfl
  have hBridge2 : q11EdgeS001G008082F03LogP5 = N3.frac (79476689349740590441432611976436548933699321965703270309955285040921685356896650350954194545958922804271849) (3992827540260204803044940349607884214586228540534988204807765882299491561153004310895187401255892353262127538235407866601) := rfl
  have hBridge3 : q11EdgeS001G008082F03LogY = N3.frac (48980586013) (1148492213789) := rfl
  have hInt4 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48980586013 : Int) * (48980586013 : Int) * (1319034365133958081736521 : Int) = (2399097806176891236169 : Int) * 1148492213789 * 1148492213789 := rfl
  have hBridge8 : (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogY) = N3.frac (2399097806176891236169) (1319034365133958081736521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F03LogY ^ 2) = (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogY) := pow_two q11EdgeS001G008082F03LogY
  have hBridge10 : (q11EdgeS001G008082F03LogY ^ 2) = N3.frac (2399097806176891236169) (1319034365133958081736521) := hBridge9.trans hBridge8
  have hInt11 : (3992827540260204803044940349607884214586228540534988204807765882299491561153004310895187401255892353262127538235407866601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5266676739656502695152341569370783021716673483799156800939862781804627930271644001268750524355784757165916725491314222754299544015854789997835121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79476689349740590441432611976436548933699321965703270309955285040921685356896650350954194545958922804271849 : Int) * (2399097806176891236169 : Int) * (5266676739656502695152341569370783021716673483799156800939862781804627930271644001268750524355784757165916725491314222754299544015854789997835121 : Int) = (190672351061164947022880760712179208372872058232080654932309050806353781715556471499623652571862873027782351901806585403537306481 : Int) * 3992827540260204803044940349607884214586228540534988204807765882299491561153004310895187401255892353262127538235407866601 * 1319034365133958081736521 := rfl
  have hBridge15 : (q11EdgeS001G008082F03LogP5 * (q11EdgeS001G008082F03LogY ^ 2)) = N3.frac (190672351061164947022880760712179208372872058232080654932309050806353781715556471499623652571862873027782351901806585403537306481) (5266676739656502695152341569370783021716673483799156800939862781804627930271644001268750524355784757165916725491314222754299544015854789997835121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5266676739656502695152341569370783021716673483799156800939862781804627930271644001268750524355784757165916725491314222754299544015854789997835121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5266676739656502695152341569370783021716673483799156800939862781804627930271644001268750524355784757165916725491314222754299544015854789997835121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (190672351061164947022880760712179208372872058232080654932309050806353781715556471499623652571862873027782351901806585403537306481 : Int) * 5266676739656502695152341569370783021716673483799156800939862781804627930271644001268750524355784757165916725491314222754299544015854789997835121 = (190672351061164947022880760712179208372872058232080654932309050806353781715556471499623652571862873027782351901806585403537306481 : Int) * 5266676739656502695152341569370783021716673483799156800939862781804627930271644001268750524355784757165916725491314222754299544015854789997835121 := rfl
  have hBridge19 : (q11EdgeS001G008082F03LogP5 * (q11EdgeS001G008082F03LogY ^ 2)) = q11EdgeS001G008082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F03LogY ^ 2) 5 q11EdgeS001G008082F03LogP5 q11EdgeS001G008082F03LogP6 q11EdgeS001G008082F03LogP5_exact hBridge19
def q11EdgeS001G008082F03LogPositive : QI := ⟨((3904457195077 : Rat) / 1099511627776), ((3904457195079 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G008082F03LogPositive_exact : logPos q11EdgeS001G008082F03LogArgument q11EdgeS001G008082F03LogK = q11EdgeS001G008082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G008082F03LogArgument q11EdgeS001G008082F03LogK q11EdgeS001G008082F03LogDown q11EdgeS001G008082F03LogUp q11EdgeS001G008082F03LogY q11EdgeS001G008082F03LogH0 q11EdgeS001G008082F03LogP6 q11EdgeS001G008082F03LogPositive
    q11EdgeS001G008082F03LogDown_exact q11EdgeS001G008082F03LogUp_exact q11EdgeS001G008082F03LogY_exact q11EdgeS001G008082F03LogH0_exact q11EdgeS001G008082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F03LogDown = N3.frac (598736399901) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G008082F03LogUp = N3.frac (1197472799803) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G008082F03LogY = N3.frac (48980586013) (1148492213789) := rfl
  have hBridge7 : q11EdgeS001G008082F03LogH0 = N3.frac (13843544514559243585286564225909747885112463121896805414638735099327587170284192260852242218405095482120776880077426910829388) (13835147427001609642550718311391318803541281892953734129658908782167738259395159937251824345351667004053271919985688257772465) := rfl
  have hBridge8 : q11EdgeS001G008082F03LogP6 = N3.frac (190672351061164947022880760712179208372872058232080654932309050806353781715556471499623652571862873027782351901806585403537306481) (5266676739656502695152341569370783021716673483799156800939862781804627930271644001268750524355784757165916725491314222754299544015854789997835121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (598736399901 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 598736399900 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G008082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1148492213789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1148492213788 rfl
  have hInt15 : (0 : Int) * 1148492213789 ≤ (48980586013 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48980586013 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G008082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13835147427001609642550718311391318803541281892953734129658908782167738259395159937251824345351667004053271919985688257772465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (15889559096534265932839483446161955589355389614089334630726085310697839679867860764486070071171901709206687503473153580365920813697519885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48980586013 : Int) * (13843544514559243585286564225909747885112463121896805414638735099327587170284192260852242218405095482120776880077426910829388 : Int) * (15889559096534265932839483446161955589355389614089334630726085310697839679867860764486070071171901709206687503473153580365920813697519885 : Int) = (678064922820163361213347060320421169461895842120356981321636693854136981857860156686902182662500710939494415629014194905599720102150044 : Int) * 1148492213789 * 13835147427001609642550718311391318803541281892953734129658908782167738259395159937251824345351667004053271919985688257772465 := rfl
  have hBridge21 : (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogH0) = N3.frac (678064922820163361213347060320421169461895842120356981321636693854136981857860156686902182662500710939494415629014194905599720102150044) (15889559096534265932839483446161955589355389614089334630726085310697839679867860764486070071171901709206687503473153580365920813697519885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (15889559096534265932839483446161955589355389614089334630726085310697839679867860764486070071171901709206687503473153580365920813697519885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15889559096534265932839483446161955589355389614089334630726085310697839679867860764486070071171901709206687503473153580365920813697519885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (678064922820163361213347060320421169461895842120356981321636693854136981857860156686902182662500710939494415629014194905599720102150044 : Int) * (15889559096534265932839483446161955589355389614089334630726085310697839679867860764486070071171901709206687503473153580365920813697519885 : Int) = (1356129845640326722426694120640842338923791684240713962643273387708273963715720313373804365325001421878988831258028389811199440204300088 : Int) * 1 * 15889559096534265932839483446161955589355389614089334630726085310697839679867860764486070071171901709206687503473153580365920813697519885 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogH0)) = N3.frac (1356129845640326722426694120640842338923791684240713962643273387708273963715720313373804365325001421878988831258028389811199440204300088) (15889559096534265932839483446161955589355389614089334630726085310697839679867860764486070071171901709206687503473153580365920813697519885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5266676739656502695152341569370783021716673483799156800939862781804627930271644001268750524355784757165916725491314222754299544015854789997835121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6048737228039129587784957767613741108387757192541368620562958202132685000123141547149649214463329798825865481637141280382107360324802315079773352634704683469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48980586013 : Int) * (190672351061164947022880760712179208372872058232080654932309050806353781715556471499623652571862873027782351901806585403537306481 : Int) * (6048737228039129587784957767613741108387757192541368620562958202132685000123141547149649214463329798825865481637141280382107360324802315079773352634704683469 : Int) = (9339243491452321511634799379105764852377709624080771234865336155718998412226640452446099411925358115978591225969871586447789354546962850253 : Int) * 1148492213789 * 5266676739656502695152341569370783021716673483799156800939862781804627930271644001268750524355784757165916725491314222754299544015854789997835121 := rfl
  have hBridge31 : (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogP6) = N3.frac (9339243491452321511634799379105764852377709624080771234865336155718998412226640452446099411925358115978591225969871586447789354546962850253) (6048737228039129587784957767613741108387757192541368620562958202132685000123141547149649214463329798825865481637141280382107360324802315079773352634704683469) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1148492213789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (48980586013 : Int) * (48980586013 : Int) * (1319034365133958081736521 : Int) = (2399097806176891236169 : Int) * 1148492213789 * 1148492213789 := rfl
  have hBridge36 : (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogY) = N3.frac (2399097806176891236169) (1319034365133958081736521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G008082F03LogY ^ 2) = (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogY) := pow_two q11EdgeS001G008082F03LogY
  have hBridge38 : (q11EdgeS001G008082F03LogY ^ 2) = N3.frac (2399097806176891236169) (1319034365133958081736521) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1319034365133958081736521 - (2399097806176891236169 : Int) * 1) * (1319034365133958081736521 : Int) = (1316635267327781190500352 : Int) * 1 * 1319034365133958081736521 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G008082F03LogY ^ 2)) = N3.frac (1316635267327781190500352) (1319034365133958081736521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6048737228039129587784957767613741108387757192541368620562958202132685000123141547149649214463329798825865481637141280382107360324802315079773352634704683469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1319034365133958081736521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6037735610039241153916541584874812558046015503461941069853788315345414623827166303158018155722055834165468435318540935488783269150474127280685389301340438528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1316635267327781190500352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (9339243491452321511634799379105764852377709624080771234865336155718998412226640452446099411925358115978591225969871586447789354546962850253 : Int) * 1319034365133958081736521 * (6037735610039241153916541584874812558046015503461941069853788315345414623827166303158018155722055834165468435318540935488783269150474127280685389301340438528 : Int) = (9339243491452321511634799379105764852377709624080771234865336155718998412226640452446099411925358115978591225969871586447789354546962850253 : Int) * 6048737228039129587784957767613741108387757192541368620562958202132685000123141547149649214463329798825865481637141280382107360324802315079773352634704683469 * (1316635267327781190500352 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogP6) / ((1 : Rat) - (q11EdgeS001G008082F03LogY ^ 2))) = N3.frac (9339243491452321511634799379105764852377709624080771234865336155718998412226640452446099411925358115978591225969871586447789354546962850253) (6037735610039241153916541584874812558046015503461941069853788315345414623827166303158018155722055834165468435318540935488783269150474127280685389301340438528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6037735610039241153916541584874812558046015503461941069853788315345414623827166303158018155722055834165468435318540935488783269150474127280685389301340438528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3018867805019620576958270792437406279023007751730970534926894157672707311913583151579009077861027917082734217659270467744391634575237063640342694650670219264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (9339243491452321511634799379105764852377709624080771234865336155718998412226640452446099411925358115978591225969871586447789354546962850253 : Int) * (3018867805019620576958270792437406279023007751730970534926894157672707311913583151579009077861027917082734217659270467744391634575237063640342694650670219264 : Int) = (9339243491452321511634799379105764852377709624080771234865336155718998412226640452446099411925358115978591225969871586447789354546962850253 : Int) * 1 * 6037735610039241153916541584874812558046015503461941069853788315345414623827166303158018155722055834165468435318540935488783269150474127280685389301340438528 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogP6) / ((1 : Rat) - (q11EdgeS001G008082F03LogY ^ 2)))) = N3.frac (9339243491452321511634799379105764852377709624080771234865336155718998412226640452446099411925358115978591225969871586447789354546962850253) (3018867805019620576958270792437406279023007751730970534926894157672707311913583151579009077861027917082734217659270467744391634575237063640342694650670219264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G008082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G008082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G008082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G008082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1197472799803 : Int) * 549755813888 - (598736399901 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G008082F03LogUp - q11EdgeS001G008082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1197472799802 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (598736399901 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1197472799802 : Int) = (1 : Int) * 1099511627776 * (598736399901 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G008082F03LogUp - q11EdgeS001G008082F03LogDown) / q11EdgeS001G008082F03LogDown) = N3.frac (1) (1197472799802) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (15889559096534265932839483446161955589355389614089334630726085310697839679867860764486070071171901709206687503473153580365920813697519885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3018867805019620576958270792437406279023007751730970534926894157672707311913583151579009077861027917082734217659270467744391634575237063640342694650670219264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3486792314797661766386802765265204252271573953249270967840562752111976945260188540073755484929487244230558021396457390244772337934398808504595812321524103249920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1356129845640326722426694120640842338923791684240713962643273387708273963715720313373804365325001421878988831258028389811199440204300088 : Int) * 3018867805019620576958270792437406279023007751730970534926894157672707311913583151579009077861027917082734217659270467744391634575237063640342694650670219264 - (9339243491452321511634799379105764852377709624080771234865336155718998412226640452446099411925358115978591225969871586447789354546962850253 : Int) * 15889559096534265932839483446161955589355389614089334630726085310697839679867860764486070071171901709206687503473153580365920813697519885) * (3486792314797661766386802765265204252271573953249270967840562752111976945260188540073755484929487244230558021396457390244772337934398808504595812321524103249920 : Int) = (297588063640972358450932131880724638538995230122568699505941512269595093310675451087158250822126175558364440250830419621245503489357489260855976209399020896281 : Int) * 15889559096534265932839483446161955589355389614089334630726085310697839679867860764486070071171901709206687503473153580365920813697519885 * 3018867805019620576958270792437406279023007751730970534926894157672707311913583151579009077861027917082734217659270467744391634575237063640342694650670219264 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogP6) / ((1 : Rat) - (q11EdgeS001G008082F03LogY ^ 2))))) = N3.frac (297588063640972358450932131880724638538995230122568699505941512269595093310675451087158250822126175558364440250830419621245503489357489260855976209399020896281) (3486792314797661766386802765265204252271573953249270967840562752111976945260188540073755484929487244230558021396457390244772337934398808504595812321524103249920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G008082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3486792314797661766386802765265204252271573953249270967840562752111976945260188540073755484929487244230558021396457390244772337934398808504595812321524103249920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (66505285545304522826896720223716816945487479271874827725230460207213915734485407639956578920926804432498131206444881253142782934844947977153698202543718400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((297588063640972358450932131880724638538995230122568699505941512269595093310675451087158250822126175558364440250830419621245503489357489260855976209399020896281 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 3486792314797661766386802765265204252271573953249270967840562752111976945260188540073755484929487244230558021396457390244772337934398808504595812321524103249920) * (66505285545304522826896720223716816945487479271874827725230460207213915734485407639956578920926804432498131206444881253142782934844947977153698202543718400000000000000000000 : Int) = (236165797703578853343697732721661782435953630541096530025625799971631417183780207050624752063387712126359755116017784627912826184022180661572573382218887600504432516946783989 : Int) * 3486792314797661766386802765265204252271573953249270967840562752111976945260188540073755484929487244230558021396457390244772337934398808504595812321524103249920 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogP6) / ((1 : Rat) - (q11EdgeS001G008082F03LogY ^ 2))))) + ((q11EdgeS001G008082F03LogK : Rat) * L2.lo)) = N3.frac (236165797703578853343697732721661782435953630541096530025625799971631417183780207050624752063387712126359755116017784627912826184022180661572573382218887600504432516946783989) (66505285545304522826896720223716816945487479271874827725230460207213915734485407639956578920926804432498131206444881253142782934844947977153698202543718400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (15889559096534265932839483446161955589355389614089334630726085310697839679867860764486070071171901709206687503473153580365920813697519885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3018867805019620576958270792437406279023007751730970534926894157672707311913583151579009077861027917082734217659270467744391634575237063640342694650670219264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3486792314797661766386802765265204252271573953249270967840562752111976945260188540073755484929487244230558021396457390244772337934398808504595812321524103249920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1356129845640326722426694120640842338923791684240713962643273387708273963715720313373804365325001421878988831258028389811199440204300088 : Int) * 3018867805019620576958270792437406279023007751730970534926894157672707311913583151579009077861027917082734217659270467744391634575237063640342694650670219264 + (9339243491452321511634799379105764852377709624080771234865336155718998412226640452446099411925358115978591225969871586447789354546962850253 : Int) * 15889559096534265932839483446161955589355389614089334630726085310697839679867860764486070071171901709206687503473153580365920813697519885) * (3486792314797661766386802765265204252271573953249270967840562752111976945260188540073755484929487244230558021396457390244772337934398808504595812321524103249920 : Int) = (297588063640972380024584597135587330415381795856885508498450743896176645849601970798044583065665620708854081798407667531791235479760853955249385212883204980711 : Int) * 15889559096534265932839483446161955589355389614089334630726085310697839679867860764486070071171901709206687503473153580365920813697519885 * 3018867805019620576958270792437406279023007751730970534926894157672707311913583151579009077861027917082734217659270467744391634575237063640342694650670219264 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogP6) / ((1 : Rat) - (q11EdgeS001G008082F03LogY ^ 2))))) = N3.frac (297588063640972380024584597135587330415381795856885508498450743896176645849601970798044583065665620708854081798407667531791235479760853955249385212883204980711) (3486792314797661766386802765265204252271573953249270967840562752111976945260188540073755484929487244230558021396457390244772337934398808504595812321524103249920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3486792314797661766386802765265204252271573953249270967840562752111976945260188540073755484929487244230558021396457390244772337934398808504595812321524103249920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1197472799802 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3486792314797661766386802765265204252271573953249270967840562752111976945260188540073755484929487244230558021396457390244772337934398808504595812321524103249920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((297588063640972380024584597135587330415381795856885508498450743896176645849601970798044583065665620708854081798407667531791235479760853955249385212883204980711 : Int) * 1197472799802 + (1 : Int) * 3486792314797661766386802765265204252271573953249270967840562752111976945260188540073755484929487244230558021396457390244772337934398808504595812321524103249920) * (3486792314797661766386802765265204252271573953249270967840562752111976945260188540073755484929487244230558021396457390244772337934398808504595812321524103249920 : Int) = (297588063643884172522396820244916931004983885498514769473975085360128380170393574866860948786623454488192650768441554462219356270871549959846998300558284701671 : Int) * 3486792314797661766386802765265204252271573953249270967840562752111976945260188540073755484929487244230558021396457390244772337934398808504595812321524103249920 * 1197472799802 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogP6) / ((1 : Rat) - (q11EdgeS001G008082F03LogY ^ 2))))) + ((q11EdgeS001G008082F03LogUp - q11EdgeS001G008082F03LogDown) / q11EdgeS001G008082F03LogDown)) = N3.frac (297588063643884172522396820244916931004983885498514769473975085360128380170393574866860948786623454488192650768441554462219356270871549959846998300558284701671) (3486792314797661766386802765265204252271573953249270967840562752111976945260188540073755484929487244230558021396457390244772337934398808504595812321524103249920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G008082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3486792314797661766386802765265204252271573953249270967840562752111976945260188540073755484929487244230558021396457390244772337934398808504595812321524103249920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (66505285545304522826896720223716816945487479271874827725230460207213915734485407639956578920926804432498131206444881253142782934844947977153698202543718400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((297588063643884172522396820244916931004983885498514769473975085360128380170393574866860948786623454488192650768441554462219356270871549959846998300558284701671 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 3486792314797661766386802765265204252271573953249270967840562752111976945260188540073755484929487244230558021396457390244772337934398808504595812321524103249920) * (66505285545304522826896720223716816945487479271874827725230460207213915734485407639956578920926804432498131206444881253142782934844947977153698202543718400000000000000000000 : Int) = (236165797703634391789912382874596440511246650202089573757875850380124070872190411700364257501063154280866381015185008959999897467143220007317943937730958406014247333643096331 : Int) * 3486792314797661766386802765265204252271573953249270967840562752111976945260188540073755484929487244230558021396457390244772337934398808504595812321524103249920 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogP6) / ((1 : Rat) - (q11EdgeS001G008082F03LogY ^ 2))))) + ((q11EdgeS001G008082F03LogUp - q11EdgeS001G008082F03LogDown) / q11EdgeS001G008082F03LogDown)) + ((q11EdgeS001G008082F03LogK : Rat) * L2.hi)) = N3.frac (236165797703634391789912382874596440511246650202089573757875850380124070872190411700364257501063154280866381015185008959999897467143220007317943937730958406014247333643096331) (66505285545304522826896720223716816945487479271874827725230460207213915734485407639956578920926804432498131206444881253142782934844947977153698202543718400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (66505285545304522826896720223716816945487479271874827725230460207213915734485407639956578920926804432498131206444881253142782934844947977153698202543718400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3904457195077 : Int) * 66505285545304522826896720223716816945487479271874827725230460207213915734485407639956578920926804432498131206444881253142782934844947977153698202543718400000000000000000000 ≤ (236165797703578853343697732721661782435953630541096530025625799971631417183780207050624752063387712126359755116017784627912826184022180661572573382218887600504432516946783989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64858176193587438650742119352236652810385237325167195810324500449182205350922735297183881313724390629355024551610954252214757313295169419475549832857078611303169313644478464 rfl
  have hInt114 : (236165797703578853343697732721661782435953630541096530025625799971631417183780207050624752063387712126359755116017784627912826184022180661572573382218887600504432516946783989 : Int) * 1099511627776 < ((3904457195077 : Int)+1) * 66505285545304522826896720223716816945487479271874827725230460207213915734485407639956578920926804432498131206444881253142782934844947977153698202543718400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1647109351717084176154600871480164135102241946707631914905959758031710383562672342772697607202413803143106654833927000928025621549778557678148369686639788696830686355521535 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogP6) / ((1 : Rat) - (q11EdgeS001G008082F03LogY ^ 2))))) + ((q11EdgeS001G008082F03LogK : Rat) * L2.lo))) = N3.frac (3904457195077) 1099511627776 := root129_rdn_cert (3904457195077 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (66505285545304522826896720223716816945487479271874827725230460207213915734485407639956578920926804432498131206444881253142782934844947977153698202543718400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3904457195079 : Int)-1) * 66505285545304522826896720223716816945487479271874827725230460207213915734485407639956578920926804432498131206444881253142782934844947977153698202543718400000000000000000000 < (236165797703634391789912382874596440511246650202089573757875850380124070872190411700364257501063154280866381015185008959999897467143220007317943937730958406014247333643096331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59418058049902730975398642859931051493730964712299599784905431723722709660804885808956023274906322767691361545976206868030899051884660949700192212977358861388615122583289855 rfl
  have hInt118 : (236165797703634391789912382874596440511246650202089573757875850380124070872190411700364257501063154280866381015185008959999897467143220007317943937730958406014247333643096331 : Int) * 1099511627776 ≤ (3904457195079 : Int) * 66505285545304522826896720223716816945487479271874827725230460207213915734485407639956578920926804432498131206444881253142782934844947977153698202543718400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7087227495401791851498077363785765451756514559575227940325028483491206073680521831000555646020481664806769660468674385111883882960287027453505989566359538611384877416710144 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogP6) / ((1 : Rat) - (q11EdgeS001G008082F03LogY ^ 2))))) + ((q11EdgeS001G008082F03LogUp - q11EdgeS001G008082F03LogDown) / q11EdgeS001G008082F03LogDown)) + ((q11EdgeS001G008082F03LogK : Rat) * L2.hi))) = N3.frac (3904457195079) 1099511627776 := root129_rup_cert (3904457195079 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G008082F03LogPositive.lo = N3.frac (3904457195077) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G008082F03LogPositive.hi = N3.frac (3904457195079) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3904457195077 : Int) * 1099511627776 = (3904457195077 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogP6) / ((1 : Rat) - (q11EdgeS001G008082F03LogY ^ 2))))) + ((q11EdgeS001G008082F03LogK : Rat) * L2.lo))) = q11EdgeS001G008082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3904457195079 : Int) * 1099511627776 = (3904457195079 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G008082F03LogY * q11EdgeS001G008082F03LogP6) / ((1 : Rat) - (q11EdgeS001G008082F03LogY ^ 2))))) + ((q11EdgeS001G008082F03LogUp - q11EdgeS001G008082F03LogDown) / q11EdgeS001G008082F03LogDown)) + ((q11EdgeS001G008082F03LogK : Rat) * L2.hi))) = q11EdgeS001G008082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G008082F03LogValue : QI := ⟨((3904457195077 : Rat) / 1099511627776), ((3904457195079 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G008082F03LogValue_exact : logI q11EdgeS001G008082F03LogArgument = q11EdgeS001G008082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G008082F03LogArgument q11EdgeS001G008082F03LogK q11EdgeS001G008082F03LogPositive q11EdgeS001G008082F03LogValue q11EdgeS001G008082F03LogK_exact q11EdgeS001G008082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F03LogArgument = N3.frac (54605707467066705374916058571492147412221401) (1566831265209650953128772956302310025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1566831265209650953128772956302310025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1566831265209650953128772956302310024999999 rfl
  have hInt7 : (0 : Int) * 1566831265209650953128772956302310025000000 < (54605707467066705374916058571492147412221401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54605707467066705374916058571492147412221400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G008082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082F03LogPositive.lo = N3.frac (3904457195077) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G008082F03LogPositive.hi = N3.frac (3904457195079) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G008082F03LogValue.lo = N3.frac (3904457195077) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G008082F03LogValue.hi = N3.frac (3904457195079) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3904457195077 : Int) * 1099511627776 = (3904457195077 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G008082F03LogPositive.lo = q11EdgeS001G008082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3904457195079 : Int) * 1099511627776 = (3904457195079 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G008082F03LogPositive.hi = q11EdgeS001G008082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G008082F03AtanMagnitude : Rat := ((7388799532570916040549 : Rat) / 106531378225000000000)
def q11EdgeS001G008082F03AtanReduced : Rat := ((106531378225000000000 : Rat) / 7388799532570916040549)
def q11EdgeS001G008082F03AtanRatio : Rat := ((106531378225000000000 : Rat) / 7388799532570916040549)
def q11EdgeS001G008082F03AtanDown : Rat := ((15852709031 : Rat) / 1099511627776)
def q11EdgeS001G008082F03AtanUp : Rat := ((1981588629 : Rat) / 137438953472)
def q11EdgeS001G008082F03AtanIndex : Nat := 0
theorem q11EdgeS001G008082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G008082F03AtanArgument = q11EdgeS001G008082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G008082F03AtanArgument = N3.frac (7388799532570916040549) (106531378225000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt5 : (0 : Int) * 106531378225000000000 ≤ (7388799532570916040549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7388799532570916040549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G008082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G008082F03AtanMagnitude = N3.frac (7388799532570916040549) (106531378225000000000) := rfl
  have hInt8 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7388799532570916040549 : Int) * 106531378225000000000 = (7388799532570916040549 : Int) * 106531378225000000000 := rfl
  have hBridge11 : q11EdgeS001G008082F03AtanArgument = q11EdgeS001G008082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G008082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G008082F03AtanMagnitude = q11EdgeS001G008082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G008082F03AtanMagnitude = N3.frac (7388799532570916040549) (106531378225000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt5 : (1 : Int) * 106531378225000000000 < (7388799532570916040549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7282268154345916040548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G008082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7388799532570916040549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7388799532570916040549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 106531378225000000000 * (7388799532570916040549 : Int) = (106531378225000000000 : Int) * 1 * (7388799532570916040549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G008082F03AtanMagnitude) = N3.frac (106531378225000000000) (7388799532570916040549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G008082F03AtanReduced = N3.frac (106531378225000000000) (7388799532570916040549) := rfl
  have hInt14 : (7388799532570916040549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7388799532570916040549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (106531378225000000000 : Int) * 7388799532570916040549 = (106531378225000000000 : Int) * 7388799532570916040549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G008082F03AtanMagnitude) = q11EdgeS001G008082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G008082F03AtanIndex_exact : atIdx q11EdgeS001G008082F03AtanReduced = q11EdgeS001G008082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G008082F03AtanReduced = N3.frac (106531378225000000000) (7388799532570916040549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7388799532570916040549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7388799532570916040548 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (106531378225000000000 : Int) * 8 < (1 : Int) * 7388799532570916040549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6536548506770916040548 rfl
  have hBridge13 : q11EdgeS001G008082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G008082F03AtanIndex]
theorem q11EdgeS001G008082F03AtanRatio_exact : (q11EdgeS001G008082F03AtanReduced - (q11EdgeS001G008082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G008082F03AtanReduced * ((q11EdgeS001G008082F03AtanIndex : Rat) / 4)) = q11EdgeS001G008082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G008082F03AtanReduced = N3.frac (106531378225000000000) (7388799532570916040549) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G008082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G008082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G008082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G008082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7388799532570916040549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7388799532570916040549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((106531378225000000000 : Int) * 1 - (0 : Int) * 7388799532570916040549) * (7388799532570916040549 : Int) = (106531378225000000000 : Int) * 7388799532570916040549 * 1 := rfl
  have hBridge16 : (q11EdgeS001G008082F03AtanReduced - ((q11EdgeS001G008082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (106531378225000000000) (7388799532570916040549) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7388799532570916040549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (106531378225000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7388799532570916040549 * 1 := rfl
  have hBridge22 : (q11EdgeS001G008082F03AtanReduced * ((q11EdgeS001G008082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G008082F03AtanReduced * ((q11EdgeS001G008082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7388799532570916040549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7388799532570916040549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (106531378225000000000 : Int) * 1 * (7388799532570916040549 : Int) = (106531378225000000000 : Int) * 7388799532570916040549 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082F03AtanReduced - ((q11EdgeS001G008082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082F03AtanReduced * ((q11EdgeS001G008082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (106531378225000000000) (7388799532570916040549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G008082F03AtanRatio = N3.frac (106531378225000000000) (7388799532570916040549) := rfl
  have hInt35 : (7388799532570916040549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7388799532570916040549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (106531378225000000000 : Int) * 7388799532570916040549 = (106531378225000000000 : Int) * 7388799532570916040549 := rfl
  have hBridge38 : ((q11EdgeS001G008082F03AtanReduced - ((q11EdgeS001G008082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082F03AtanReduced * ((q11EdgeS001G008082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G008082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G008082F03AtanDown_exact : rdn q11EdgeS001G008082F03AtanRatio = q11EdgeS001G008082F03AtanDown := by
  have hBridge1 : q11EdgeS001G008082F03AtanRatio = N3.frac (106531378225000000000) (7388799532570916040549) := rfl
  have hInt2 : 0 < (7388799532570916040549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (15852709031 : Int) * 7388799532570916040549 ≤ (106531378225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3154932213646105501981 rfl
  have hInt4 : (106531378225000000000 : Int) * 1099511627776 < ((15852709031 : Int)+1) * 7388799532570916040549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4233867318924810538567 rfl
  have hBridge5 : (rdn q11EdgeS001G008082F03AtanRatio) = N3.frac (15852709031) 1099511627776 := root129_rdn_cert (15852709031 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082F03AtanDown = N3.frac (15852709031) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15852709031 : Int) * 1099511627776 = (15852709031 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G008082F03AtanRatio) = q11EdgeS001G008082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G008082F03AtanUp_exact : rup q11EdgeS001G008082F03AtanRatio = q11EdgeS001G008082F03AtanUp := by
  have hBridge1 : q11EdgeS001G008082F03AtanRatio = N3.frac (106531378225000000000) (7388799532570916040549) := rfl
  have hInt2 : 0 < (7388799532570916040549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((15852709032 : Int)-1) * 7388799532570916040549 < (106531378225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3154932213646105501980 rfl
  have hInt4 : (106531378225000000000 : Int) * 1099511627776 ≤ (15852709032 : Int) * 7388799532570916040549 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4233867318924810538568 rfl
  have hBridge5 : (rup q11EdgeS001G008082F03AtanRatio) = N3.frac (15852709032) 1099511627776 := root129_rup_cert (15852709032 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082F03AtanUp = N3.frac (1981588629) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15852709032 : Int) * 137438953472 = (1981588629 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G008082F03AtanRatio) = q11EdgeS001G008082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G008082F03AtanH0 : Rat := ((8946875910765230158997507066434883372728176779792038165541770726781801387624205768773289899017716248200134146819794660905013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G008082F03AtanH1 : Rat := ((2466757363899371748024137348440280428809480436694669188289975721751810254981300608783984496250794107 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G008082F03AtanH2 : Rat := ((1224243237912481542938324646777982139214925376124330709230484227931377959893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G008082F03AtanH3 : Rat := ((144665272458670601074251113924685682218606632602975 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G008082F03AtanH4 : Rat := ((13295922240308326981137287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G008082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082F03AtanP1 : Rat := ((251308383621548958961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G008082F03AtanP2 : Rat := ((63155903678475617049967648511502862199521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G008082F03AtanP3 : Rat := ((15871608069595945409352310190567635050287211118227116222857681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G008082F03AtanP4 : Rat := ((3988668169444889976874968856395489608849467798867069359305520231518169098012629441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G008082F03AtanP5 : Rat := ((1002385750465917856060704730863929958845175516220132235980635387857944068982764121822414106083809370801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G008082F03AtanP6 : Rat := ((251907942714863132696874419899736500871120958397910120154416859618678869958920502155607312327255465208479855821537980697761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G008082F03AtanH6_exact : hsum (-q11EdgeS001G008082F03AtanDown ^ 2) 6 0 = q11EdgeS001G008082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G008082F03AtanDown = N3.frac (15852709031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15852709031 : Int) * (15852709031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (251308383621548958961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanDown) = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F03AtanDown ^ 2) = (q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanDown) := pow_two q11EdgeS001G008082F03AtanDown
  have hBridge8 : (q11EdgeS001G008082F03AtanDown ^ 2) = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F03AtanDown ^ 2)) = N3.frac (-251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G008082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G008082F03AtanH5_exact : hsum (-q11EdgeS001G008082F03AtanDown ^ 2) 5 1 = q11EdgeS001G008082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G008082F03AtanDown = N3.frac (15852709031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15852709031 : Int) * (15852709031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (251308383621548958961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanDown) = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F03AtanDown ^ 2) = (q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanDown) := pow_two q11EdgeS001G008082F03AtanDown
  have hBridge8 : (q11EdgeS001G008082F03AtanDown ^ 2) = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F03AtanDown ^ 2)) = N3.frac (-251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-251308383621548958961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F03AtanDown ^ 2)) * q11EdgeS001G008082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082F03AtanDown ^ 2)) * q11EdgeS001G008082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082F03AtanDown ^ 2)) * q11EdgeS001G008082F03AtanH6)) = q11EdgeS001G008082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F03AtanDown ^ 2) 5 0 q11EdgeS001G008082F03AtanH6 q11EdgeS001G008082F03AtanH5 q11EdgeS001G008082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b1f28588a053dcf0 : q11EdgeS001G008082F03AtanH4 = N3.frac (13295922240308326981137287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G008082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F03AtanH4_exact : hsum (-q11EdgeS001G008082F03AtanDown ^ 2) 4 2 = q11EdgeS001G008082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G008082F03AtanDown = N3.frac (15852709031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15852709031 : Int) * (15852709031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (251308383621548958961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanDown) = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F03AtanDown ^ 2) = (q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanDown) := pow_two q11EdgeS001G008082F03AtanDown
  have hBridge8 : (q11EdgeS001G008082F03AtanDown ^ 2) = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F03AtanDown ^ 2)) = N3.frac (-251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F03AtanH4 = N3.frac (13295922240308326981137287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b1f28588a053dcf0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-251308383621548958961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-251308383621548958961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F03AtanDown ^ 2)) * q11EdgeS001G008082F03AtanH5) = N3.frac (-251308383621548958961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-251308383621548958961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295922240308326981137287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082F03AtanDown ^ 2)) * q11EdgeS001G008082F03AtanH5)) = N3.frac (13295922240308326981137287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295922240308326981137287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295922240308326981137287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082F03AtanDown ^ 2)) * q11EdgeS001G008082F03AtanH5)) = q11EdgeS001G008082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F03AtanDown ^ 2) 4 1 q11EdgeS001G008082F03AtanH5 q11EdgeS001G008082F03AtanH4 q11EdgeS001G008082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1db5e8357aaa291c : q11EdgeS001G008082F03AtanH3 = N3.frac (144665272458670601074251113924685682218606632602975) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G008082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F03AtanH3_exact : hsum (-q11EdgeS001G008082F03AtanDown ^ 2) 3 3 = q11EdgeS001G008082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G008082F03AtanDown = N3.frac (15852709031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15852709031 : Int) * (15852709031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (251308383621548958961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanDown) = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F03AtanDown ^ 2) = (q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanDown) := pow_two q11EdgeS001G008082F03AtanDown
  have hBridge8 : (q11EdgeS001G008082F03AtanDown ^ 2) = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F03AtanDown ^ 2)) = N3.frac (-251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F03AtanH3 = N3.frac (144665272458670601074251113924685682218606632602975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1db5e8357aaa291c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F03AtanH4 = N3.frac (13295922240308326981137287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b1f28588a053dcf0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-251308383621548958961 : Int) * (13295922240308326981137287 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-3341376726969689701954930603762389618669878807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F03AtanDown ^ 2)) * q11EdgeS001G008082F03AtanH4) = N3.frac (-3341376726969689701954930603762389618669878807) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-3341376726969689701954930603762389618669878807 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144665272458670601074251113924685682218606632602975 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082F03AtanDown ^ 2)) * q11EdgeS001G008082F03AtanH4)) = N3.frac (144665272458670601074251113924685682218606632602975) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144665272458670601074251113924685682218606632602975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144665272458670601074251113924685682218606632602975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082F03AtanDown ^ 2)) * q11EdgeS001G008082F03AtanH4)) = q11EdgeS001G008082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F03AtanDown ^ 2) 3 2 q11EdgeS001G008082F03AtanH4 q11EdgeS001G008082F03AtanH3 q11EdgeS001G008082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_eba13f62326bb50a : q11EdgeS001G008082F03AtanH2 = N3.frac (1224243237912481542938324646777982139214925376124330709230484227931377959893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G008082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F03AtanH2_exact : hsum (-q11EdgeS001G008082F03AtanDown ^ 2) 2 4 = q11EdgeS001G008082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G008082F03AtanDown = N3.frac (15852709031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15852709031 : Int) * (15852709031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (251308383621548958961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanDown) = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F03AtanDown ^ 2) = (q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanDown) := pow_two q11EdgeS001G008082F03AtanDown
  have hBridge8 : (q11EdgeS001G008082F03AtanDown ^ 2) = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F03AtanDown ^ 2)) = N3.frac (-251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F03AtanH2 = N3.frac (1224243237912481542938324646777982139214925376124330709230484227931377959893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eba13f62326bb50a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F03AtanH3 = N3.frac (144665272458670601074251113924685682218606632602975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1db5e8357aaa291c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-251308383621548958961 : Int) * (144665272458670601074251113924685682218606632602975 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-36355595787759492580104247372078450704192882094645749557773912881508975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F03AtanDown ^ 2)) * q11EdgeS001G008082F03AtanH3) = N3.frac (-36355595787759492580104247372078450704192882094645749557773912881508975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-36355595787759492580104247372078450704192882094645749557773912881508975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224243237912481542938324646777982139214925376124330709230484227931377959893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082F03AtanDown ^ 2)) * q11EdgeS001G008082F03AtanH3)) = N3.frac (1224243237912481542938324646777982139214925376124330709230484227931377959893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224243237912481542938324646777982139214925376124330709230484227931377959893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224243237912481542938324646777982139214925376124330709230484227931377959893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082F03AtanDown ^ 2)) * q11EdgeS001G008082F03AtanH3)) = q11EdgeS001G008082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F03AtanDown ^ 2) 2 3 q11EdgeS001G008082F03AtanH3 q11EdgeS001G008082F03AtanH2 q11EdgeS001G008082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d715cf4e9b410722 : q11EdgeS001G008082F03AtanH1 = N3.frac (2466757363899371748024137348440280428809480436694669188289975721751810254981300608783984496250794107) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G008082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F03AtanH1_exact : hsum (-q11EdgeS001G008082F03AtanDown ^ 2) 1 5 = q11EdgeS001G008082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G008082F03AtanDown = N3.frac (15852709031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15852709031 : Int) * (15852709031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (251308383621548958961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanDown) = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F03AtanDown ^ 2) = (q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanDown) := pow_two q11EdgeS001G008082F03AtanDown
  have hBridge8 : (q11EdgeS001G008082F03AtanDown ^ 2) = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F03AtanDown ^ 2)) = N3.frac (-251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F03AtanH1 = N3.frac (2466757363899371748024137348440280428809480436694669188289975721751810254981300608783984496250794107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d715cf4e9b410722
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F03AtanH2 = N3.frac (1224243237912481542938324646777982139214925376124330709230484227931377959893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eba13f62326bb50a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-251308383621548958961 : Int) * (1224243237912481542938324646777982139214925376124330709230484227931377959893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-307662589279397142112722185552263556643286627264760998857335282853528295339226492536714160951173 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F03AtanDown ^ 2)) * q11EdgeS001G008082F03AtanH2) = N3.frac (-307662589279397142112722185552263556643286627264760998857335282853528295339226492536714160951173) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-307662589279397142112722185552263556643286627264760998857335282853528295339226492536714160951173 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466757363899371748024137348440280428809480436694669188289975721751810254981300608783984496250794107 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082F03AtanDown ^ 2)) * q11EdgeS001G008082F03AtanH2)) = N3.frac (2466757363899371748024137348440280428809480436694669188289975721751810254981300608783984496250794107) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466757363899371748024137348440280428809480436694669188289975721751810254981300608783984496250794107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466757363899371748024137348440280428809480436694669188289975721751810254981300608783984496250794107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082F03AtanDown ^ 2)) * q11EdgeS001G008082F03AtanH2)) = q11EdgeS001G008082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F03AtanDown ^ 2) 1 4 q11EdgeS001G008082F03AtanH2 q11EdgeS001G008082F03AtanH1 q11EdgeS001G008082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7c66ccf122d669c4 : q11EdgeS001G008082F03AtanH0 = N3.frac (8946875910765230158997507066434883372728176779792038165541770726781801387624205768773289899017716248200134146819794660905013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G008082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F03AtanH0_exact : hsum (-q11EdgeS001G008082F03AtanDown ^ 2) 0 6 = q11EdgeS001G008082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G008082F03AtanDown = N3.frac (15852709031) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15852709031 : Int) * (15852709031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (251308383621548958961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanDown) = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F03AtanDown ^ 2) = (q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanDown) := pow_two q11EdgeS001G008082F03AtanDown
  have hBridge8 : (q11EdgeS001G008082F03AtanDown ^ 2) = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F03AtanDown ^ 2)) = N3.frac (-251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F03AtanH0 = N3.frac (8946875910765230158997507066434883372728176779792038165541770726781801387624205768773289899017716248200134146819794660905013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7c66ccf122d669c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F03AtanH1 = N3.frac (2466757363899371748024137348440280428809480436694669188289975721751810254981300608783984496250794107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d715cf4e9b410722
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-251308383621548958961 : Int) * (2466757363899371748024137348440280428809480436694669188289975721751810254981300608783984496250794107 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-619916805908104160252864555552771824253792361221306416463943631542622664148970618431250097961337725270344065775403642827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F03AtanDown ^ 2)) * q11EdgeS001G008082F03AtanH1) = N3.frac (-619916805908104160252864555552771824253792361221306416463943631542622664148970618431250097961337725270344065775403642827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-619916805908104160252864555552771824253792361221306416463943631542622664148970618431250097961337725270344065775403642827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946875910765230158997507066434883372728176779792038165541770726781801387624205768773289899017716248200134146819794660905013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082F03AtanDown ^ 2)) * q11EdgeS001G008082F03AtanH1)) = N3.frac (8946875910765230158997507066434883372728176779792038165541770726781801387624205768773289899017716248200134146819794660905013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946875910765230158997507066434883372728176779792038165541770726781801387624205768773289899017716248200134146819794660905013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946875910765230158997507066434883372728176779792038165541770726781801387624205768773289899017716248200134146819794660905013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082F03AtanDown ^ 2)) * q11EdgeS001G008082F03AtanH1)) = q11EdgeS001G008082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F03AtanDown ^ 2) 0 5 q11EdgeS001G008082F03AtanH1 q11EdgeS001G008082F03AtanH0 q11EdgeS001G008082F03AtanH1_exact hBridge33
theorem q11EdgeS001G008082F03AtanP0_exact : (q11EdgeS001G008082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G008082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G008082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a6f5ab2f7e74345a : q11EdgeS001G008082F03AtanP1 = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G008082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F03AtanP1_exact : (q11EdgeS001G008082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G008082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G008082F03AtanP1 = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a6f5ab2f7e74345a
  have hBridge2 : q11EdgeS001G008082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082F03AtanDown = N3.frac (15852709031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15852709031 : Int) * (15852709031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (251308383621548958961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanDown) = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F03AtanDown ^ 2) = (q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanDown) := pow_two q11EdgeS001G008082F03AtanDown
  have hBridge10 : (q11EdgeS001G008082F03AtanDown ^ 2) = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (251308383621548958961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (251308383621548958961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F03AtanP0 * (q11EdgeS001G008082F03AtanDown ^ 2)) = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (251308383621548958961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (251308383621548958961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F03AtanP0 * (q11EdgeS001G008082F03AtanDown ^ 2)) = q11EdgeS001G008082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F03AtanDown ^ 2) 0 q11EdgeS001G008082F03AtanP0 q11EdgeS001G008082F03AtanP1 q11EdgeS001G008082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1f7954365cbc00c1 : q11EdgeS001G008082F03AtanP2 = N3.frac (63155903678475617049967648511502862199521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G008082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F03AtanP2_exact : (q11EdgeS001G008082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G008082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G008082F03AtanP2 = N3.frac (63155903678475617049967648511502862199521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1f7954365cbc00c1
  have hBridge2 : q11EdgeS001G008082F03AtanP1 = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a6f5ab2f7e74345a
  have hBridge3 : q11EdgeS001G008082F03AtanDown = N3.frac (15852709031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15852709031 : Int) * (15852709031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (251308383621548958961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanDown) = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F03AtanDown ^ 2) = (q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanDown) := pow_two q11EdgeS001G008082F03AtanDown
  have hBridge10 : (q11EdgeS001G008082F03AtanDown ^ 2) = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (251308383621548958961 : Int) * (251308383621548958961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (63155903678475617049967648511502862199521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F03AtanP1 * (q11EdgeS001G008082F03AtanDown ^ 2)) = N3.frac (63155903678475617049967648511502862199521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63155903678475617049967648511502862199521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (63155903678475617049967648511502862199521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F03AtanP1 * (q11EdgeS001G008082F03AtanDown ^ 2)) = q11EdgeS001G008082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F03AtanDown ^ 2) 1 q11EdgeS001G008082F03AtanP1 q11EdgeS001G008082F03AtanP2 q11EdgeS001G008082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1c46992567691de0 : q11EdgeS001G008082F03AtanP3 = N3.frac (15871608069595945409352310190567635050287211118227116222857681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G008082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F03AtanP3_exact : (q11EdgeS001G008082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G008082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G008082F03AtanP3 = N3.frac (15871608069595945409352310190567635050287211118227116222857681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1c46992567691de0
  have hBridge2 : q11EdgeS001G008082F03AtanP2 = N3.frac (63155903678475617049967648511502862199521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1f7954365cbc00c1
  have hBridge3 : q11EdgeS001G008082F03AtanDown = N3.frac (15852709031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15852709031 : Int) * (15852709031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (251308383621548958961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanDown) = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F03AtanDown ^ 2) = (q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanDown) := pow_two q11EdgeS001G008082F03AtanDown
  have hBridge10 : (q11EdgeS001G008082F03AtanDown ^ 2) = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63155903678475617049967648511502862199521 : Int) * (251308383621548958961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (15871608069595945409352310190567635050287211118227116222857681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F03AtanP2 * (q11EdgeS001G008082F03AtanDown ^ 2)) = N3.frac (15871608069595945409352310190567635050287211118227116222857681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15871608069595945409352310190567635050287211118227116222857681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (15871608069595945409352310190567635050287211118227116222857681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F03AtanP2 * (q11EdgeS001G008082F03AtanDown ^ 2)) = q11EdgeS001G008082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F03AtanDown ^ 2) 2 q11EdgeS001G008082F03AtanP2 q11EdgeS001G008082F03AtanP3 q11EdgeS001G008082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b09d7624d104e8b8 : q11EdgeS001G008082F03AtanP4 = N3.frac (3988668169444889976874968856395489608849467798867069359305520231518169098012629441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G008082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F03AtanP4_exact : (q11EdgeS001G008082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G008082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G008082F03AtanP4 = N3.frac (3988668169444889976874968856395489608849467798867069359305520231518169098012629441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b09d7624d104e8b8
  have hBridge2 : q11EdgeS001G008082F03AtanP3 = N3.frac (15871608069595945409352310190567635050287211118227116222857681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1c46992567691de0
  have hBridge3 : q11EdgeS001G008082F03AtanDown = N3.frac (15852709031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15852709031 : Int) * (15852709031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (251308383621548958961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanDown) = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F03AtanDown ^ 2) = (q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanDown) := pow_two q11EdgeS001G008082F03AtanDown
  have hBridge10 : (q11EdgeS001G008082F03AtanDown ^ 2) = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15871608069595945409352310190567635050287211118227116222857681 : Int) * (251308383621548958961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3988668169444889976874968856395489608849467798867069359305520231518169098012629441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F03AtanP3 * (q11EdgeS001G008082F03AtanDown ^ 2)) = N3.frac (3988668169444889976874968856395489608849467798867069359305520231518169098012629441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3988668169444889976874968856395489608849467798867069359305520231518169098012629441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3988668169444889976874968856395489608849467798867069359305520231518169098012629441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F03AtanP3 * (q11EdgeS001G008082F03AtanDown ^ 2)) = q11EdgeS001G008082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F03AtanDown ^ 2) 3 q11EdgeS001G008082F03AtanP3 q11EdgeS001G008082F03AtanP4 q11EdgeS001G008082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7d97b83f8e37a2f5 : q11EdgeS001G008082F03AtanP5 = N3.frac (1002385750465917856060704730863929958845175516220132235980635387857944068982764121822414106083809370801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G008082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F03AtanP5_exact : (q11EdgeS001G008082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G008082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G008082F03AtanP5 = N3.frac (1002385750465917856060704730863929958845175516220132235980635387857944068982764121822414106083809370801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7d97b83f8e37a2f5
  have hBridge2 : q11EdgeS001G008082F03AtanP4 = N3.frac (3988668169444889976874968856395489608849467798867069359305520231518169098012629441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b09d7624d104e8b8
  have hBridge3 : q11EdgeS001G008082F03AtanDown = N3.frac (15852709031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15852709031 : Int) * (15852709031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (251308383621548958961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanDown) = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F03AtanDown ^ 2) = (q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanDown) := pow_two q11EdgeS001G008082F03AtanDown
  have hBridge10 : (q11EdgeS001G008082F03AtanDown ^ 2) = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3988668169444889976874968856395489608849467798867069359305520231518169098012629441 : Int) * (251308383621548958961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1002385750465917856060704730863929958845175516220132235980635387857944068982764121822414106083809370801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F03AtanP4 * (q11EdgeS001G008082F03AtanDown ^ 2)) = N3.frac (1002385750465917856060704730863929958845175516220132235980635387857944068982764121822414106083809370801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1002385750465917856060704730863929958845175516220132235980635387857944068982764121822414106083809370801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1002385750465917856060704730863929958845175516220132235980635387857944068982764121822414106083809370801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F03AtanP4 * (q11EdgeS001G008082F03AtanDown ^ 2)) = q11EdgeS001G008082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F03AtanDown ^ 2) 4 q11EdgeS001G008082F03AtanP4 q11EdgeS001G008082F03AtanP5 q11EdgeS001G008082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d8d7007cd556d1bf : q11EdgeS001G008082F03AtanP6 = N3.frac (251907942714863132696874419899736500871120958397910120154416859618678869958920502155607312327255465208479855821537980697761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G008082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F03AtanP6_exact : (q11EdgeS001G008082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G008082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G008082F03AtanP6 = N3.frac (251907942714863132696874419899736500871120958397910120154416859618678869958920502155607312327255465208479855821537980697761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d8d7007cd556d1bf
  have hBridge2 : q11EdgeS001G008082F03AtanP5 = N3.frac (1002385750465917856060704730863929958845175516220132235980635387857944068982764121822414106083809370801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7d97b83f8e37a2f5
  have hBridge3 : q11EdgeS001G008082F03AtanDown = N3.frac (15852709031) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15852709031 : Int) * (15852709031 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (251308383621548958961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanDown) = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F03AtanDown ^ 2) = (q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanDown) := pow_two q11EdgeS001G008082F03AtanDown
  have hBridge10 : (q11EdgeS001G008082F03AtanDown ^ 2) = N3.frac (251308383621548958961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1002385750465917856060704730863929958845175516220132235980635387857944068982764121822414106083809370801 : Int) * (251308383621548958961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (251907942714863132696874419899736500871120958397910120154416859618678869958920502155607312327255465208479855821537980697761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F03AtanP5 * (q11EdgeS001G008082F03AtanDown ^ 2)) = N3.frac (251907942714863132696874419899736500871120958397910120154416859618678869958920502155607312327255465208479855821537980697761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (251907942714863132696874419899736500871120958397910120154416859618678869958920502155607312327255465208479855821537980697761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (251907942714863132696874419899736500871120958397910120154416859618678869958920502155607312327255465208479855821537980697761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F03AtanP5 * (q11EdgeS001G008082F03AtanDown ^ 2)) = q11EdgeS001G008082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F03AtanDown ^ 2) 5 q11EdgeS001G008082F03AtanP5 q11EdgeS001G008082F03AtanP6 q11EdgeS001G008082F03AtanP5_exact hBridge19
def q11EdgeS001G008082F03AtanSeries : QI := ⟨((2229040235187469731156824646616391901417221098434124076306876956103223268562535036680090470968137869352391782326893235076131244975073975044526415035406495709249 : Rat) / (45045 * 2 ^ 520)), ((2229040235328088894605836191102572852465444789235607274495087809706663109129479263314733372056341998274636463597269059236456435507513003363381409960467561252799 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G008082F03AtanShifted : QI := ⟨((2229040235187469731156824646616391901417221098434124076306876956103223268562535036680090470968137869352391782326893235076131244975073975044526415035406495709249 : Rat) / (45045 * 2 ^ 520)), ((2229040235328088894605836191102572852465444789235607274495087809706663109129479263314733372056341998274636463597269059236456435507513003363381409960467561252799 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G008082F03AtanPositive : QI := ⟨((4589759027238728549839544664921251443314875118899902934058042613983612040358243902922486925699181152276044844272193508224612210517721699016048641931572225102409161223040530557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4589759027241410647545806749328822076966162636343331671543317217566772971391995929345601223238483456946224143222472055039200871166048804851859501512540684347993525022344218499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G008082F03AtanValue : QI := ⟨((1711257215483 : Rat) / 1099511627776), ((1711257215485 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0ec59ae06482b349 : q11EdgeS001G008082F03AtanSeries.lo = N3.frac (2229040235187469731156824646616391901417221098434124076306876956103223268562535036680090470968137869352391782326893235076131244975073975044526415035406495709249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e698c1dffa41f6b8 : q11EdgeS001G008082F03AtanSeries.hi = N3.frac (2229040235328088894605836191102572852465444789235607274495087809706663109129479263314733372056341998274636463597269059236456435507513003363381409960467561252799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F03AtanSeries_exact : atser q11EdgeS001G008082F03AtanRatio = q11EdgeS001G008082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G008082F03AtanRatio q11EdgeS001G008082F03AtanDown q11EdgeS001G008082F03AtanUp q11EdgeS001G008082F03AtanH0 q11EdgeS001G008082F03AtanP6 q11EdgeS001G008082F03AtanSeries
    q11EdgeS001G008082F03AtanDown_exact q11EdgeS001G008082F03AtanUp_exact q11EdgeS001G008082F03AtanH0_exact q11EdgeS001G008082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F03AtanDown = N3.frac (15852709031) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G008082F03AtanUp = N3.frac (1981588629) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G008082F03AtanH0 = N3.frac (8946875910765230158997507066434883372728176779792038165541770726781801387624205768773289899017716248200134146819794660905013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7c66ccf122d669c4
  have hBridge7 : q11EdgeS001G008082F03AtanP6 = N3.frac (251907942714863132696874419899736500871120958397910120154416859618678869958920502155607312327255465208479855821537980697761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d8d7007cd556d1bf
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (15852709031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15852709031 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G008082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (15852709031 : Int) * (8946875910765230158997507066434883372728176779792038165541770726781801387624205768773289899017716248200134146819794660905013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (141832220549824314262333346178558592616279707145173741728780701808185296424038578424834630573739228396837704084701638750494482218272403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanH0) = N3.frac (141832220549824314262333346178558592616279707145173741728780701808185296424038578424834630573739228396837704084701638750494482218272403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15852709031 : Int) * (251907942714863132696874419899736500871120958397910120154416859618678869958920502155607312327255465208479855821537980697761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3993423318456541441632692501817438941879958584287925053298219265015689738086653643533251007419920340754574908163673070916899486179591 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanP6) = N3.frac (3993423318456541441632692501817438941879958584287925053298219265015689738086653643533251007419920340754574908163673070916899486179591) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3993423318456541441632692501817438941879958584287925053298219265015689738086653643533251007419920340754574908163673070916899486179591 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3993423318456541441632692501817438941879958584287925053298219265015689738086653643533251007419920340754574908163673070916899486179591 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanP6) / (13 : Rat)) = N3.frac (3993423318456541441632692501817438941879958584287925053298219265015689738086653643533251007419920340754574908163673070916899486179591) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((141832220549824314262333346178558592616279707145173741728780701808185296424038578424834630573739228396837704084701638750494482218272403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3993423318456541441632692501817438941879958584287925053298219265015689738086653643533251007419920340754574908163673070916899486179591 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2229040235187469731156824646616391901417221098434124076306876956103223268562535036680090470968137869352391782326893235076131244975073975044526415035406495709249 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanH0) - ((q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanP6) / (13 : Rat))) = N3.frac (2229040235187469731156824646616391901417221098434124076306876956103223268562535036680090470968137869352391782326893235076131244975073975044526415035406495709249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((141832220549824314262333346178558592616279707145173741728780701808185296424038578424834630573739228396837704084701638750494482218272403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3993423318456541441632692501817438941879958584287925053298219265015689738086653643533251007419920340754574908163673070916899486179591 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2229040235187469731156852321039988805249411612993161671158744184216212383883154393339597029698022809862141467756374655124092674179187549298907869148845720274879 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanH0) + ((q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanP6) / (13 : Rat))) = N3.frac (2229040235187469731156852321039988805249411612993161671158744184216212383883154393339597029698022809862141467756374655124092674179187549298907869148845720274879) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1981588629 : Int) * 1099511627776 - (15852709031 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G008082F03AtanUp - q11EdgeS001G008082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2229040235187469731156852321039988805249411612993161671158744184216212383883154393339597029698022809862141467756374655124092674179187549298907869148845720274879 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2229040235328088894605836191102572852465444789235607274495087809706663109129479263314733372056341998274636463597269059236456435507513003363381409960467561252799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanH0) + ((q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G008082F03AtanUp - q11EdgeS001G008082F03AtanDown)) = N3.frac (2229040235328088894605836191102572852465444789235607274495087809706663109129479263314733372056341998274636463597269059236456435507513003363381409960467561252799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G008082F03AtanSeries.lo = N3.frac (2229040235187469731156824646616391901417221098434124076306876956103223268562535036680090470968137869352391782326893235076131244975073975044526415035406495709249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ec59ae06482b349
  have hBridge52 : q11EdgeS001G008082F03AtanSeries.hi = N3.frac (2229040235328088894605836191102572852465444789235607274495087809706663109129479263314733372056341998274636463597269059236456435507513003363381409960467561252799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e698c1dffa41f6b8
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2229040235187469731156824646616391901417221098434124076306876956103223268562535036680090470968137869352391782326893235076131244975073975044526415035406495709249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2229040235187469731156824646616391901417221098434124076306876956103223268562535036680090470968137869352391782326893235076131244975073975044526415035406495709249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanH0) - ((q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanP6) / (13 : Rat))) = q11EdgeS001G008082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2229040235328088894605836191102572852465444789235607274495087809706663109129479263314733372056341998274636463597269059236456435507513003363381409960467561252799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2229040235328088894605836191102572852465444789235607274495087809706663109129479263314733372056341998274636463597269059236456435507513003363381409960467561252799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanH0) + ((q11EdgeS001G008082F03AtanDown * q11EdgeS001G008082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G008082F03AtanUp - q11EdgeS001G008082F03AtanDown)) = q11EdgeS001G008082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b7c273bee9a7dcbf : q11EdgeS001G008082F03AtanShifted.lo = N3.frac (2229040235187469731156824646616391901417221098434124076306876956103223268562535036680090470968137869352391782326893235076131244975073975044526415035406495709249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e34bf2da132141c1 : q11EdgeS001G008082F03AtanShifted.hi = N3.frac (2229040235328088894605836191102572852465444789235607274495087809706663109129479263314733372056341998274636463597269059236456435507513003363381409960467561252799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F03AtanShifted_exact : atanS q11EdgeS001G008082F03AtanReduced = q11EdgeS001G008082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G008082F03AtanReduced q11EdgeS001G008082F03AtanRatio q11EdgeS001G008082F03AtanIndex q11EdgeS001G008082F03AtanSeries q11EdgeS001G008082F03AtanShifted
    q11EdgeS001G008082F03AtanIndex_exact q11EdgeS001G008082F03AtanRatio_exact q11EdgeS001G008082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F03AtanSeries.lo = N3.frac (2229040235187469731156824646616391901417221098434124076306876956103223268562535036680090470968137869352391782326893235076131244975073975044526415035406495709249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ec59ae06482b349
  have hBridge5 : q11EdgeS001G008082F03AtanSeries.hi = N3.frac (2229040235328088894605836191102572852465444789235607274495087809706663109129479263314733372056341998274636463597269059236456435507513003363381409960467561252799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e698c1dffa41f6b8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2229040235187469731156824646616391901417221098434124076306876956103223268562535036680090470968137869352391782326893235076131244975073975044526415035406495709249 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2229040235187469731156824646616391901417221098434124076306876956103223268562535036680090470968137869352391782326893235076131244975073975044526415035406495709249 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G008082F03AtanSeries.lo) = N3.frac (2229040235187469731156824646616391901417221098434124076306876956103223268562535036680090470968137869352391782326893235076131244975073975044526415035406495709249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2229040235328088894605836191102572852465444789235607274495087809706663109129479263314733372056341998274636463597269059236456435507513003363381409960467561252799 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2229040235328088894605836191102572852465444789235607274495087809706663109129479263314733372056341998274636463597269059236456435507513003363381409960467561252799 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G008082F03AtanSeries.hi) = N3.frac (2229040235328088894605836191102572852465444789235607274495087809706663109129479263314733372056341998274636463597269059236456435507513003363381409960467561252799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G008082F03AtanShifted.lo = N3.frac (2229040235187469731156824646616391901417221098434124076306876956103223268562535036680090470968137869352391782326893235076131244975073975044526415035406495709249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7c273bee9a7dcbf
  have hBridge17 : q11EdgeS001G008082F03AtanShifted.hi = N3.frac (2229040235328088894605836191102572852465444789235607274495087809706663109129479263314733372056341998274636463597269059236456435507513003363381409960467561252799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e34bf2da132141c1
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2229040235187469731156824646616391901417221098434124076306876956103223268562535036680090470968137869352391782326893235076131244975073975044526415035406495709249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2229040235187469731156824646616391901417221098434124076306876956103223268562535036680090470968137869352391782326893235076131244975073975044526415035406495709249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G008082F03AtanSeries.lo) = q11EdgeS001G008082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2229040235328088894605836191102572852465444789235607274495087809706663109129479263314733372056341998274636463597269059236456435507513003363381409960467561252799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2229040235328088894605836191102572852465444789235607274495087809706663109129479263314733372056341998274636463597269059236456435507513003363381409960467561252799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G008082F03AtanSeries.hi) = q11EdgeS001G008082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G008082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_830d623f6b7ed9af : q11EdgeS001G008082F03AtanPositive.lo = N3.frac (4589759027238728549839544664921251443314875118899902934058042613983612040358243902922486925699181152276044844272193508224612210517721699016048641931572225102409161223040530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d10c5e43629f632 : q11EdgeS001G008082F03AtanPositive.hi = N3.frac (4589759027241410647545806749328822076966162636343331671543317217566772971391995929345601223238483456946224143222472055039200871166048804851859501512540684347993525022344218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F03AtanPositive_exact : atanP q11EdgeS001G008082F03AtanMagnitude = q11EdgeS001G008082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G008082F03AtanMagnitude q11EdgeS001G008082F03AtanReduced q11EdgeS001G008082F03AtanShifted q11EdgeS001G008082F03AtanPositive
    q11EdgeS001G008082F03AtanReduced_exact q11EdgeS001G008082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F03AtanMagnitude = N3.frac (7388799532570916040549) (106531378225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt7 : (1 : Int) * 106531378225000000000 < (7388799532570916040549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7282268154345916040548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G008082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G008082F03AtanShifted.lo = N3.frac (2229040235187469731156824646616391901417221098434124076306876956103223268562535036680090470968137869352391782326893235076131244975073975044526415035406495709249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7c273bee9a7dcbf
  have hBridge24 : q11EdgeS001G008082F03AtanShifted.hi = N3.frac (2229040235328088894605836191102572852465444789235607274495087809706663109129479263314733372056341998274636463597269059236456435507513003363381409960467561252799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e34bf2da132141c1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2229040235328088894605836191102572852465444789235607274495087809706663109129479263314733372056341998274636463597269059236456435507513003363381409960467561252799 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4589759027238728549839544664921251443314875118899902934058042613983612040358243902922486925699181152276044844272193508224612210517721699016048641931572225102409161223040530557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082F03AtanShifted.hi) = N3.frac (4589759027238728549839544664921251443314875118899902934058042613983612040358243902922486925699181152276044844272193508224612210517721699016048641931572225102409161223040530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2229040235187469731156824646616391901417221098434124076306876956103223268562535036680090470968137869352391782326893235076131244975073975044526415035406495709249 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4589759027241410647545806749328822076966162636343331671543317217566772971391995929345601223238483456946224143222472055039200871166048804851859501512540684347993525022344218499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082F03AtanShifted.lo) = N3.frac (4589759027241410647545806749328822076966162636343331671543317217566772971391995929345601223238483456946224143222472055039200871166048804851859501512540684347993525022344218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G008082F03AtanPositive.lo = N3.frac (4589759027238728549839544664921251443314875118899902934058042613983612040358243902922486925699181152276044844272193508224612210517721699016048641931572225102409161223040530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_830d623f6b7ed9af
  have hBridge46 : q11EdgeS001G008082F03AtanPositive.hi = N3.frac (4589759027241410647545806749328822076966162636343331671543317217566772971391995929345601223238483456946224143222472055039200871166048804851859501512540684347993525022344218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d10c5e43629f632
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4589759027238728549839544664921251443314875118899902934058042613983612040358243902922486925699181152276044844272193508224612210517721699016048641931572225102409161223040530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4589759027238728549839544664921251443314875118899902934058042613983612040358243902922486925699181152276044844272193508224612210517721699016048641931572225102409161223040530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082F03AtanShifted.hi) = q11EdgeS001G008082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4589759027241410647545806749328822076966162636343331671543317217566772971391995929345601223238483456946224143222472055039200871166048804851859501512540684347993525022344218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4589759027241410647545806749328822076966162636343331671543317217566772971391995929345601223238483456946224143222472055039200871166048804851859501512540684347993525022344218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082F03AtanShifted.lo) = q11EdgeS001G008082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G008082F03AtanValue_exact : atanI q11EdgeS001G008082F03AtanArgument = q11EdgeS001G008082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G008082F03AtanArgument q11EdgeS001G008082F03AtanMagnitude q11EdgeS001G008082F03AtanPositive q11EdgeS001G008082F03AtanValue
    q11EdgeS001G008082F03AtanMagnitude_exact q11EdgeS001G008082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F03AtanArgument = N3.frac (7388799532570916040549) (106531378225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt7 : (0 : Int) * 106531378225000000000 ≤ (7388799532570916040549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7388799532570916040549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G008082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082F03AtanPositive.lo = N3.frac (4589759027238728549839544664921251443314875118899902934058042613983612040358243902922486925699181152276044844272193508224612210517721699016048641931572225102409161223040530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_830d623f6b7ed9af
  have hBridge10 : q11EdgeS001G008082F03AtanPositive.hi = N3.frac (4589759027241410647545806749328822076966162636343331671543317217566772971391995929345601223238483456946224143222472055039200871166048804851859501512540684347993525022344218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d10c5e43629f632
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1711257215483 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4589759027238728549839544664921251443314875118899902934058042613983612040358243902922486925699181152276044844272193508224612210517721699016048641931572225102409161223040530557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 773081210528365190216969704885925798622605038512846843521797585275700278309478249583933057184318877971503699196584766554216013434655364410957948546280208320112748749737951232 rfl
  have hInt13 : (4589759027238728549839544664921251443314875118899902934058042613983612040358243902922486925699181152276044844272193508224612210517721699016048641931572225102409161223040530557 : Int) * 1099511627776 < ((1711257215483 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2175916388125269020477912892986058277609367780767350225323699608242106658871493056910404968992088177205730114533934101417987812987532786190785721958988630079887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G008082F03AtanPositive.lo) = N3.frac (1711257215483) 1099511627776 := root129_rdn_cert (1711257215483 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1711257215485 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4589759027241410647545806749328822076966162636343331671543317217566772971391995929345601223238483456946224143222472055039200871166048804851859501512540684347993525022344218499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 773081226741231314960783130636842384804957366323517990750697856046258310345471141826663374265039617393562982186263831895823815847894424537610173668192151225878453218101428223 rfl
  have hInt17 : (4589759027241410647545806749328822076966162636343331671543317217566772971391995929345601223238483456946224143222472055039200871166048804851859501512540684347993525022344218499 : Int) * 1099511627776 ≤ (1711257215485 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2175916371912402895734099467235141691427015452956679078094799337471548626835500164667674651911367437783670831544255036076380010574293726064133496837076687174121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G008082F03AtanPositive.hi) = N3.frac (1711257215485) 1099511627776 := root129_rup_cert (1711257215485 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G008082F03AtanValue.lo = N3.frac (1711257215483) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G008082F03AtanValue.hi = N3.frac (1711257215485) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1711257215483 : Int) * 1099511627776 = (1711257215483 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G008082F03AtanPositive.lo) = q11EdgeS001G008082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1711257215485 : Int) * 1099511627776 = (1711257215485 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G008082F03AtanPositive.hi) = q11EdgeS001G008082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G008082F03 : EV := ⟨⟨((1294778140567 : Rat) / 274877906944), ((5179112562275 : Rat) / 1099511627776)⟩, ⟨((3904457195077 : Rat) / 2199023255552), ((3904457195079 : Rat) / 2199023255552)⟩, ⟨((1711257215483 : Rat) / 1099511627776), ((1711257215485 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G008082F03AtU_exact : edge q11EdgeS001G008082F03U q11EdgeS001G008082Y = q11EdgeS001G008082F03 := by
  refine q11Edge082_exact q11EdgeS001G008082F03U q11EdgeS001G008082Y q11EdgeS001G008082F03LogArgument q11EdgeS001G008082F03AtanArgument q11EdgeS001G008082F03LogValue q11EdgeS001G008082F03AtanValue q11EdgeS001G008082F03
    q11EdgeS001G008082F03LogArgument_exact q11EdgeS001G008082F03AtanArgument_exact q11EdgeS001G008082F03LogValue_exact q11EdgeS001G008082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F03U = N3.frac (7388799532570916040549) (1251731307114131005000) := rfl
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
  have hInt18 : (0 : Int) * 1251731307114131005000 ≤ (7388799532570916040549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7388799532570916040549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G008082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250346261422826201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250346261422826200 rfl
  have hInt22 : (0 : Int) * 250346261422826201 ≤ (21306275645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21306275645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G008082F03LogValue.lo = N3.frac (3904457195077) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G008082F03LogValue.hi = N3.frac (3904457195079) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3904457195077 : Int) * (2199023255552 : Int) = (3904457195077 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F03LogValue.lo) = N3.frac (3904457195077) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3904457195079 : Int) * (2199023255552 : Int) = (3904457195079 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F03LogValue.hi) = N3.frac (3904457195079) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G008082F03AtanValue.lo = N3.frac (1711257215483) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G008082F03AtanValue.hi = N3.frac (1711257215485) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3904457195077 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1705433939525 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F03LogValue.lo) - (1 : Rat)) = N3.frac (1705433939525) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110103450161859068025540863590400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7388799532570916040549 : Int) * (1705433939525 : Int) * (110103450161859068025540863590400 : Int) = (504044379807715835778859828551969 : Int) * 1251731307114131005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F03LogValue.lo) - (1 : Rat))) = N3.frac (504044379807715835778859828551969) (110103450161859068025540863590400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (21306275645000000 : Int) * (1711257215483 : Int) * (4300916021947619844747689984 : Int) = (569695592696499372055234375 : Int) * 250346261422826201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G008082Y * q11EdgeS001G008082F03AtanValue.lo) = N3.frac (569695592696499372055234375) (4300916021947619844747689984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110103450161859068025540863590400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110103450161859068025540863590400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((504044379807715835778859828551969 : Int) * 4300916021947619844747689984 + (569695592696499372055234375 : Int) * 110103450161859068025540863590400) * (110103450161859068025540863590400 : Int) = (518628586980746219703473828551969 : Int) * 110103450161859068025540863590400 * 4300916021947619844747689984 := rfl
  have hBridge57 : ((q11EdgeS001G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F03AtanValue.lo)) = N3.frac (518628586980746219703473828551969) (110103450161859068025540863590400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3904457195079 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1705433939527 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F03LogValue.hi) - (1 : Rat)) = N3.frac (1705433939527) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2752586254046476700638521589760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7388799532570916040549 : Int) * (1705433939527 : Int) * (2752586254046476700638521589760000 : Int) = (12601109495207673493536637545880323 : Int) * 1251731307114131005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F03LogValue.hi) - (1 : Rat))) = N3.frac (12601109495207673493536637545880323) (2752586254046476700638521589760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (21306275645000000 : Int) * (1711257215485 : Int) * (4300916021947619844747689984 : Int) = (569695592697165193169140625 : Int) * 250346261422826201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G008082Y * q11EdgeS001G008082F03AtanValue.hi) = N3.frac (569695592697165193169140625) (4300916021947619844747689984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2752586254046476700638521589760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4300916021947619844747689984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2752586254046476700638521589760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((12601109495207673493536637545880323 : Int) * 4300916021947619844747689984 + (569695592697165193169140625 : Int) * 2752586254046476700638521589760000) * (2752586254046476700638521589760000 : Int) = (12965714674533859217164887545880323 : Int) * 2752586254046476700638521589760000 * 4300916021947619844747689984 := rfl
  have hBridge77 : ((q11EdgeS001G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F03AtanValue.hi)) = N3.frac (12965714674533859217164887545880323) (2752586254046476700638521589760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110103450161859068025540863590400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5179112562268 : Int) * 110103450161859068025540863590400 ≤ (518628586980746219703473828551969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34120069255579576776166152863744 rfl
  have hInt80 : (518628586980746219703473828551969 : Int) * 1099511627776 < ((5179112562268 : Int)+1) * 110103450161859068025540863590400 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75983380906279491249374710726655 rfl
  have hBridge81 : (rdn ((q11EdgeS001G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F03AtanValue.lo))) = N3.frac (5179112562268) 1099511627776 := root129_rdn_cert (5179112562268 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2752586254046476700638521589760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5179112562275 : Int)-1) * 2752586254046476700638521589760000 < (12965714674533859217164887545880323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1054156166171382753682343904411647 rfl
  have hInt84 : (12965714674533859217164887545880323 : Int) * 1099511627776 ≤ (5179112562275 : Int) * 2752586254046476700638521589760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1698430087875093946956177685348352 rfl
  have hBridge85 : (rup ((q11EdgeS001G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F03AtanValue.hi))) = N3.frac (5179112562275) 1099511627776 := root129_rup_cert (5179112562275 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G008082F03.g.lo = N3.frac (1294778140567) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5179112562268 : Int) * 274877906944 = (1294778140567 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F03AtanValue.lo))) = q11EdgeS001G008082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G008082F03.g.hi = N3.frac (5179112562275) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5179112562275 : Int) * 1099511627776 = (5179112562275 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G008082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F03AtanValue.hi))) = q11EdgeS001G008082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G008082F03.l.lo = N3.frac (3904457195077) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3904457195077 : Int) * 2199023255552 = (3904457195077 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F03LogValue.lo) = q11EdgeS001G008082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G008082F03.l.hi = N3.frac (3904457195079) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3904457195079 : Int) * 2199023255552 = (3904457195079 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F03LogValue.hi) = q11EdgeS001G008082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G008082F03.a.lo = N3.frac (1711257215483) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1711257215483 : Int) * 1099511627776 = (1711257215483 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G008082F03AtanValue.lo = q11EdgeS001G008082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G008082F03.a.hi = N3.frac (1711257215485) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1711257215485 : Int) * 1099511627776 = (1711257215485 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G008082F03AtanValue.hi = q11EdgeS001G008082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G008082F03_exact : edge (q11EdgeS001G008082X + frequencyEdge 3) q11EdgeS001G008082Y = q11EdgeS001G008082F03 := by
  rw [q11EdgeS001G008082F03U_exact]
  exact q11EdgeS001G008082F03AtU_exact

end Li2Lean.P0.Q11Data
end
