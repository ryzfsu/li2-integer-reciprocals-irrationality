/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G001.Coordinates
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
def q11EdgeS001G001082P04U : Rat := ((331097468237914530259 : Rat) / 200202768009426205000)
def q11EdgeS001G001082P04LogArgument : Rat := ((109838200617203213523031892132360626607081 : Rat) / 40081148318636128665559733340702025000000)
def q11EdgeS001G001082P04AtanArgument : Rat := ((331097468237914530259 : Rat) / 14583111590000000000)
theorem q11EdgeS001G001082P04U_exact : q11EdgeS001G001082X - pinnedEdge 4 = q11EdgeS001G001082P04U := by
  have hBridge1 : q11EdgeS001G001082X = N3.frac (481249544244984184009) (200202768009426205000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481249544244984184009 : Int) * 32 - (24 : Int) * 200202768009426205000) * (200202768009426205000 : Int) = (331097468237914530259 : Int) * 200202768009426205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G001082X - pinnedEdge 4) = N3.frac (331097468237914530259) (200202768009426205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G001082P04U = N3.frac (331097468237914530259) (200202768009426205000) := rfl
  have hInt9 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (331097468237914530259 : Int) * 200202768009426205000 = (331097468237914530259 : Int) * 200202768009426205000 := rfl
  have hBridge12 : (q11EdgeS001G001082X - pinnedEdge 4) = q11EdgeS001G001082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G001082P04LogArgument_exact : q11EdgeS001G001082P04U ^ 2 + q11EdgeS001G001082Y ^ 2 = q11EdgeS001G001082P04LogArgument := by
  have hBridge1 : q11EdgeS001G001082P04U = N3.frac (331097468237914530259) (200202768009426205000) := rfl
  have hInt2 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (331097468237914530259 : Int) * (331097468237914530259 : Int) * (40081148318636128665559733340702025000000 : Int) = (109625533473556821194931892132360626607081 : Int) * 200202768009426205000 * 200202768009426205000 := rfl
  have hBridge6 : (q11EdgeS001G001082P04U * q11EdgeS001G001082P04U) = N3.frac (109625533473556821194931892132360626607081) (40081148318636128665559733340702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P04U ^ 2) = (q11EdgeS001G001082P04U * q11EdgeS001G001082P04U) := pow_two q11EdgeS001G001082P04U
  have hBridge8 : (q11EdgeS001G001082P04U ^ 2) = N3.frac (109625533473556821194931892132360626607081) (40081148318636128665559733340702025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
  have hInt10 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1603245932745445146622389333628081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2916622318000000 : Int) * (2916622318000000 : Int) * (1603245932745445146622389333628081 : Int) = (8506685745855693124000000000000 : Int) * 40040553601885241 * 40040553601885241 := rfl
  have hBridge14 : (q11EdgeS001G001082Y * q11EdgeS001G001082Y) = N3.frac (8506685745855693124000000000000) (1603245932745445146622389333628081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G001082Y ^ 2) = (q11EdgeS001G001082Y * q11EdgeS001G001082Y) := pow_two q11EdgeS001G001082Y
  have hBridge16 : (q11EdgeS001G001082Y ^ 2) = N3.frac (8506685745855693124000000000000) (1603245932745445146622389333628081) := hBridge15.trans hBridge14
  have hInt17 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1603245932745445146622389333628081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((109625533473556821194931892132360626607081 : Int) * 1603245932745445146622389333628081 + (8506685745855693124000000000000 : Int) * 40081148318636128665559733340702025000000) * (40081148318636128665559733340702025000000 : Int) = (109838200617203213523031892132360626607081 : Int) * 40081148318636128665559733340702025000000 * 1603245932745445146622389333628081 := rfl
  have hBridge21 : ((q11EdgeS001G001082P04U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = N3.frac (109838200617203213523031892132360626607081) (40081148318636128665559733340702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G001082P04LogArgument = N3.frac (109838200617203213523031892132360626607081) (40081148318636128665559733340702025000000) := rfl
  have hInt23 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (109838200617203213523031892132360626607081 : Int) * 40081148318636128665559733340702025000000 = (109838200617203213523031892132360626607081 : Int) * 40081148318636128665559733340702025000000 := rfl
  have hBridge26 : ((q11EdgeS001G001082P04U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = q11EdgeS001G001082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G001082P04AtanArgument_exact : q11EdgeS001G001082P04U / q11EdgeS001G001082Y = q11EdgeS001G001082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G001082P04U = N3.frac (331097468237914530259) (200202768009426205000) := rfl
  have hBridge2 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2916622318000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (331097468237914530259 : Int) * 40040553601885241 * (14583111590000000000 : Int) = (331097468237914530259 : Int) * 200202768009426205000 * (2916622318000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G001082P04U / q11EdgeS001G001082Y) = N3.frac (331097468237914530259) (14583111590000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G001082P04AtanArgument = N3.frac (331097468237914530259) (14583111590000000000) := rfl
  have hInt10 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (331097468237914530259 : Int) * 14583111590000000000 = (331097468237914530259 : Int) * 14583111590000000000 := rfl
  have hBridge13 : (q11EdgeS001G001082P04U / q11EdgeS001G001082Y) = q11EdgeS001G001082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G001082P04LogK : Int := 2
def q11EdgeS001G001082P04LogDown : Rat := ((376637096923 : Rat) / 549755813888)
def q11EdgeS001G001082P04LogUp : Rat := ((753274193847 : Rat) / 1099511627776)
def q11EdgeS001G001082P04LogY : Rat := ((-173118716965 : Rat) / 926392910811)
theorem q11EdgeS001G001082P04LogK_exact : logRed q11EdgeS001G001082P04LogArgument = q11EdgeS001G001082P04LogK := by
  have hBridge1 : q11EdgeS001G001082P04LogArgument = N3.frac (109838200617203213523031892132360626607081) (40081148318636128665559733340702025000000) := rfl
  have hInt2 : (40081148318636128665559733340702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4404686519562483212419828755231986232679 : Int) * 109838200617203213523031892132360626607081 + (12070583351192203084081153098114661522287 : Int) * 40081148318636128665559733340702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G001082P04LogArgument.num = (109838200617203213523031892132360626607081 : Int) ∧ q11EdgeS001G001082P04LogArgument.den = (40081148318636128665559733340702025000000 : Nat) := N3.canonical hInt2 (-4404686519562483212419828755231986232679) (12070583351192203084081153098114661522287) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 109838200617203213523031892132360626607081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (109838200617203213523031892132360626607081 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 109838200617203213523031892132360626607081 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40081148318636128665559733340702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40081148318636128665559733340702025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40081148318636128665559733340702025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (160324593274544514662238933362808100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (109838200617203213523031892132360626607081 : Int) * 1 * (160324593274544514662238933362808100000000 : Int) = (109838200617203213523031892132360626607081 : Int) * 40081148318636128665559733340702025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G001082P04LogArgument / pow2z (2 : Int)) = N3.frac (109838200617203213523031892132360626607081) (160324593274544514662238933362808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (160324593274544514662238933362808100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160324593274544514662238933362808099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (109838200617203213523031892132360626607081 : Int) * 3 ≤ (4 : Int) * 160324593274544514662238933362808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 311783771246568418079860057054150520178757 rfl
  have hBridge42 : (q11EdgeS001G001082P04LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (160324593274544514662238933362808100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160324593274544514662238933362808099999999 rfl
  have hInt45 : (2 : Int) * 160324593274544514662238933362808100000000 ≤ (109838200617203213523031892132360626607081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8865415302520611244617809671465679821243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G001082P04LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G001082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G001082P04LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 109838200617203213523031892132360626607081 : Int) - (Nat.log2 40081148318636128665559733340702025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G001082P04LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G001082P04LogDown_exact : rdn (q11EdgeS001G001082P04LogArgument / pow2z q11EdgeS001G001082P04LogK) = q11EdgeS001G001082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G001082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G001082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P04LogArgument = N3.frac (109838200617203213523031892132360626607081) (40081148318636128665559733340702025000000) := rfl
  have hInt10 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160324593274544514662238933362808100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109838200617203213523031892132360626607081 : Int) * 1 * (160324593274544514662238933362808100000000 : Int) = (109838200617203213523031892132360626607081 : Int) * 40081148318636128665559733340702025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P04LogArgument / pow2z q11EdgeS001G001082P04LogK) = N3.frac (109838200617203213523031892132360626607081) (160324593274544514662238933362808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160324593274544514662238933362808100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753274193846 : Int) * 160324593274544514662238933362808100000000 ≤ (109838200617203213523031892132360626607081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37600534247531878908894839904013677881856 rfl
  have hInt18 : (109838200617203213523031892132360626607081 : Int) * 1099511627776 < ((753274193846 : Int)+1) * 160324593274544514662238933362808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122724059027012635753344093458794422118143 rfl
  have hBridge19 : (rdn (q11EdgeS001G001082P04LogArgument / pow2z q11EdgeS001G001082P04LogK)) = N3.frac (753274193846) 1099511627776 := root129_rdn_cert (753274193846 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082P04LogDown = N3.frac (376637096923) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753274193846 : Int) * 549755813888 = (376637096923 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G001082P04LogArgument / pow2z q11EdgeS001G001082P04LogK)) = q11EdgeS001G001082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082P04LogUp_exact : rup (q11EdgeS001G001082P04LogArgument / pow2z q11EdgeS001G001082P04LogK) = q11EdgeS001G001082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G001082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G001082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P04LogArgument = N3.frac (109838200617203213523031892132360626607081) (40081148318636128665559733340702025000000) := rfl
  have hInt10 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160324593274544514662238933362808100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109838200617203213523031892132360626607081 : Int) * 1 * (160324593274544514662238933362808100000000 : Int) = (109838200617203213523031892132360626607081 : Int) * 40081148318636128665559733340702025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P04LogArgument / pow2z q11EdgeS001G001082P04LogK) = N3.frac (109838200617203213523031892132360626607081) (160324593274544514662238933362808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160324593274544514662238933362808100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753274193847 : Int)-1) * 160324593274544514662238933362808100000000 < (109838200617203213523031892132360626607081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37600534247531878908894839904013677881855 rfl
  have hInt18 : (109838200617203213523031892132360626607081 : Int) * 1099511627776 ≤ (753274193847 : Int) * 160324593274544514662238933362808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122724059027012635753344093458794422118144 rfl
  have hBridge19 : (rup (q11EdgeS001G001082P04LogArgument / pow2z q11EdgeS001G001082P04LogK)) = N3.frac (753274193847) 1099511627776 := root129_rup_cert (753274193847 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082P04LogUp = N3.frac (753274193847) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753274193847 : Int) * 1099511627776 = (753274193847 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G001082P04LogArgument / pow2z q11EdgeS001G001082P04LogK)) = q11EdgeS001G001082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082P04LogY_exact : logCoordinate q11EdgeS001G001082P04LogDown = q11EdgeS001G001082P04LogY := by
  have hBridge1 : q11EdgeS001G001082P04LogDown = N3.frac (376637096923) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((376637096923 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-173118716965 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G001082P04LogDown - (1 : Rat)) = N3.frac (-173118716965) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((376637096923 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (926392910811 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G001082P04LogDown + (1 : Rat)) = N3.frac (926392910811) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-173118716965 : Int) * 549755813888 * (926392910811 : Int) = (-173118716965 : Int) * 549755813888 * (926392910811 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G001082P04LogDown - (1 : Rat)) / (q11EdgeS001G001082P04LogDown + (1 : Rat))) = N3.frac (-173118716965) (926392910811) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G001082P04LogDown = ((q11EdgeS001G001082P04LogDown - (1 : Rat)) / (q11EdgeS001G001082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G001082P04LogDown = N3.frac (-173118716965) (926392910811) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G001082P04LogY = N3.frac (-173118716965) (926392910811) := rfl
  have hInt23 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-173118716965 : Int) * 926392910811 = (-173118716965 : Int) * 926392910811 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G001082P04LogDown = q11EdgeS001G001082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G001082P04LogH0 : Rat := ((12090808491847940545264485516977326990908686557382169671875127722571449124514654693088477568724564726663243679794219233684 : Rat) / 11948728693031863743782613393432267155260916818510164029573261147909772770886437141646763289136421485322314347213736216759)
def q11EdgeS001G001082P04LogH1 : Rat := ((4740719765621597087698149833687997239216677909878980962063601180796318556597952622933814697403173 : Rat) / 13922949702811051672620174172064388817434660932919012587419171251844433121587257026892382080500879)
def q11EdgeS001G001082P04LogH2 : Rat := ((16639344560990856093261886982650352338527012431589076260825789367068968224 : Rat) / 81116800542995396599089742111937768567420493190094244927271484158189132995)
def q11EdgeS001G001082P04LogH3 : Rat := ((2775997336817493588647933820847852370069474017517 : Rat) / 18903854343461732061743152469429650075266047681919)
def q11EdgeS001G001082P04LogH4 : Rat := ((359628625506745237657628 : Rat) / 3146747359069883802484977)
def q11EdgeS001G001082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082P04LogP1 : Rat := ((29970090163607778811225 : Rat) / 858203825200877400677721)
def q11EdgeS001G001082P04LogP2 : Rat := ((898206304414779738112517808042724074186000625 : Rat) / 736513805589418132275707239068687665270105753841)
def q11EdgeS001G001082P04LogP3 : Rat := ((26919323928831884460949701444533809958148989145443808044399607015625 : Rat) / 632078965270093999473426561911203391434445401481253856576141434998876361)
def q11EdgeS001G001082P04LogP4 : Rat := ((806774565290455967260307344141162187426109885566943107364974195738310884967688732500390625 : Rat) / 542452585823807208024162630080430733146804971412429061847500178643289602139763260788014886253281)
def q11EdgeS001G001082P04LogP5 : Rat := ((24179106463460436108391586669621377674517070693650659008795763461397079134694583705611035044344836310910634765625 : Rat) / 465534884144098587420101820523335083971204551370525871282075109658822315748822226297925842433886551376194065475859852601)
def q11EdgeS001G001082P04LogP6 : Rat := ((724650000785380883734641391156959885770405913915219942320133524678295157547026903059085295024809977742961744333356103141936718994140625 : Rat) / 399523818336912696352698781064235071027716952747406716587260906461757835015135313096584728075655264656894163129235683919560507028237332564602321)
theorem q11EdgeS001G001082P04LogH6_exact : hsum (q11EdgeS001G001082P04LogY ^ 2) 6 0 = q11EdgeS001G001082P04LogH6 := by
  have hBridge1 : q11EdgeS001G001082P04LogY = N3.frac (-173118716965) (926392910811) := rfl
  have hInt2 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173118716965 : Int) * (-173118716965 : Int) * (858203825200877400677721 : Int) = (29970090163607778811225 : Int) * 926392910811 * 926392910811 := rfl
  have hBridge6 : (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogY) = N3.frac (29970090163607778811225) (858203825200877400677721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P04LogY ^ 2) = (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogY) := pow_two q11EdgeS001G001082P04LogY
  have hBridge8 : (q11EdgeS001G001082P04LogY ^ 2) = N3.frac (29970090163607778811225) (858203825200877400677721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G001082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G001082P04LogH5_exact : hsum (q11EdgeS001G001082P04LogY ^ 2) 5 1 = q11EdgeS001G001082P04LogH5 := by
  have hBridge1 : q11EdgeS001G001082P04LogY = N3.frac (-173118716965) (926392910811) := rfl
  have hInt2 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173118716965 : Int) * (-173118716965 : Int) * (858203825200877400677721 : Int) = (29970090163607778811225 : Int) * 926392910811 * 926392910811 := rfl
  have hBridge6 : (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogY) = N3.frac (29970090163607778811225) (858203825200877400677721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P04LogY ^ 2) = (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogY) := pow_two q11EdgeS001G001082P04LogY
  have hBridge8 : (q11EdgeS001G001082P04LogY ^ 2) = N3.frac (29970090163607778811225) (858203825200877400677721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29970090163607778811225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 858203825200877400677721 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G001082P04LogY ^ 2) * q11EdgeS001G001082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082P04LogY ^ 2) * q11EdgeS001G001082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082P04LogY ^ 2) * q11EdgeS001G001082P04LogH6)) = q11EdgeS001G001082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P04LogY ^ 2) 5 0 q11EdgeS001G001082P04LogH6 q11EdgeS001G001082P04LogH5 q11EdgeS001G001082P04LogH6_exact hBridge32
theorem q11EdgeS001G001082P04LogH4_exact : hsum (q11EdgeS001G001082P04LogY ^ 2) 4 2 = q11EdgeS001G001082P04LogH4 := by
  have hBridge1 : q11EdgeS001G001082P04LogY = N3.frac (-173118716965) (926392910811) := rfl
  have hInt2 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173118716965 : Int) * (-173118716965 : Int) * (858203825200877400677721 : Int) = (29970090163607778811225 : Int) * 926392910811 * 926392910811 := rfl
  have hBridge6 : (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogY) = N3.frac (29970090163607778811225) (858203825200877400677721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P04LogY ^ 2) = (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogY) := pow_two q11EdgeS001G001082P04LogY
  have hBridge8 : (q11EdgeS001G001082P04LogY ^ 2) = N3.frac (29970090163607778811225) (858203825200877400677721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P04LogH4 = N3.frac (359628625506745237657628) (3146747359069883802484977) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9440242077209651407454931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29970090163607778811225 : Int) * (1 : Int) * (9440242077209651407454931 : Int) = (29970090163607778811225 : Int) * 858203825200877400677721 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G001082P04LogY ^ 2) * q11EdgeS001G001082P04LogH5) = N3.frac (29970090163607778811225) (9440242077209651407454931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9440242077209651407454931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3146747359069883802484977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9440242077209651407454931 + (29970090163607778811225 : Int) * 9) * (3146747359069883802484977 : Int) = (359628625506745237657628 : Int) * 9 * 9440242077209651407454931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082P04LogY ^ 2) * q11EdgeS001G001082P04LogH5)) = N3.frac (359628625506745237657628) (3146747359069883802484977) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3146747359069883802484977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3146747359069883802484977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (359628625506745237657628 : Int) * 3146747359069883802484977 = (359628625506745237657628 : Int) * 3146747359069883802484977 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082P04LogY ^ 2) * q11EdgeS001G001082P04LogH5)) = q11EdgeS001G001082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P04LogY ^ 2) 4 1 q11EdgeS001G001082P04LogH5 q11EdgeS001G001082P04LogH4 q11EdgeS001G001082P04LogH5_exact hBridge32
theorem q11EdgeS001G001082P04LogH3_exact : hsum (q11EdgeS001G001082P04LogY ^ 2) 3 3 = q11EdgeS001G001082P04LogH3 := by
  have hBridge1 : q11EdgeS001G001082P04LogY = N3.frac (-173118716965) (926392910811) := rfl
  have hInt2 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173118716965 : Int) * (-173118716965 : Int) * (858203825200877400677721 : Int) = (29970090163607778811225 : Int) * 926392910811 * 926392910811 := rfl
  have hBridge6 : (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogY) = N3.frac (29970090163607778811225) (858203825200877400677721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P04LogY ^ 2) = (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogY) := pow_two q11EdgeS001G001082P04LogY
  have hBridge8 : (q11EdgeS001G001082P04LogY ^ 2) = N3.frac (29970090163607778811225) (858203825200877400677721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P04LogH3 = N3.frac (2775997336817493588647933820847852370069474017517) (18903854343461732061743152469429650075266047681919) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P04LogH4 = N3.frac (359628625506745237657628) (3146747359069883802484977) := rfl
  have hInt19 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3146747359069883802484977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2700550620494533151677593209918521439323721097417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29970090163607778811225 : Int) * (359628625506745237657628 : Int) * (2700550620494533151677593209918521439323721097417 : Int) = (10778102331851490995762944418475847249393274300 : Int) * 858203825200877400677721 * 3146747359069883802484977 := rfl
  have hBridge23 : ((q11EdgeS001G001082P04LogY ^ 2) * q11EdgeS001G001082P04LogH4) = N3.frac (10778102331851490995762944418475847249393274300) (2700550620494533151677593209918521439323721097417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2700550620494533151677593209918521439323721097417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18903854343461732061743152469429650075266047681919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2700550620494533151677593209918521439323721097417 + (10778102331851490995762944418475847249393274300 : Int) * 7) * (18903854343461732061743152469429650075266047681919 : Int) = (2775997336817493588647933820847852370069474017517 : Int) * 7 * 2700550620494533151677593209918521439323721097417 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082P04LogY ^ 2) * q11EdgeS001G001082P04LogH4)) = N3.frac (2775997336817493588647933820847852370069474017517) (18903854343461732061743152469429650075266047681919) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18903854343461732061743152469429650075266047681919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18903854343461732061743152469429650075266047681919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2775997336817493588647933820847852370069474017517 : Int) * 18903854343461732061743152469429650075266047681919 = (2775997336817493588647933820847852370069474017517 : Int) * 18903854343461732061743152469429650075266047681919 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082P04LogY ^ 2) * q11EdgeS001G001082P04LogH4)) = q11EdgeS001G001082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P04LogY ^ 2) 3 2 q11EdgeS001G001082P04LogH4 q11EdgeS001G001082P04LogH3 q11EdgeS001G001082P04LogH4_exact hBridge32
theorem q11EdgeS001G001082P04LogH2_exact : hsum (q11EdgeS001G001082P04LogY ^ 2) 2 4 = q11EdgeS001G001082P04LogH2 := by
  have hBridge1 : q11EdgeS001G001082P04LogY = N3.frac (-173118716965) (926392910811) := rfl
  have hInt2 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173118716965 : Int) * (-173118716965 : Int) * (858203825200877400677721 : Int) = (29970090163607778811225 : Int) * 926392910811 * 926392910811 := rfl
  have hBridge6 : (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogY) = N3.frac (29970090163607778811225) (858203825200877400677721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P04LogY ^ 2) = (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogY) := pow_two q11EdgeS001G001082P04LogY
  have hBridge8 : (q11EdgeS001G001082P04LogY ^ 2) = N3.frac (29970090163607778811225) (858203825200877400677721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P04LogH2 = N3.frac (16639344560990856093261886982650352338527012431589076260825789367068968224) (81116800542995396599089742111937768567420493190094244927271484158189132995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P04LogH3 = N3.frac (2775997336817493588647933820847852370069474017517) (18903854343461732061743152469429650075266047681919) := rfl
  have hInt19 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18903854343461732061743152469429650075266047681919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16223360108599079319817948422387553713484098638018848985454296831637826599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29970090163607778811225 : Int) * (2775997336817493588647933820847852370069474017517 : Int) * (16223360108599079319817948422387553713484098638018848985454296831637826599 : Int) = (83196890478355354688787712052559725008582758714045455074298507086228325 : Int) * 858203825200877400677721 * 18903854343461732061743152469429650075266047681919 := rfl
  have hBridge23 : ((q11EdgeS001G001082P04LogY ^ 2) * q11EdgeS001G001082P04LogH3) = N3.frac (83196890478355354688787712052559725008582758714045455074298507086228325) (16223360108599079319817948422387553713484098638018848985454296831637826599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16223360108599079319817948422387553713484098638018848985454296831637826599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (81116800542995396599089742111937768567420493190094244927271484158189132995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16223360108599079319817948422387553713484098638018848985454296831637826599 + (83196890478355354688787712052559725008582758714045455074298507086228325 : Int) * 5) * (81116800542995396599089742111937768567420493190094244927271484158189132995 : Int) = (16639344560990856093261886982650352338527012431589076260825789367068968224 : Int) * 5 * 16223360108599079319817948422387553713484098638018848985454296831637826599 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082P04LogY ^ 2) * q11EdgeS001G001082P04LogH3)) = N3.frac (16639344560990856093261886982650352338527012431589076260825789367068968224) (81116800542995396599089742111937768567420493190094244927271484158189132995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (81116800542995396599089742111937768567420493190094244927271484158189132995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (81116800542995396599089742111937768567420493190094244927271484158189132995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16639344560990856093261886982650352338527012431589076260825789367068968224 : Int) * 81116800542995396599089742111937768567420493190094244927271484158189132995 = (16639344560990856093261886982650352338527012431589076260825789367068968224 : Int) * 81116800542995396599089742111937768567420493190094244927271484158189132995 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082P04LogY ^ 2) * q11EdgeS001G001082P04LogH3)) = q11EdgeS001G001082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P04LogY ^ 2) 2 3 q11EdgeS001G001082P04LogH3 q11EdgeS001G001082P04LogH2 q11EdgeS001G001082P04LogH3_exact hBridge32
theorem q11EdgeS001G001082P04LogH1_exact : hsum (q11EdgeS001G001082P04LogY ^ 2) 1 5 = q11EdgeS001G001082P04LogH1 := by
  have hBridge1 : q11EdgeS001G001082P04LogY = N3.frac (-173118716965) (926392910811) := rfl
  have hInt2 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173118716965 : Int) * (-173118716965 : Int) * (858203825200877400677721 : Int) = (29970090163607778811225 : Int) * 926392910811 * 926392910811 := rfl
  have hBridge6 : (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogY) = N3.frac (29970090163607778811225) (858203825200877400677721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P04LogY ^ 2) = (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogY) := pow_two q11EdgeS001G001082P04LogY
  have hBridge8 : (q11EdgeS001G001082P04LogY ^ 2) = N3.frac (29970090163607778811225) (858203825200877400677721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P04LogH1 = N3.frac (4740719765621597087698149833687997239216677909878980962063601180796318556597952622933814697403173) (13922949702811051672620174172064388817434660932919012587419171251844433121587257026892382080500879) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P04LogH2 = N3.frac (16639344560990856093261886982650352338527012431589076260825789367068968224) (81116800542995396599089742111937768567420493190094244927271484158189132995) := rfl
  have hInt19 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (81116800542995396599089742111937768567420493190094244927271484158189132995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13922949702811051672620174172064388817434660932919012587419171251844433121587257026892382080500879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29970090163607778811225 : Int) * (16639344560990856093261886982650352338527012431589076260825789367068968224 : Int) * (13922949702811051672620174172064388817434660932919012587419171251844433121587257026892382080500879 : Int) = (99736531351246530158091776333200966738457598905976766257210763514840849402200280636354003902880 : Int) * 858203825200877400677721 * 81116800542995396599089742111937768567420493190094244927271484158189132995 := rfl
  have hBridge23 : ((q11EdgeS001G001082P04LogY ^ 2) * q11EdgeS001G001082P04LogH2) = N3.frac (99736531351246530158091776333200966738457598905976766257210763514840849402200280636354003902880) (13922949702811051672620174172064388817434660932919012587419171251844433121587257026892382080500879) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13922949702811051672620174172064388817434660932919012587419171251844433121587257026892382080500879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13922949702811051672620174172064388817434660932919012587419171251844433121587257026892382080500879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13922949702811051672620174172064388817434660932919012587419171251844433121587257026892382080500879 + (99736531351246530158091776333200966738457598905976766257210763514840849402200280636354003902880 : Int) * 3) * (13922949702811051672620174172064388817434660932919012587419171251844433121587257026892382080500879 : Int) = (4740719765621597087698149833687997239216677909878980962063601180796318556597952622933814697403173 : Int) * 3 * 13922949702811051672620174172064388817434660932919012587419171251844433121587257026892382080500879 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082P04LogY ^ 2) * q11EdgeS001G001082P04LogH2)) = N3.frac (4740719765621597087698149833687997239216677909878980962063601180796318556597952622933814697403173) (13922949702811051672620174172064388817434660932919012587419171251844433121587257026892382080500879) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13922949702811051672620174172064388817434660932919012587419171251844433121587257026892382080500879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13922949702811051672620174172064388817434660932919012587419171251844433121587257026892382080500879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4740719765621597087698149833687997239216677909878980962063601180796318556597952622933814697403173 : Int) * 13922949702811051672620174172064388817434660932919012587419171251844433121587257026892382080500879 = (4740719765621597087698149833687997239216677909878980962063601180796318556597952622933814697403173 : Int) * 13922949702811051672620174172064388817434660932919012587419171251844433121587257026892382080500879 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082P04LogY ^ 2) * q11EdgeS001G001082P04LogH2)) = q11EdgeS001G001082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P04LogY ^ 2) 1 4 q11EdgeS001G001082P04LogH2 q11EdgeS001G001082P04LogH1 q11EdgeS001G001082P04LogH2_exact hBridge32
theorem q11EdgeS001G001082P04LogH0_exact : hsum (q11EdgeS001G001082P04LogY ^ 2) 0 6 = q11EdgeS001G001082P04LogH0 := by
  have hBridge1 : q11EdgeS001G001082P04LogY = N3.frac (-173118716965) (926392910811) := rfl
  have hInt2 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173118716965 : Int) * (-173118716965 : Int) * (858203825200877400677721 : Int) = (29970090163607778811225 : Int) * 926392910811 * 926392910811 := rfl
  have hBridge6 : (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogY) = N3.frac (29970090163607778811225) (858203825200877400677721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P04LogY ^ 2) = (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogY) := pow_two q11EdgeS001G001082P04LogY
  have hBridge8 : (q11EdgeS001G001082P04LogY ^ 2) = N3.frac (29970090163607778811225) (858203825200877400677721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P04LogH0 = N3.frac (12090808491847940545264485516977326990908686557382169671875127722571449124514654693088477568724564726663243679794219233684) (11948728693031863743782613393432267155260916818510164029573261147909772770886437141646763289136421485322314347213736216759) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P04LogH1 = N3.frac (4740719765621597087698149833687997239216677909878980962063601180796318556597952622933814697403173) (13922949702811051672620174172064388817434660932919012587419171251844433121587257026892382080500879) := rfl
  have hInt19 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13922949702811051672620174172064388817434660932919012587419171251844433121587257026892382080500879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11948728693031863743782613393432267155260916818510164029573261147909772770886437141646763289136421485322314347213736216759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29970090163607778811225 : Int) * (4740719765621597087698149833687997239216677909878980962063601180796318556597952622933814697403173 : Int) * (11948728693031863743782613393432267155260916818510164029573261147909772770886437141646763289136421485322314347213736216759 : Int) = (142079798816076801481872123545059835647769738872005642301866574661676353628217551441714279588143241340929332580483016925 : Int) * 858203825200877400677721 * 13922949702811051672620174172064388817434660932919012587419171251844433121587257026892382080500879 := rfl
  have hBridge23 : ((q11EdgeS001G001082P04LogY ^ 2) * q11EdgeS001G001082P04LogH1) = N3.frac (142079798816076801481872123545059835647769738872005642301866574661676353628217551441714279588143241340929332580483016925) (11948728693031863743782613393432267155260916818510164029573261147909772770886437141646763289136421485322314347213736216759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11948728693031863743782613393432267155260916818510164029573261147909772770886437141646763289136421485322314347213736216759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11948728693031863743782613393432267155260916818510164029573261147909772770886437141646763289136421485322314347213736216759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11948728693031863743782613393432267155260916818510164029573261147909772770886437141646763289136421485322314347213736216759 + (142079798816076801481872123545059835647769738872005642301866574661676353628217551441714279588143241340929332580483016925 : Int) * 1) * (11948728693031863743782613393432267155260916818510164029573261147909772770886437141646763289136421485322314347213736216759 : Int) = (12090808491847940545264485516977326990908686557382169671875127722571449124514654693088477568724564726663243679794219233684 : Int) * 1 * 11948728693031863743782613393432267155260916818510164029573261147909772770886437141646763289136421485322314347213736216759 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082P04LogY ^ 2) * q11EdgeS001G001082P04LogH1)) = N3.frac (12090808491847940545264485516977326990908686557382169671875127722571449124514654693088477568724564726663243679794219233684) (11948728693031863743782613393432267155260916818510164029573261147909772770886437141646763289136421485322314347213736216759) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11948728693031863743782613393432267155260916818510164029573261147909772770886437141646763289136421485322314347213736216759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11948728693031863743782613393432267155260916818510164029573261147909772770886437141646763289136421485322314347213736216759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12090808491847940545264485516977326990908686557382169671875127722571449124514654693088477568724564726663243679794219233684 : Int) * 11948728693031863743782613393432267155260916818510164029573261147909772770886437141646763289136421485322314347213736216759 = (12090808491847940545264485516977326990908686557382169671875127722571449124514654693088477568724564726663243679794219233684 : Int) * 11948728693031863743782613393432267155260916818510164029573261147909772770886437141646763289136421485322314347213736216759 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082P04LogY ^ 2) * q11EdgeS001G001082P04LogH1)) = q11EdgeS001G001082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P04LogY ^ 2) 0 5 q11EdgeS001G001082P04LogH1 q11EdgeS001G001082P04LogH0 q11EdgeS001G001082P04LogH1_exact hBridge32
theorem q11EdgeS001G001082P04LogP0_exact : (q11EdgeS001G001082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G001082P04LogP0 := by
  have hBridge1 : q11EdgeS001G001082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G001082P04LogP1_exact : (q11EdgeS001G001082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G001082P04LogP1 := by
  have hBridge1 : q11EdgeS001G001082P04LogP1 = N3.frac (29970090163607778811225) (858203825200877400677721) := rfl
  have hBridge2 : q11EdgeS001G001082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082P04LogY = N3.frac (-173118716965) (926392910811) := rfl
  have hInt4 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173118716965 : Int) * (-173118716965 : Int) * (858203825200877400677721 : Int) = (29970090163607778811225 : Int) * 926392910811 * 926392910811 := rfl
  have hBridge8 : (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogY) = N3.frac (29970090163607778811225) (858203825200877400677721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P04LogY ^ 2) = (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogY) := pow_two q11EdgeS001G001082P04LogY
  have hBridge10 : (q11EdgeS001G001082P04LogY ^ 2) = N3.frac (29970090163607778811225) (858203825200877400677721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29970090163607778811225 : Int) * (858203825200877400677721 : Int) = (29970090163607778811225 : Int) * 1 * 858203825200877400677721 := rfl
  have hBridge15 : (q11EdgeS001G001082P04LogP0 * (q11EdgeS001G001082P04LogY ^ 2)) = N3.frac (29970090163607778811225) (858203825200877400677721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29970090163607778811225 : Int) * 858203825200877400677721 = (29970090163607778811225 : Int) * 858203825200877400677721 := rfl
  have hBridge19 : (q11EdgeS001G001082P04LogP0 * (q11EdgeS001G001082P04LogY ^ 2)) = q11EdgeS001G001082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P04LogY ^ 2) 0 q11EdgeS001G001082P04LogP0 q11EdgeS001G001082P04LogP1 q11EdgeS001G001082P04LogP0_exact hBridge19
theorem q11EdgeS001G001082P04LogP2_exact : (q11EdgeS001G001082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G001082P04LogP2 := by
  have hBridge1 : q11EdgeS001G001082P04LogP2 = N3.frac (898206304414779738112517808042724074186000625) (736513805589418132275707239068687665270105753841) := rfl
  have hBridge2 : q11EdgeS001G001082P04LogP1 = N3.frac (29970090163607778811225) (858203825200877400677721) := rfl
  have hBridge3 : q11EdgeS001G001082P04LogY = N3.frac (-173118716965) (926392910811) := rfl
  have hInt4 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173118716965 : Int) * (-173118716965 : Int) * (858203825200877400677721 : Int) = (29970090163607778811225 : Int) * 926392910811 * 926392910811 := rfl
  have hBridge8 : (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogY) = N3.frac (29970090163607778811225) (858203825200877400677721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P04LogY ^ 2) = (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogY) := pow_two q11EdgeS001G001082P04LogY
  have hBridge10 : (q11EdgeS001G001082P04LogY ^ 2) = N3.frac (29970090163607778811225) (858203825200877400677721) := hBridge9.trans hBridge8
  have hInt11 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (736513805589418132275707239068687665270105753841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29970090163607778811225 : Int) * (29970090163607778811225 : Int) * (736513805589418132275707239068687665270105753841 : Int) = (898206304414779738112517808042724074186000625 : Int) * 858203825200877400677721 * 858203825200877400677721 := rfl
  have hBridge15 : (q11EdgeS001G001082P04LogP1 * (q11EdgeS001G001082P04LogY ^ 2)) = N3.frac (898206304414779738112517808042724074186000625) (736513805589418132275707239068687665270105753841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (736513805589418132275707239068687665270105753841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (736513805589418132275707239068687665270105753841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (898206304414779738112517808042724074186000625 : Int) * 736513805589418132275707239068687665270105753841 = (898206304414779738112517808042724074186000625 : Int) * 736513805589418132275707239068687665270105753841 := rfl
  have hBridge19 : (q11EdgeS001G001082P04LogP1 * (q11EdgeS001G001082P04LogY ^ 2)) = q11EdgeS001G001082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P04LogY ^ 2) 1 q11EdgeS001G001082P04LogP1 q11EdgeS001G001082P04LogP2 q11EdgeS001G001082P04LogP1_exact hBridge19
theorem q11EdgeS001G001082P04LogP3_exact : (q11EdgeS001G001082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G001082P04LogP3 := by
  have hBridge1 : q11EdgeS001G001082P04LogP3 = N3.frac (26919323928831884460949701444533809958148989145443808044399607015625) (632078965270093999473426561911203391434445401481253856576141434998876361) := rfl
  have hBridge2 : q11EdgeS001G001082P04LogP2 = N3.frac (898206304414779738112517808042724074186000625) (736513805589418132275707239068687665270105753841) := rfl
  have hBridge3 : q11EdgeS001G001082P04LogY = N3.frac (-173118716965) (926392910811) := rfl
  have hInt4 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173118716965 : Int) * (-173118716965 : Int) * (858203825200877400677721 : Int) = (29970090163607778811225 : Int) * 926392910811 * 926392910811 := rfl
  have hBridge8 : (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogY) = N3.frac (29970090163607778811225) (858203825200877400677721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P04LogY ^ 2) = (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogY) := pow_two q11EdgeS001G001082P04LogY
  have hBridge10 : (q11EdgeS001G001082P04LogY ^ 2) = N3.frac (29970090163607778811225) (858203825200877400677721) := hBridge9.trans hBridge8
  have hInt11 : (736513805589418132275707239068687665270105753841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (632078965270093999473426561911203391434445401481253856576141434998876361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (898206304414779738112517808042724074186000625 : Int) * (29970090163607778811225 : Int) * (632078965270093999473426561911203391434445401481253856576141434998876361 : Int) = (26919323928831884460949701444533809958148989145443808044399607015625 : Int) * 736513805589418132275707239068687665270105753841 * 858203825200877400677721 := rfl
  have hBridge15 : (q11EdgeS001G001082P04LogP2 * (q11EdgeS001G001082P04LogY ^ 2)) = N3.frac (26919323928831884460949701444533809958148989145443808044399607015625) (632078965270093999473426561911203391434445401481253856576141434998876361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (632078965270093999473426561911203391434445401481253856576141434998876361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (632078965270093999473426561911203391434445401481253856576141434998876361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26919323928831884460949701444533809958148989145443808044399607015625 : Int) * 632078965270093999473426561911203391434445401481253856576141434998876361 = (26919323928831884460949701444533809958148989145443808044399607015625 : Int) * 632078965270093999473426561911203391434445401481253856576141434998876361 := rfl
  have hBridge19 : (q11EdgeS001G001082P04LogP2 * (q11EdgeS001G001082P04LogY ^ 2)) = q11EdgeS001G001082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P04LogY ^ 2) 2 q11EdgeS001G001082P04LogP2 q11EdgeS001G001082P04LogP3 q11EdgeS001G001082P04LogP2_exact hBridge19
theorem q11EdgeS001G001082P04LogP4_exact : (q11EdgeS001G001082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G001082P04LogP4 := by
  have hBridge1 : q11EdgeS001G001082P04LogP4 = N3.frac (806774565290455967260307344141162187426109885566943107364974195738310884967688732500390625) (542452585823807208024162630080430733146804971412429061847500178643289602139763260788014886253281) := rfl
  have hBridge2 : q11EdgeS001G001082P04LogP3 = N3.frac (26919323928831884460949701444533809958148989145443808044399607015625) (632078965270093999473426561911203391434445401481253856576141434998876361) := rfl
  have hBridge3 : q11EdgeS001G001082P04LogY = N3.frac (-173118716965) (926392910811) := rfl
  have hInt4 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173118716965 : Int) * (-173118716965 : Int) * (858203825200877400677721 : Int) = (29970090163607778811225 : Int) * 926392910811 * 926392910811 := rfl
  have hBridge8 : (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogY) = N3.frac (29970090163607778811225) (858203825200877400677721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P04LogY ^ 2) = (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogY) := pow_two q11EdgeS001G001082P04LogY
  have hBridge10 : (q11EdgeS001G001082P04LogY ^ 2) = N3.frac (29970090163607778811225) (858203825200877400677721) := hBridge9.trans hBridge8
  have hInt11 : (632078965270093999473426561911203391434445401481253856576141434998876361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (542452585823807208024162630080430733146804971412429061847500178643289602139763260788014886253281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26919323928831884460949701444533809958148989145443808044399607015625 : Int) * (29970090163607778811225 : Int) * (542452585823807208024162630080430733146804971412429061847500178643289602139763260788014886253281 : Int) = (806774565290455967260307344141162187426109885566943107364974195738310884967688732500390625 : Int) * 632078965270093999473426561911203391434445401481253856576141434998876361 * 858203825200877400677721 := rfl
  have hBridge15 : (q11EdgeS001G001082P04LogP3 * (q11EdgeS001G001082P04LogY ^ 2)) = N3.frac (806774565290455967260307344141162187426109885566943107364974195738310884967688732500390625) (542452585823807208024162630080430733146804971412429061847500178643289602139763260788014886253281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (542452585823807208024162630080430733146804971412429061847500178643289602139763260788014886253281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (542452585823807208024162630080430733146804971412429061847500178643289602139763260788014886253281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (806774565290455967260307344141162187426109885566943107364974195738310884967688732500390625 : Int) * 542452585823807208024162630080430733146804971412429061847500178643289602139763260788014886253281 = (806774565290455967260307344141162187426109885566943107364974195738310884967688732500390625 : Int) * 542452585823807208024162630080430733146804971412429061847500178643289602139763260788014886253281 := rfl
  have hBridge19 : (q11EdgeS001G001082P04LogP3 * (q11EdgeS001G001082P04LogY ^ 2)) = q11EdgeS001G001082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P04LogY ^ 2) 3 q11EdgeS001G001082P04LogP3 q11EdgeS001G001082P04LogP4 q11EdgeS001G001082P04LogP3_exact hBridge19
theorem q11EdgeS001G001082P04LogP5_exact : (q11EdgeS001G001082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G001082P04LogP5 := by
  have hBridge1 : q11EdgeS001G001082P04LogP5 = N3.frac (24179106463460436108391586669621377674517070693650659008795763461397079134694583705611035044344836310910634765625) (465534884144098587420101820523335083971204551370525871282075109658822315748822226297925842433886551376194065475859852601) := rfl
  have hBridge2 : q11EdgeS001G001082P04LogP4 = N3.frac (806774565290455967260307344141162187426109885566943107364974195738310884967688732500390625) (542452585823807208024162630080430733146804971412429061847500178643289602139763260788014886253281) := rfl
  have hBridge3 : q11EdgeS001G001082P04LogY = N3.frac (-173118716965) (926392910811) := rfl
  have hInt4 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173118716965 : Int) * (-173118716965 : Int) * (858203825200877400677721 : Int) = (29970090163607778811225 : Int) * 926392910811 * 926392910811 := rfl
  have hBridge8 : (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogY) = N3.frac (29970090163607778811225) (858203825200877400677721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P04LogY ^ 2) = (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogY) := pow_two q11EdgeS001G001082P04LogY
  have hBridge10 : (q11EdgeS001G001082P04LogY ^ 2) = N3.frac (29970090163607778811225) (858203825200877400677721) := hBridge9.trans hBridge8
  have hInt11 : (542452585823807208024162630080430733146804971412429061847500178643289602139763260788014886253281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (465534884144098587420101820523335083971204551370525871282075109658822315748822226297925842433886551376194065475859852601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (806774565290455967260307344141162187426109885566943107364974195738310884967688732500390625 : Int) * (29970090163607778811225 : Int) * (465534884144098587420101820523335083971204551370525871282075109658822315748822226297925842433886551376194065475859852601 : Int) = (24179106463460436108391586669621377674517070693650659008795763461397079134694583705611035044344836310910634765625 : Int) * 542452585823807208024162630080430733146804971412429061847500178643289602139763260788014886253281 * 858203825200877400677721 := rfl
  have hBridge15 : (q11EdgeS001G001082P04LogP4 * (q11EdgeS001G001082P04LogY ^ 2)) = N3.frac (24179106463460436108391586669621377674517070693650659008795763461397079134694583705611035044344836310910634765625) (465534884144098587420101820523335083971204551370525871282075109658822315748822226297925842433886551376194065475859852601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (465534884144098587420101820523335083971204551370525871282075109658822315748822226297925842433886551376194065475859852601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (465534884144098587420101820523335083971204551370525871282075109658822315748822226297925842433886551376194065475859852601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24179106463460436108391586669621377674517070693650659008795763461397079134694583705611035044344836310910634765625 : Int) * 465534884144098587420101820523335083971204551370525871282075109658822315748822226297925842433886551376194065475859852601 = (24179106463460436108391586669621377674517070693650659008795763461397079134694583705611035044344836310910634765625 : Int) * 465534884144098587420101820523335083971204551370525871282075109658822315748822226297925842433886551376194065475859852601 := rfl
  have hBridge19 : (q11EdgeS001G001082P04LogP4 * (q11EdgeS001G001082P04LogY ^ 2)) = q11EdgeS001G001082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P04LogY ^ 2) 4 q11EdgeS001G001082P04LogP4 q11EdgeS001G001082P04LogP5 q11EdgeS001G001082P04LogP4_exact hBridge19
theorem q11EdgeS001G001082P04LogP6_exact : (q11EdgeS001G001082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G001082P04LogP6 := by
  have hBridge1 : q11EdgeS001G001082P04LogP6 = N3.frac (724650000785380883734641391156959885770405913915219942320133524678295157547026903059085295024809977742961744333356103141936718994140625) (399523818336912696352698781064235071027716952747406716587260906461757835015135313096584728075655264656894163129235683919560507028237332564602321) := rfl
  have hBridge2 : q11EdgeS001G001082P04LogP5 = N3.frac (24179106463460436108391586669621377674517070693650659008795763461397079134694583705611035044344836310910634765625) (465534884144098587420101820523335083971204551370525871282075109658822315748822226297925842433886551376194065475859852601) := rfl
  have hBridge3 : q11EdgeS001G001082P04LogY = N3.frac (-173118716965) (926392910811) := rfl
  have hInt4 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173118716965 : Int) * (-173118716965 : Int) * (858203825200877400677721 : Int) = (29970090163607778811225 : Int) * 926392910811 * 926392910811 := rfl
  have hBridge8 : (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogY) = N3.frac (29970090163607778811225) (858203825200877400677721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P04LogY ^ 2) = (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogY) := pow_two q11EdgeS001G001082P04LogY
  have hBridge10 : (q11EdgeS001G001082P04LogY ^ 2) = N3.frac (29970090163607778811225) (858203825200877400677721) := hBridge9.trans hBridge8
  have hInt11 : (465534884144098587420101820523335083971204551370525871282075109658822315748822226297925842433886551376194065475859852601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (399523818336912696352698781064235071027716952747406716587260906461757835015135313096584728075655264656894163129235683919560507028237332564602321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24179106463460436108391586669621377674517070693650659008795763461397079134694583705611035044344836310910634765625 : Int) * (29970090163607778811225 : Int) * (399523818336912696352698781064235071027716952747406716587260906461757835015135313096584728075655264656894163129235683919560507028237332564602321 : Int) = (724650000785380883734641391156959885770405913915219942320133524678295157547026903059085295024809977742961744333356103141936718994140625 : Int) * 465534884144098587420101820523335083971204551370525871282075109658822315748822226297925842433886551376194065475859852601 * 858203825200877400677721 := rfl
  have hBridge15 : (q11EdgeS001G001082P04LogP5 * (q11EdgeS001G001082P04LogY ^ 2)) = N3.frac (724650000785380883734641391156959885770405913915219942320133524678295157547026903059085295024809977742961744333356103141936718994140625) (399523818336912696352698781064235071027716952747406716587260906461757835015135313096584728075655264656894163129235683919560507028237332564602321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (399523818336912696352698781064235071027716952747406716587260906461757835015135313096584728075655264656894163129235683919560507028237332564602321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (399523818336912696352698781064235071027716952747406716587260906461757835015135313096584728075655264656894163129235683919560507028237332564602321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (724650000785380883734641391156959885770405913915219942320133524678295157547026903059085295024809977742961744333356103141936718994140625 : Int) * 399523818336912696352698781064235071027716952747406716587260906461757835015135313096584728075655264656894163129235683919560507028237332564602321 = (724650000785380883734641391156959885770405913915219942320133524678295157547026903059085295024809977742961744333356103141936718994140625 : Int) * 399523818336912696352698781064235071027716952747406716587260906461757835015135313096584728075655264656894163129235683919560507028237332564602321 := rfl
  have hBridge19 : (q11EdgeS001G001082P04LogP5 * (q11EdgeS001G001082P04LogY ^ 2)) = q11EdgeS001G001082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P04LogY ^ 2) 5 q11EdgeS001G001082P04LogP5 q11EdgeS001G001082P04LogP6 q11EdgeS001G001082P04LogP5_exact hBridge19
def q11EdgeS001G001082P04LogPositive : QI := ⟨((554210084911 : Rat) / 549755813888), ((554210085685 : Rat) / 549755813888)⟩
theorem q11EdgeS001G001082P04LogPositive_exact : logPos q11EdgeS001G001082P04LogArgument q11EdgeS001G001082P04LogK = q11EdgeS001G001082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G001082P04LogArgument q11EdgeS001G001082P04LogK q11EdgeS001G001082P04LogDown q11EdgeS001G001082P04LogUp q11EdgeS001G001082P04LogY q11EdgeS001G001082P04LogH0 q11EdgeS001G001082P04LogP6 q11EdgeS001G001082P04LogPositive
    q11EdgeS001G001082P04LogDown_exact q11EdgeS001G001082P04LogUp_exact q11EdgeS001G001082P04LogY_exact q11EdgeS001G001082P04LogH0_exact q11EdgeS001G001082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P04LogDown = N3.frac (376637096923) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G001082P04LogUp = N3.frac (753274193847) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G001082P04LogY = N3.frac (-173118716965) (926392910811) := rfl
  have hBridge7 : q11EdgeS001G001082P04LogH0 = N3.frac (12090808491847940545264485516977326990908686557382169671875127722571449124514654693088477568724564726663243679794219233684) (11948728693031863743782613393432267155260916818510164029573261147909772770886437141646763289136421485322314347213736216759) := rfl
  have hBridge8 : q11EdgeS001G001082P04LogP6 = N3.frac (724650000785380883734641391156959885770405913915219942320133524678295157547026903059085295024809977742961744333356103141936718994140625) (399523818336912696352698781064235071027716952747406716587260906461757835015135313096584728075655264656894163129235683919560507028237332564602321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (376637096923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376637096922 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G001082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (926392910811 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 926392910810 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-173118716965 : Int) * 1 < (0 : Int) * 926392910811 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173118716964 rfl
  have hBridge16 : q11EdgeS001G001082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G001082P04LogY) = N3.frac (173118716965) (926392910811) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-173118716965) (926392910811))
  have hInt18 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11948728693031863743782613393432267155260916818510164029573261147909772770886437141646763289136421485322314347213736216759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11069217554428703946375111125154392319933151203684176259745442480985989605615075500371127757379785914263898900646480421406100850481549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-173118716965 : Int) * (12090808491847940545264485516977326990908686557382169671875127722571449124514654693088477568724564726663243679794219233684 : Int) * (11069217554428703946375111125154392319933151203684176259745442480985989605615075500371127757379785914263898900646480421406100850481549 : Int) = (-2093145253178242129073790239279939573661376036287344062762957157027071742976749548807493089922779256958036671471120528959299590249060 : Int) * 926392910811 * 11948728693031863743782613393432267155260916818510164029573261147909772770886437141646763289136421485322314347213736216759 := rfl
  have hBridge22 : (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogH0) = N3.frac (-2093145253178242129073790239279939573661376036287344062762957157027071742976749548807493089922779256958036671471120528959299590249060) (11069217554428703946375111125154392319933151203684176259745442480985989605615075500371127757379785914263898900646480421406100850481549) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11069217554428703946375111125154392319933151203684176259745442480985989605615075500371127757379785914263898900646480421406100850481549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11069217554428703946375111125154392319933151203684176259745442480985989605615075500371127757379785914263898900646480421406100850481549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2093145253178242129073790239279939573661376036287344062762957157027071742976749548807493089922779256958036671471120528959299590249060 : Int) * (11069217554428703946375111125154392319933151203684176259745442480985989605615075500371127757379785914263898900646480421406100850481549 : Int) = (-4186290506356484258147580478559879147322752072574688125525914314054143485953499097614986179845558513916073342942241057918599180498120 : Int) * 1 * 11069217554428703946375111125154392319933151203684176259745442480985989605615075500371127757379785914263898900646480421406100850481549 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogH0)) = N3.frac (-4186290506356484258147580478559879147322752072574688125525914314054143485953499097614986179845558513916073342942241057918599180498120) (11069217554428703946375111125154392319933151203684176259745442480985989605615075500371127757379785914263898900646480421406100850481549) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (399523818336912696352698781064235071027716952747406716587260906461757835015135313096584728075655264656894163129235683919560507028237332564602321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (370116033007457729861359206885588335816518041115481051810964747218614239635456700940580976224895195251676754980048517599892003685727805885060183853836592331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173118716965 : Int) * (724650000785380883734641391156959885770405913915219942320133524678295157547026903059085295024809977742961744333356103141936718994140625 : Int) * (370116033007457729861359206885588335816518041115481051810964747218614239635456700940580976224895195251676754980048517599892003685727805885060183853836592331 : Int) = (125450478384651380920978955161475592354545632384251116200242821079789622058113834107926279861193601189791743738068967828384290077487370352783203125 : Int) * 926392910811 * 399523818336912696352698781064235071027716952747406716587260906461757835015135313096584728075655264656894163129235683919560507028237332564602321 := rfl
  have hBridge32 : ((-q11EdgeS001G001082P04LogY) * q11EdgeS001G001082P04LogP6) = N3.frac (125450478384651380920978955161475592354545632384251116200242821079789622058113834107926279861193601189791743738068967828384290077487370352783203125) (370116033007457729861359206885588335816518041115481051810964747218614239635456700940580976224895195251676754980048517599892003685727805885060183853836592331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (926392910811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-173118716965 : Int) * (-173118716965 : Int) * (858203825200877400677721 : Int) = (29970090163607778811225 : Int) * 926392910811 * 926392910811 := rfl
  have hBridge37 : (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogY) = N3.frac (29970090163607778811225) (858203825200877400677721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G001082P04LogY ^ 2) = (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogY) := pow_two q11EdgeS001G001082P04LogY
  have hBridge39 : (q11EdgeS001G001082P04LogY ^ 2) = N3.frac (29970090163607778811225) (858203825200877400677721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 858203825200877400677721 - (29970090163607778811225 : Int) * 1) * (858203825200877400677721 : Int) = (828233735037269621866496 : Int) * 1 * 858203825200877400677721 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G001082P04LogY ^ 2)) = N3.frac (828233735037269621866496) (858203825200877400677721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (370116033007457729861359206885588335816518041115481051810964747218614239635456700940580976224895195251676754980048517599892003685727805885060183853836592331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (858203825200877400677721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (357190885677062213506248132462527289856331876473951585026899875852212734175498133281624249886328246216917560525550806841596279790336684748082107581628153856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (828233735037269621866496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (125450478384651380920978955161475592354545632384251116200242821079789622058113834107926279861193601189791743738068967828384290077487370352783203125 : Int) * 858203825200877400677721 * (357190885677062213506248132462527289856331876473951585026899875852212734175498133281624249886328246216917560525550806841596279790336684748082107581628153856 : Int) = (125450478384651380920978955161475592354545632384251116200242821079789622058113834107926279861193601189791743738068967828384290077487370352783203125 : Int) * 370116033007457729861359206885588335816518041115481051810964747218614239635456700940580976224895195251676754980048517599892003685727805885060183853836592331 * (828233735037269621866496 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G001082P04LogY) * q11EdgeS001G001082P04LogP6) / ((1 : Rat) - (q11EdgeS001G001082P04LogY ^ 2))) = N3.frac (125450478384651380920978955161475592354545632384251116200242821079789622058113834107926279861193601189791743738068967828384290077487370352783203125) (357190885677062213506248132462527289856331876473951585026899875852212734175498133281624249886328246216917560525550806841596279790336684748082107581628153856) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (357190885677062213506248132462527289856331876473951585026899875852212734175498133281624249886328246216917560525550806841596279790336684748082107581628153856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (178595442838531106753124066231263644928165938236975792513449937926106367087749066640812124943164123108458780262775403420798139895168342374041053790814076928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (125450478384651380920978955161475592354545632384251116200242821079789622058113834107926279861193601189791743738068967828384290077487370352783203125 : Int) * (178595442838531106753124066231263644928165938236975792513449937926106367087749066640812124943164123108458780262775403420798139895168342374041053790814076928 : Int) = (125450478384651380920978955161475592354545632384251116200242821079789622058113834107926279861193601189791743738068967828384290077487370352783203125 : Int) * 1 * 357190885677062213506248132462527289856331876473951585026899875852212734175498133281624249886328246216917560525550806841596279790336684748082107581628153856 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G001082P04LogY) * q11EdgeS001G001082P04LogP6) / ((1 : Rat) - (q11EdgeS001G001082P04LogY ^ 2)))) = N3.frac (125450478384651380920978955161475592354545632384251116200242821079789622058113834107926279861193601189791743738068967828384290077487370352783203125) (178595442838531106753124066231263644928165938236975792513449937926106367087749066640812124943164123108458780262775403420798139895168342374041053790814076928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G001082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G001082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G001082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G001082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((753274193847 : Int) * 549755813888 - (376637096923 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G001082P04LogUp - q11EdgeS001G001082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753274193846 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (376637096923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (753274193846 : Int) = (1 : Int) * 1099511627776 * (376637096923 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G001082P04LogUp - q11EdgeS001G001082P04LogDown) / q11EdgeS001G001082P04LogDown) = N3.frac (1) (753274193846) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11069217554428703946375111125154392319933151203684176259745442480985989605615075500371127757379785914263898900646480421406100850481549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (178595442838531106753124066231263644928165938236975792513449937926106367087749066640812124943164123108458780262775403420798139895168342374041053790814076928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13751849098566895219990553099807300659468777244247136023535645220310190265756678131342533620623637479351326080233706063401456771927962362801161141892683923456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4186290506356484258147580478559879147322752072574688125525914314054143485953499097614986179845558513916073342942241057918599180498120 : Int) * 178595442838531106753124066231263644928165938236975792513449937926106367087749066640812124943164123108458780262775403420798139895168342374041053790814076928 - (125450478384651380920978955161475592354545632384251116200242821079789622058113834107926279861193601189791743738068967828384290077487370352783203125 : Int) * 11069217554428703946375111125154392319933151203684176259745442480985989605615075500371127757379785914263898900646480421406100850481549) * (13751849098566895219990553099807300659468777244247136023535645220310190265756678131342533620623637479351326080233706063401456771927962362801161141892683923456 : Int) = (-5200840542705727329802380829055725743813384734586415976674648975611078921808044115387596893365700065419660947510095092897542965361453990129292575840435121905 : Int) * 11069217554428703946375111125154392319933151203684176259745442480985989605615075500371127757379785914263898900646480421406100850481549 * 178595442838531106753124066231263644928165938236975792513449937926106367087749066640812124943164123108458780262775403420798139895168342374041053790814076928 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082P04LogY) * q11EdgeS001G001082P04LogP6) / ((1 : Rat) - (q11EdgeS001G001082P04LogY ^ 2))))) = N3.frac (-5200840542705727329802380829055725743813384734586415976674648975611078921808044115387596893365700065419660947510095092897542965361453990129292575840435121905) (13751849098566895219990553099807300659468777244247136023535645220310190265756678131342533620623637479351326080233706063401456771927962362801161141892683923456) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G001082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13751849098566895219990553099807300659468777244247136023535645220310190265756678131342533620623637479351326080233706063401456771927962362801161141892683923456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6557392644198844537730480718520784692510975477336471568839857683329672940138186517401949701606577624965346374623158485127190004314404660606937952944128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5200840542705727329802380829055725743813384734586415976674648975611078921808044115387596893365700065419660947510095092897542965361453990129292575840435121905 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 13751849098566895219990553099807300659468777244247136023535645220310190265756678131342533620623637479351326080233706063401456771927962362801161141892683923456) * (6557392644198844537730480718520784692510975477336471568839857683329672940138186517401949701606577624965346374623158485127190004314404660606937952944128000000000000000000000 : Int) = (6610522421650510021918939369654135382561491325804384416898186483428670410427090240756237928768431168801953705691161902229856296555520068648212760144522428194368548019553627 : Int) * 13751849098566895219990553099807300659468777244247136023535645220310190265756678131342533620623637479351326080233706063401456771927962362801161141892683923456 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082P04LogY) * q11EdgeS001G001082P04LogP6) / ((1 : Rat) - (q11EdgeS001G001082P04LogY ^ 2))))) + ((q11EdgeS001G001082P04LogK : Rat) * L2.lo)) = N3.frac (6610522421650510021918939369654135382561491325804384416898186483428670410427090240756237928768431168801953705691161902229856296555520068648212760144522428194368548019553627) (6557392644198844537730480718520784692510975477336471568839857683329672940138186517401949701606577624965346374623158485127190004314404660606937952944128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11069217554428703946375111125154392319933151203684176259745442480985989605615075500371127757379785914263898900646480421406100850481549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (178595442838531106753124066231263644928165938236975792513449937926106367087749066640812124943164123108458780262775403420798139895168342374041053790814076928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13751849098566895219990553099807300659468777244247136023535645220310190265756678131342533620623637479351326080233706063401456771927962362801161141892683923456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4186290506356484258147580478559879147322752072574688125525914314054143485953499097614986179845558513916073342942241057918599180498120 : Int) * 178595442838531106753124066231263644928165938236975792513449937926106367087749066640812124943164123108458780262775403420798139895168342374041053790814076928 + (125450478384651380920978955161475592354545632384251116200242821079789622058113834107926279861193601189791743738068967828384290077487370352783203125 : Int) * 11069217554428703946375111125154392319933151203684176259745442480985989605615075500371127757379785914263898900646480421406100850481549) * (13751849098566895219990553099807300659468777244247136023535645220310190265756678131342533620623637479351326080233706063401456771927962362801161141892683923456 : Int) = (-5200840523386353658566068167224966648946143511986388589499977080773684475520442318438066440745052966795846364282166557234921919790273318196237541511821840655 : Int) * 11069217554428703946375111125154392319933151203684176259745442480985989605615075500371127757379785914263898900646480421406100850481549 * 178595442838531106753124066231263644928165938236975792513449937926106367087749066640812124943164123108458780262775403420798139895168342374041053790814076928 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P04LogY) * q11EdgeS001G001082P04LogP6) / ((1 : Rat) - (q11EdgeS001G001082P04LogY ^ 2))))) = N3.frac (-5200840523386353658566068167224966648946143511986388589499977080773684475520442318438066440745052966795846364282166557234921919790273318196237541511821840655) (13751849098566895219990553099807300659468777244247136023535645220310190265756678131342533620623637479351326080233706063401456771927962362801161141892683923456) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13751849098566895219990553099807300659468777244247136023535645220310190265756678131342533620623637479351326080233706063401456771927962362801161141892683923456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753274193846 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13751849098566895219990553099807300659468777244247136023535645220310190265756678131342533620623637479351326080233706063401456771927962362801161141892683923456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5200840523386353658566068167224966648946143511986388589499977080773684475520442318438066440745052966795846364282166557234921919790273318196237541511821840655 : Int) * 753274193846 + (1 : Int) * 13751849098566895219990553099807300659468777244247136023535645220310190265756678131342533620623637479351326080233706063401456771927962362801161141892683923456) * (13751849098566895219990553099807300659468777244247136023535645220310190265756678131342533620623637479351326080233706063401456771927962362801161141892683923456 : Int) = (-5200840523368097558448853299994241308774276422847879871422775197222334865251942890396986368845405672236902107071320513449298756909975013624962262610155983119 : Int) * 13751849098566895219990553099807300659468777244247136023535645220310190265756678131342533620623637479351326080233706063401456771927962362801161141892683923456 * 753274193846 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P04LogY) * q11EdgeS001G001082P04LogP6) / ((1 : Rat) - (q11EdgeS001G001082P04LogY ^ 2))))) + ((q11EdgeS001G001082P04LogUp - q11EdgeS001G001082P04LogDown) / q11EdgeS001G001082P04LogDown)) = N3.frac (-5200840523368097558448853299994241308774276422847879871422775197222334865251942890396986368845405672236902107071320513449298756909975013624962262610155983119) (13751849098566895219990553099807300659468777244247136023535645220310190265756678131342533620623637479351326080233706063401456771927962362801161141892683923456) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G001082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13751849098566895219990553099807300659468777244247136023535645220310190265756678131342533620623637479351326080233706063401456771927962362801161141892683923456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6557392644198844537730480718520784692510975477336471568839857683329672940138186517401949701606577624965346374623158485127190004314404660606937952944128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5200840523368097558448853299994241308774276422847879871422775197222334865251942890396986368845405672236902107071320513449298756909975013624962262610155983119 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 13751849098566895219990553099807300659468777244247136023535645220310190265756678131342533620623637479351326080233706063401456771927962362801161141892683923456) * (6557392644198844537730480718520784692510975477336471568839857683329672940138186517401949701606577624965346374623158485127190004314404660606937952944128000000000000000000000 : Int) = (6610522430871410448488416082481158996242850339332326457613790947424240749917586168295696635172071796398543703783823690410659052203153806513247448509569436475886684179348133 : Int) * 13751849098566895219990553099807300659468777244247136023535645220310190265756678131342533620623637479351326080233706063401456771927962362801161141892683923456 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P04LogY) * q11EdgeS001G001082P04LogP6) / ((1 : Rat) - (q11EdgeS001G001082P04LogY ^ 2))))) + ((q11EdgeS001G001082P04LogUp - q11EdgeS001G001082P04LogDown) / q11EdgeS001G001082P04LogDown)) + ((q11EdgeS001G001082P04LogK : Rat) * L2.hi)) = N3.frac (6610522430871410448488416082481158996242850339332326457613790947424240749917586168295696635172071796398543703783823690410659052203153806513247448509569436475886684179348133) (6557392644198844537730480718520784692510975477336471568839857683329672940138186517401949701606577624965346374623158485127190004314404660606937952944128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6557392644198844537730480718520784692510975477336471568839857683329672940138186517401949701606577624965346374623158485127190004314404660606937952944128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1108420169822 : Int) * 6557392644198844537730480718520784692510975477336471568839857683329672940138186517401949701606577624965346374623158485127190004314404660606937952944128000000000000000000000 ≤ (6610522421650510021918939369654135382561491325804384416898186483428670410427090240756237928768431168801953705691161902229856296555520068648212760144522428194368548019553627 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6280813133297940963365023100348321861113734213623804378471073836409254215355055797463496074935691288631298918805654880489526046861236425930309396425022749437029499694743552 rfl
  have hInt115 : (6610522421650510021918939369654135382561491325804384416898186483428670410427090240756237928768431168801953705691161902229856296555520068648212760144522428194368548019553627 : Int) * 1099511627776 < ((1108420169822 : Int)+1) * 6557392644198844537730480718520784692510975477336471568839857683329672940138186517401949701606577624965346374623158485127190004314404660606937952944128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276579510900903574365457618172462831397241263712667190368783846920418724783130719938453626670886336334047455817503604637663957453168234676628556519105250562970500305256447 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082P04LogY) * q11EdgeS001G001082P04LogP6) / ((1 : Rat) - (q11EdgeS001G001082P04LogY ^ 2))))) + ((q11EdgeS001G001082P04LogK : Rat) * L2.lo))) = N3.frac (1108420169822) 1099511627776 := root129_rdn_cert (1108420169822 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6557392644198844537730480718520784692510975477336471568839857683329672940138186517401949701606577624965346374623158485127190004314404660606937952944128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1108420171370 : Int)-1) * 6557392644198844537730480718520784692510975477336471568839857683329672940138186517401949701606577624965346374623158485127190004314404660606937952944128000000000000000000000 < (6610522430871410448488416082481158996242850339332326457613790947424240749917586168295696635172071796398543703783823690410659052203153806513247448509569436475886684179348133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481630135503541171277783748675235298591828420699819474752766552105327591989702124449489030813000936983755380088834045242737575116803665955020370229965094958292437416542207 rfl
  have hInt119 : (6610522430871410448488416082481158996242850339332326457613790947424240749917586168295696635172071796398543703783823690410659052203153806513247448509569436475886684179348133 : Int) * 1099511627776 ≤ (1108420171370 : Int) * 6557392644198844537730480718520784692510975477336471568839857683329672940138186517401949701606577624965346374623158485127190004314404660606937952944128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6075762508695303366452696969845549393919147056636652094087091131224345348148484392952460670793576687981590994534324439884452429197600994651917582714162905041707562583457792 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P04LogY) * q11EdgeS001G001082P04LogP6) / ((1 : Rat) - (q11EdgeS001G001082P04LogY ^ 2))))) + ((q11EdgeS001G001082P04LogUp - q11EdgeS001G001082P04LogDown) / q11EdgeS001G001082P04LogDown)) + ((q11EdgeS001G001082P04LogK : Rat) * L2.hi))) = N3.frac (1108420171370) 1099511627776 := root129_rup_cert (1108420171370 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G001082P04LogPositive.lo = N3.frac (554210084911) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G001082P04LogPositive.hi = N3.frac (554210085685) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1108420169822 : Int) * 549755813888 = (554210084911 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082P04LogY) * q11EdgeS001G001082P04LogP6) / ((1 : Rat) - (q11EdgeS001G001082P04LogY ^ 2))))) + ((q11EdgeS001G001082P04LogK : Rat) * L2.lo))) = q11EdgeS001G001082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1108420171370 : Int) * 549755813888 = (554210085685 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G001082P04LogY * q11EdgeS001G001082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P04LogY) * q11EdgeS001G001082P04LogP6) / ((1 : Rat) - (q11EdgeS001G001082P04LogY ^ 2))))) + ((q11EdgeS001G001082P04LogUp - q11EdgeS001G001082P04LogDown) / q11EdgeS001G001082P04LogDown)) + ((q11EdgeS001G001082P04LogK : Rat) * L2.hi))) = q11EdgeS001G001082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G001082P04LogValue : QI := ⟨((554210084911 : Rat) / 549755813888), ((554210085685 : Rat) / 549755813888)⟩
theorem q11EdgeS001G001082P04LogValue_exact : logI q11EdgeS001G001082P04LogArgument = q11EdgeS001G001082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G001082P04LogArgument q11EdgeS001G001082P04LogK q11EdgeS001G001082P04LogPositive q11EdgeS001G001082P04LogValue q11EdgeS001G001082P04LogK_exact q11EdgeS001G001082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P04LogArgument = N3.frac (109838200617203213523031892132360626607081) (40081148318636128665559733340702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40081148318636128665559733340702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40081148318636128665559733340702024999999 rfl
  have hInt7 : (0 : Int) * 40081148318636128665559733340702025000000 < (109838200617203213523031892132360626607081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109838200617203213523031892132360626607080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G001082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082P04LogPositive.lo = N3.frac (554210084911) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G001082P04LogPositive.hi = N3.frac (554210085685) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G001082P04LogValue.lo = N3.frac (554210084911) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G001082P04LogValue.hi = N3.frac (554210085685) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (554210084911 : Int) * 549755813888 = (554210084911 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G001082P04LogPositive.lo = q11EdgeS001G001082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (554210085685 : Int) * 549755813888 = (554210085685 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G001082P04LogPositive.hi = q11EdgeS001G001082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G001082P04AtanMagnitude : Rat := ((331097468237914530259 : Rat) / 14583111590000000000)
def q11EdgeS001G001082P04AtanReduced : Rat := ((14583111590000000000 : Rat) / 331097468237914530259)
def q11EdgeS001G001082P04AtanRatio : Rat := ((14583111590000000000 : Rat) / 331097468237914530259)
def q11EdgeS001G001082P04AtanDown : Rat := ((12106933985 : Rat) / 274877906944)
def q11EdgeS001G001082P04AtanUp : Rat := ((48427735941 : Rat) / 1099511627776)
def q11EdgeS001G001082P04AtanIndex : Nat := 0
theorem q11EdgeS001G001082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G001082P04AtanArgument = q11EdgeS001G001082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G001082P04AtanArgument = N3.frac (331097468237914530259) (14583111590000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt5 : (0 : Int) * 14583111590000000000 ≤ (331097468237914530259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 331097468237914530259 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G001082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G001082P04AtanMagnitude = N3.frac (331097468237914530259) (14583111590000000000) := rfl
  have hInt8 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (331097468237914530259 : Int) * 14583111590000000000 = (331097468237914530259 : Int) * 14583111590000000000 := rfl
  have hBridge11 : q11EdgeS001G001082P04AtanArgument = q11EdgeS001G001082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G001082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G001082P04AtanMagnitude = q11EdgeS001G001082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G001082P04AtanMagnitude = N3.frac (331097468237914530259) (14583111590000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt5 : (1 : Int) * 14583111590000000000 < (331097468237914530259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316514356647914530258 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G001082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (331097468237914530259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (331097468237914530259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 14583111590000000000 * (331097468237914530259 : Int) = (14583111590000000000 : Int) * 1 * (331097468237914530259 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G001082P04AtanMagnitude) = N3.frac (14583111590000000000) (331097468237914530259) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G001082P04AtanReduced = N3.frac (14583111590000000000) (331097468237914530259) := rfl
  have hInt14 : (331097468237914530259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (331097468237914530259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14583111590000000000 : Int) * 331097468237914530259 = (14583111590000000000 : Int) * 331097468237914530259 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G001082P04AtanMagnitude) = q11EdgeS001G001082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G001082P04AtanIndex_exact : atIdx q11EdgeS001G001082P04AtanReduced = q11EdgeS001G001082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G001082P04AtanReduced = N3.frac (14583111590000000000) (331097468237914530259) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (331097468237914530259 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331097468237914530258 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (14583111590000000000 : Int) * 8 < (1 : Int) * 331097468237914530259 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214432575517914530258 rfl
  have hBridge13 : q11EdgeS001G001082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G001082P04AtanIndex]
theorem q11EdgeS001G001082P04AtanRatio_exact : (q11EdgeS001G001082P04AtanReduced - (q11EdgeS001G001082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G001082P04AtanReduced * ((q11EdgeS001G001082P04AtanIndex : Rat) / 4)) = q11EdgeS001G001082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G001082P04AtanReduced = N3.frac (14583111590000000000) (331097468237914530259) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G001082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G001082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G001082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G001082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (331097468237914530259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (331097468237914530259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14583111590000000000 : Int) * 1 - (0 : Int) * 331097468237914530259) * (331097468237914530259 : Int) = (14583111590000000000 : Int) * 331097468237914530259 * 1 := rfl
  have hBridge16 : (q11EdgeS001G001082P04AtanReduced - ((q11EdgeS001G001082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (14583111590000000000) (331097468237914530259) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (331097468237914530259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14583111590000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 331097468237914530259 * 1 := rfl
  have hBridge22 : (q11EdgeS001G001082P04AtanReduced * ((q11EdgeS001G001082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G001082P04AtanReduced * ((q11EdgeS001G001082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (331097468237914530259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (331097468237914530259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (14583111590000000000 : Int) * 1 * (331097468237914530259 : Int) = (14583111590000000000 : Int) * 331097468237914530259 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082P04AtanReduced - ((q11EdgeS001G001082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082P04AtanReduced * ((q11EdgeS001G001082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14583111590000000000) (331097468237914530259) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G001082P04AtanRatio = N3.frac (14583111590000000000) (331097468237914530259) := rfl
  have hInt35 : (331097468237914530259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (331097468237914530259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (14583111590000000000 : Int) * 331097468237914530259 = (14583111590000000000 : Int) * 331097468237914530259 := rfl
  have hBridge38 : ((q11EdgeS001G001082P04AtanReduced - ((q11EdgeS001G001082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082P04AtanReduced * ((q11EdgeS001G001082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G001082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G001082P04AtanDown_exact : rdn q11EdgeS001G001082P04AtanRatio = q11EdgeS001G001082P04AtanDown := by
  have hBridge1 : q11EdgeS001G001082P04AtanRatio = N3.frac (14583111590000000000) (331097468237914530259) := rfl
  have hInt2 : 0 < (331097468237914530259 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (48427735940 : Int) * 331097468237914530259 ≤ (14583111590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131689556168008191540 rfl
  have hInt4 : (14583111590000000000 : Int) * 1099511627776 < ((48427735940 : Int)+1) * 331097468237914530259 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199407912069906338718 rfl
  have hBridge5 : (rdn q11EdgeS001G001082P04AtanRatio) = N3.frac (48427735940) 1099511627776 := root129_rdn_cert (48427735940 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082P04AtanDown = N3.frac (12106933985) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48427735940 : Int) * 274877906944 = (12106933985 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G001082P04AtanRatio) = q11EdgeS001G001082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G001082P04AtanUp_exact : rup q11EdgeS001G001082P04AtanRatio = q11EdgeS001G001082P04AtanUp := by
  have hBridge1 : q11EdgeS001G001082P04AtanRatio = N3.frac (14583111590000000000) (331097468237914530259) := rfl
  have hInt2 : 0 < (331097468237914530259 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((48427735941 : Int)-1) * 331097468237914530259 < (14583111590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131689556168008191539 rfl
  have hInt4 : (14583111590000000000 : Int) * 1099511627776 ≤ (48427735941 : Int) * 331097468237914530259 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199407912069906338719 rfl
  have hBridge5 : (rup q11EdgeS001G001082P04AtanRatio) = N3.frac (48427735941) 1099511627776 := root129_rup_cert (48427735941 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082P04AtanUp = N3.frac (48427735941) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48427735941 : Int) * 1099511627776 = (48427735941 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G001082P04AtanRatio) = q11EdgeS001G001082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G001082P04AtanH0 : Rat := ((1705497108342909691149048265190530468537730369337668159292705497534821724931868291468590307509351113858439472186148993 : Rat) / (693 * 2 ^ 380))
def q11EdgeS001G001082P04AtanH1 : Rat := ((7520133734647955068876935237101284933779400005596070103351899249614846968683412393230007867711 : Rat) / (693 * 2 ^ 304))
def q11EdgeS001G001082P04AtanH2 : Rat := ((298518290909229454875161184988839452863034726947072101219021416754768133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G001082P04AtanH3 : Rat := ((564338656458129500952045861690594297132380761279 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G001082P04AtanH4 : Rat := ((829817300330403225788471 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G001082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082P04AtanP1 : Rat := ((146577850517147980225 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G001082P04AtanP2 : Rat := ((21485066262227378413888065950796991050625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G001082P04AtanP3 : Rat := ((3149234830935783961555301804165006130356111807088119473890625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G001082P04AtanP4 : Rat := ((461608072292301133221918816950901021488650015980997594045914772172276341312890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G001082P04AtanP5 : Rat := ((67661519017969753901751749926400590177690075001704946716909866329681406056893430748170361475087890625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G001082P04AtanP6 : Rat := ((9917680020379135791046366448380687310774286774729053567289683476433273910565889868251222168228424619897510541074462890625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G001082P04AtanH6_exact : hsum (-q11EdgeS001G001082P04AtanDown ^ 2) 6 0 = q11EdgeS001G001082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G001082P04AtanDown = N3.frac (12106933985) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12106933985 : Int) * (12106933985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (146577850517147980225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanDown) = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P04AtanDown ^ 2) = (q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanDown) := pow_two q11EdgeS001G001082P04AtanDown
  have hBridge8 : (q11EdgeS001G001082P04AtanDown ^ 2) = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P04AtanDown ^ 2)) = N3.frac (-146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G001082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G001082P04AtanH5_exact : hsum (-q11EdgeS001G001082P04AtanDown ^ 2) 5 1 = q11EdgeS001G001082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G001082P04AtanDown = N3.frac (12106933985) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12106933985 : Int) * (12106933985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (146577850517147980225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanDown) = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P04AtanDown ^ 2) = (q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanDown) := pow_two q11EdgeS001G001082P04AtanDown
  have hBridge8 : (q11EdgeS001G001082P04AtanDown ^ 2) = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P04AtanDown ^ 2)) = N3.frac (-146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-146577850517147980225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P04AtanDown ^ 2)) * q11EdgeS001G001082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082P04AtanDown ^ 2)) * q11EdgeS001G001082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082P04AtanDown ^ 2)) * q11EdgeS001G001082P04AtanH6)) = q11EdgeS001G001082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P04AtanDown ^ 2) 5 0 q11EdgeS001G001082P04AtanH6 q11EdgeS001G001082P04AtanH5 q11EdgeS001G001082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_60e7ed7cccecfbb1 : q11EdgeS001G001082P04AtanH4 = N3.frac (829817300330403225788471) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G001082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P04AtanH4_exact : hsum (-q11EdgeS001G001082P04AtanDown ^ 2) 4 2 = q11EdgeS001G001082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G001082P04AtanDown = N3.frac (12106933985) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12106933985 : Int) * (12106933985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (146577850517147980225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanDown) = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P04AtanDown ^ 2) = (q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanDown) := pow_two q11EdgeS001G001082P04AtanDown
  have hBridge8 : (q11EdgeS001G001082P04AtanDown ^ 2) = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P04AtanDown ^ 2)) = N3.frac (-146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P04AtanH4 = N3.frac (829817300330403225788471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_60e7ed7cccecfbb1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-146577850517147980225 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-146577850517147980225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P04AtanDown ^ 2)) * q11EdgeS001G001082P04AtanH5) = N3.frac (-146577850517147980225) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-146577850517147980225 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829817300330403225788471 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082P04AtanDown ^ 2)) * q11EdgeS001G001082P04AtanH5)) = N3.frac (829817300330403225788471) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829817300330403225788471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829817300330403225788471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082P04AtanDown ^ 2)) * q11EdgeS001G001082P04AtanH5)) = q11EdgeS001G001082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P04AtanDown ^ 2) 4 1 q11EdgeS001G001082P04AtanH5 q11EdgeS001G001082P04AtanH4 q11EdgeS001G001082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_73359f55da9f0bc8 : q11EdgeS001G001082P04AtanH3 = N3.frac (564338656458129500952045861690594297132380761279) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G001082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P04AtanH3_exact : hsum (-q11EdgeS001G001082P04AtanDown ^ 2) 3 3 = q11EdgeS001G001082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G001082P04AtanDown = N3.frac (12106933985) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12106933985 : Int) * (12106933985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (146577850517147980225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanDown) = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P04AtanDown ^ 2) = (q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanDown) := pow_two q11EdgeS001G001082P04AtanDown
  have hBridge8 : (q11EdgeS001G001082P04AtanDown ^ 2) = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P04AtanDown ^ 2)) = N3.frac (-146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P04AtanH3 = N3.frac (564338656458129500952045861690594297132380761279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_73359f55da9f0bc8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P04AtanH4 = N3.frac (829817300330403225788471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_60e7ed7cccecfbb1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-146577850517147980225 : Int) * (829817300330403225788471 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-121632836204373135290768887343682410740985975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P04AtanDown ^ 2)) * q11EdgeS001G001082P04AtanH4) = N3.frac (-121632836204373135290768887343682410740985975) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-121632836204373135290768887343682410740985975 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564338656458129500952045861690594297132380761279 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082P04AtanDown ^ 2)) * q11EdgeS001G001082P04AtanH4)) = N3.frac (564338656458129500952045861690594297132380761279) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564338656458129500952045861690594297132380761279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564338656458129500952045861690594297132380761279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082P04AtanDown ^ 2)) * q11EdgeS001G001082P04AtanH4)) = q11EdgeS001G001082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P04AtanDown ^ 2) 3 2 q11EdgeS001G001082P04AtanH4 q11EdgeS001G001082P04AtanH3 q11EdgeS001G001082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cfe7b2c1b6b0831a : q11EdgeS001G001082P04AtanH2 = N3.frac (298518290909229454875161184988839452863034726947072101219021416754768133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G001082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P04AtanH2_exact : hsum (-q11EdgeS001G001082P04AtanDown ^ 2) 2 4 = q11EdgeS001G001082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G001082P04AtanDown = N3.frac (12106933985) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12106933985 : Int) * (12106933985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (146577850517147980225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanDown) = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P04AtanDown ^ 2) = (q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanDown) := pow_two q11EdgeS001G001082P04AtanDown
  have hBridge8 : (q11EdgeS001G001082P04AtanDown ^ 2) = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P04AtanDown ^ 2)) = N3.frac (-146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P04AtanH2 = N3.frac (298518290909229454875161184988839452863034726947072101219021416754768133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_cfe7b2c1b6b0831a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P04AtanH3 = N3.frac (564338656458129500952045861690594297132380761279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_73359f55da9f0bc8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-146577850517147980225 : Int) * (564338656458129500952045861690594297132380761279 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-82719547227367833621335659206842409250786082011553290291082737707775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P04AtanDown ^ 2)) * q11EdgeS001G001082P04AtanH3) = N3.frac (-82719547227367833621335659206842409250786082011553290291082737707775) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-82719547227367833621335659206842409250786082011553290291082737707775 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298518290909229454875161184988839452863034726947072101219021416754768133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082P04AtanDown ^ 2)) * q11EdgeS001G001082P04AtanH3)) = N3.frac (298518290909229454875161184988839452863034726947072101219021416754768133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298518290909229454875161184988839452863034726947072101219021416754768133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298518290909229454875161184988839452863034726947072101219021416754768133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082P04AtanDown ^ 2)) * q11EdgeS001G001082P04AtanH3)) = q11EdgeS001G001082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P04AtanDown ^ 2) 2 3 q11EdgeS001G001082P04AtanH3 q11EdgeS001G001082P04AtanH2 q11EdgeS001G001082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d558dd6a85e25a32 : q11EdgeS001G001082P04AtanH1 = N3.frac (7520133734647955068876935237101284933779400005596070103351899249614846968683412393230007867711) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G001082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P04AtanH1_exact : hsum (-q11EdgeS001G001082P04AtanDown ^ 2) 1 5 = q11EdgeS001G001082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G001082P04AtanDown = N3.frac (12106933985) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12106933985 : Int) * (12106933985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (146577850517147980225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanDown) = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P04AtanDown ^ 2) = (q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanDown) := pow_two q11EdgeS001G001082P04AtanDown
  have hBridge8 : (q11EdgeS001G001082P04AtanDown ^ 2) = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P04AtanDown ^ 2)) = N3.frac (-146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P04AtanH1 = N3.frac (7520133734647955068876935237101284933779400005596070103351899249614846968683412393230007867711) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d558dd6a85e25a32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P04AtanH2 = N3.frac (298518290909229454875161184988839452863034726947072101219021416754768133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_cfe7b2c1b6b0831a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-146577850517147980225 : Int) * (298518290909229454875161184988839452863034726947072101219021416754768133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-8751233884305505971240027259776749466827177393230278999275851198946315241880072823828833985 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P04AtanDown ^ 2)) * q11EdgeS001G001082P04AtanH2) = N3.frac (-8751233884305505971240027259776749466827177393230278999275851198946315241880072823828833985) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-8751233884305505971240027259776749466827177393230278999275851198946315241880072823828833985 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7520133734647955068876935237101284933779400005596070103351899249614846968683412393230007867711 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082P04AtanDown ^ 2)) * q11EdgeS001G001082P04AtanH2)) = N3.frac (7520133734647955068876935237101284933779400005596070103351899249614846968683412393230007867711) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7520133734647955068876935237101284933779400005596070103351899249614846968683412393230007867711 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7520133734647955068876935237101284933779400005596070103351899249614846968683412393230007867711 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082P04AtanDown ^ 2)) * q11EdgeS001G001082P04AtanH2)) = q11EdgeS001G001082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P04AtanDown ^ 2) 1 4 q11EdgeS001G001082P04AtanH2 q11EdgeS001G001082P04AtanH1 q11EdgeS001G001082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_af8beb18d64d0f2d : q11EdgeS001G001082P04AtanH0 = N3.frac (1705497108342909691149048265190530468537730369337668159292705497534821724931868291468590307509351113858439472186148993) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G001082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P04AtanH0_exact : hsum (-q11EdgeS001G001082P04AtanDown ^ 2) 0 6 = q11EdgeS001G001082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G001082P04AtanDown = N3.frac (12106933985) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12106933985 : Int) * (12106933985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (146577850517147980225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanDown) = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P04AtanDown ^ 2) = (q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanDown) := pow_two q11EdgeS001G001082P04AtanDown
  have hBridge8 : (q11EdgeS001G001082P04AtanDown ^ 2) = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P04AtanDown ^ 2)) = N3.frac (-146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P04AtanH0 = N3.frac (1705497108342909691149048265190530468537730369337668159292705497534821724931868291468590307509351113858439472186148993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_af8beb18d64d0f2d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P04AtanH1 = N3.frac (7520133734647955068876935237101284933779400005596070103351899249614846968683412393230007867711) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d558dd6a85e25a32
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-146577850517147980225 : Int) * (7520133734647955068876935237101284933779400005596070103351899249614846968683412393230007867711 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-1102285038426189732787659146939804394785837814366499512804960536571099296104643138290099655351794833997602644014975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P04AtanDown ^ 2)) * q11EdgeS001G001082P04AtanH1) = N3.frac (-1102285038426189732787659146939804394785837814366499512804960536571099296104643138290099655351794833997602644014975) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-1102285038426189732787659146939804394785837814366499512804960536571099296104643138290099655351794833997602644014975 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1705497108342909691149048265190530468537730369337668159292705497534821724931868291468590307509351113858439472186148993 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082P04AtanDown ^ 2)) * q11EdgeS001G001082P04AtanH1)) = N3.frac (1705497108342909691149048265190530468537730369337668159292705497534821724931868291468590307509351113858439472186148993) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1705497108342909691149048265190530468537730369337668159292705497534821724931868291468590307509351113858439472186148993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1705497108342909691149048265190530468537730369337668159292705497534821724931868291468590307509351113858439472186148993 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082P04AtanDown ^ 2)) * q11EdgeS001G001082P04AtanH1)) = q11EdgeS001G001082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P04AtanDown ^ 2) 0 5 q11EdgeS001G001082P04AtanH1 q11EdgeS001G001082P04AtanH0 q11EdgeS001G001082P04AtanH1_exact hBridge33
theorem q11EdgeS001G001082P04AtanP0_exact : (q11EdgeS001G001082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G001082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G001082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d75ee24ca41d5ef6 : q11EdgeS001G001082P04AtanP1 = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G001082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P04AtanP1_exact : (q11EdgeS001G001082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G001082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G001082P04AtanP1 = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d75ee24ca41d5ef6
  have hBridge2 : q11EdgeS001G001082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082P04AtanDown = N3.frac (12106933985) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12106933985 : Int) * (12106933985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (146577850517147980225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanDown) = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P04AtanDown ^ 2) = (q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanDown) := pow_two q11EdgeS001G001082P04AtanDown
  have hBridge10 : (q11EdgeS001G001082P04AtanDown ^ 2) = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (146577850517147980225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (146577850517147980225 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P04AtanP0 * (q11EdgeS001G001082P04AtanDown ^ 2)) = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (146577850517147980225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (146577850517147980225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P04AtanP0 * (q11EdgeS001G001082P04AtanDown ^ 2)) = q11EdgeS001G001082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P04AtanDown ^ 2) 0 q11EdgeS001G001082P04AtanP0 q11EdgeS001G001082P04AtanP1 q11EdgeS001G001082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_91df33a5c580252b : q11EdgeS001G001082P04AtanP2 = N3.frac (21485066262227378413888065950796991050625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G001082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P04AtanP2_exact : (q11EdgeS001G001082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G001082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G001082P04AtanP2 = N3.frac (21485066262227378413888065950796991050625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_91df33a5c580252b
  have hBridge2 : q11EdgeS001G001082P04AtanP1 = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d75ee24ca41d5ef6
  have hBridge3 : q11EdgeS001G001082P04AtanDown = N3.frac (12106933985) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12106933985 : Int) * (12106933985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (146577850517147980225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanDown) = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P04AtanDown ^ 2) = (q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanDown) := pow_two q11EdgeS001G001082P04AtanDown
  have hBridge10 : (q11EdgeS001G001082P04AtanDown ^ 2) = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (146577850517147980225 : Int) * (146577850517147980225 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (21485066262227378413888065950796991050625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P04AtanP1 * (q11EdgeS001G001082P04AtanDown ^ 2)) = N3.frac (21485066262227378413888065950796991050625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21485066262227378413888065950796991050625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (21485066262227378413888065950796991050625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P04AtanP1 * (q11EdgeS001G001082P04AtanDown ^ 2)) = q11EdgeS001G001082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P04AtanDown ^ 2) 1 q11EdgeS001G001082P04AtanP1 q11EdgeS001G001082P04AtanP2 q11EdgeS001G001082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_83c973c257aa857f : q11EdgeS001G001082P04AtanP3 = N3.frac (3149234830935783961555301804165006130356111807088119473890625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G001082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P04AtanP3_exact : (q11EdgeS001G001082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G001082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G001082P04AtanP3 = N3.frac (3149234830935783961555301804165006130356111807088119473890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_83c973c257aa857f
  have hBridge2 : q11EdgeS001G001082P04AtanP2 = N3.frac (21485066262227378413888065950796991050625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_91df33a5c580252b
  have hBridge3 : q11EdgeS001G001082P04AtanDown = N3.frac (12106933985) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12106933985 : Int) * (12106933985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (146577850517147980225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanDown) = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P04AtanDown ^ 2) = (q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanDown) := pow_two q11EdgeS001G001082P04AtanDown
  have hBridge10 : (q11EdgeS001G001082P04AtanDown ^ 2) = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21485066262227378413888065950796991050625 : Int) * (146577850517147980225 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (3149234830935783961555301804165006130356111807088119473890625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P04AtanP2 * (q11EdgeS001G001082P04AtanDown ^ 2)) = N3.frac (3149234830935783961555301804165006130356111807088119473890625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3149234830935783961555301804165006130356111807088119473890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (3149234830935783961555301804165006130356111807088119473890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P04AtanP2 * (q11EdgeS001G001082P04AtanDown ^ 2)) = q11EdgeS001G001082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P04AtanDown ^ 2) 2 q11EdgeS001G001082P04AtanP2 q11EdgeS001G001082P04AtanP3 q11EdgeS001G001082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d563bbda08af7f4a : q11EdgeS001G001082P04AtanP4 = N3.frac (461608072292301133221918816950901021488650015980997594045914772172276341312890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G001082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P04AtanP4_exact : (q11EdgeS001G001082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G001082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G001082P04AtanP4 = N3.frac (461608072292301133221918816950901021488650015980997594045914772172276341312890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d563bbda08af7f4a
  have hBridge2 : q11EdgeS001G001082P04AtanP3 = N3.frac (3149234830935783961555301804165006130356111807088119473890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_83c973c257aa857f
  have hBridge3 : q11EdgeS001G001082P04AtanDown = N3.frac (12106933985) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12106933985 : Int) * (12106933985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (146577850517147980225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanDown) = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P04AtanDown ^ 2) = (q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanDown) := pow_two q11EdgeS001G001082P04AtanDown
  have hBridge10 : (q11EdgeS001G001082P04AtanDown ^ 2) = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3149234830935783961555301804165006130356111807088119473890625 : Int) * (146577850517147980225 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (461608072292301133221918816950901021488650015980997594045914772172276341312890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P04AtanP3 * (q11EdgeS001G001082P04AtanDown ^ 2)) = N3.frac (461608072292301133221918816950901021488650015980997594045914772172276341312890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (461608072292301133221918816950901021488650015980997594045914772172276341312890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (461608072292301133221918816950901021488650015980997594045914772172276341312890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P04AtanP3 * (q11EdgeS001G001082P04AtanDown ^ 2)) = q11EdgeS001G001082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P04AtanDown ^ 2) 3 q11EdgeS001G001082P04AtanP3 q11EdgeS001G001082P04AtanP4 q11EdgeS001G001082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2da2488ec91919f2 : q11EdgeS001G001082P04AtanP5 = N3.frac (67661519017969753901751749926400590177690075001704946716909866329681406056893430748170361475087890625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G001082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P04AtanP5_exact : (q11EdgeS001G001082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G001082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G001082P04AtanP5 = N3.frac (67661519017969753901751749926400590177690075001704946716909866329681406056893430748170361475087890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2da2488ec91919f2
  have hBridge2 : q11EdgeS001G001082P04AtanP4 = N3.frac (461608072292301133221918816950901021488650015980997594045914772172276341312890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d563bbda08af7f4a
  have hBridge3 : q11EdgeS001G001082P04AtanDown = N3.frac (12106933985) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12106933985 : Int) * (12106933985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (146577850517147980225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanDown) = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P04AtanDown ^ 2) = (q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanDown) := pow_two q11EdgeS001G001082P04AtanDown
  have hBridge10 : (q11EdgeS001G001082P04AtanDown ^ 2) = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (461608072292301133221918816950901021488650015980997594045914772172276341312890625 : Int) * (146577850517147980225 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (67661519017969753901751749926400590177690075001704946716909866329681406056893430748170361475087890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P04AtanP4 * (q11EdgeS001G001082P04AtanDown ^ 2)) = N3.frac (67661519017969753901751749926400590177690075001704946716909866329681406056893430748170361475087890625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67661519017969753901751749926400590177690075001704946716909866329681406056893430748170361475087890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (67661519017969753901751749926400590177690075001704946716909866329681406056893430748170361475087890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P04AtanP4 * (q11EdgeS001G001082P04AtanDown ^ 2)) = q11EdgeS001G001082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P04AtanDown ^ 2) 4 q11EdgeS001G001082P04AtanP4 q11EdgeS001G001082P04AtanP5 q11EdgeS001G001082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0fb53009aa174912 : q11EdgeS001G001082P04AtanP6 = N3.frac (9917680020379135791046366448380687310774286774729053567289683476433273910565889868251222168228424619897510541074462890625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G001082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P04AtanP6_exact : (q11EdgeS001G001082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G001082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G001082P04AtanP6 = N3.frac (9917680020379135791046366448380687310774286774729053567289683476433273910565889868251222168228424619897510541074462890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0fb53009aa174912
  have hBridge2 : q11EdgeS001G001082P04AtanP5 = N3.frac (67661519017969753901751749926400590177690075001704946716909866329681406056893430748170361475087890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2da2488ec91919f2
  have hBridge3 : q11EdgeS001G001082P04AtanDown = N3.frac (12106933985) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12106933985 : Int) * (12106933985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (146577850517147980225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanDown) = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P04AtanDown ^ 2) = (q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanDown) := pow_two q11EdgeS001G001082P04AtanDown
  have hBridge10 : (q11EdgeS001G001082P04AtanDown ^ 2) = N3.frac (146577850517147980225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67661519017969753901751749926400590177690075001704946716909866329681406056893430748170361475087890625 : Int) * (146577850517147980225 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (9917680020379135791046366448380687310774286774729053567289683476433273910565889868251222168228424619897510541074462890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P04AtanP5 * (q11EdgeS001G001082P04AtanDown ^ 2)) = N3.frac (9917680020379135791046366448380687310774286774729053567289683476433273910565889868251222168228424619897510541074462890625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9917680020379135791046366448380687310774286774729053567289683476433273910565889868251222168228424619897510541074462890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (9917680020379135791046366448380687310774286774729053567289683476433273910565889868251222168228424619897510541074462890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P04AtanP5 * (q11EdgeS001G001082P04AtanDown ^ 2)) = q11EdgeS001G001082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P04AtanDown ^ 2) 5 q11EdgeS001G001082P04AtanP5 q11EdgeS001G001082P04AtanP6 q11EdgeS001G001082P04AtanP5_exact hBridge19
def q11EdgeS001G001082P04AtanSeries : QI := ⟨((20281878864824396928743146845028750507848133738059470140525143141103520807941869917059886282783023414764920536987768412582332915529576735113992116753515 : Rat) / (9009 * 2 ^ 494)), ((20281878865243474859463369128996058678964037993683108770478250573933441172801711359165166186627360708010540820790330989515945778407174697557614682057621 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS001G001082P04AtanShifted : QI := ⟨((20281878864824396928743146845028750507848133738059470140525143141103520807941869917059886282783023414764920536987768412582332915529576735113992116753515 : Rat) / (9009 * 2 ^ 494)), ((20281878865243474859463369128996058678964037993683108770478250573933441172801711359165166186627360708010540820790330989515945778407174697557614682057621 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS001G001082P04AtanPositive : QI := ⟨((67092039748348908825129690217189564046867440933388671509124273980578026284739514854894043891810809996218501090206392117576953621359772995368421382167253113220587133563 : Rat) / (859165191650390625 * 2 ^ 494)), ((67092039748388875211259463038417158412771417496385643229772976239440767213856277600230678200961216941107981859054132347068266294914628897853973865220121049608375166341 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G001082P04AtanValue : QI := ⟨((1678712369499 : Rat) / 1099511627776), ((1678712369501 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b0aa4bbbbf8c5667 : q11EdgeS001G001082P04AtanSeries.lo = N3.frac (20281878864824396928743146845028750507848133738059470140525143141103520807941869917059886282783023414764920536987768412582332915529576735113992116753515) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G001082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_52c690458dc537d2 : q11EdgeS001G001082P04AtanSeries.hi = N3.frac (20281878865243474859463369128996058678964037993683108770478250573933441172801711359165166186627360708010540820790330989515945778407174697557614682057621) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G001082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P04AtanSeries_exact : atser q11EdgeS001G001082P04AtanRatio = q11EdgeS001G001082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G001082P04AtanRatio q11EdgeS001G001082P04AtanDown q11EdgeS001G001082P04AtanUp q11EdgeS001G001082P04AtanH0 q11EdgeS001G001082P04AtanP6 q11EdgeS001G001082P04AtanSeries
    q11EdgeS001G001082P04AtanDown_exact q11EdgeS001G001082P04AtanUp_exact q11EdgeS001G001082P04AtanH0_exact q11EdgeS001G001082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P04AtanDown = N3.frac (12106933985) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G001082P04AtanUp = N3.frac (48427735941) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G001082P04AtanH0 = N3.frac (1705497108342909691149048265190530468537730369337668159292705497534821724931868291468590307509351113858439472186148993) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_af8beb18d64d0f2d
  have hBridge7 : q11EdgeS001G001082P04AtanP6 = N3.frac (9917680020379135791046366448380687310774286774729053567289683476433273910565889868251222168228424619897510541074462890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0fb53009aa174912
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (12106933985 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12106933985 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G001082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (12106933985 : Int) * (1705497108342909691149048265190530468537730369337668159292705497534821724931868291468590307509351113858439472186148993 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (20648340902316000373558266142240525829717421063300816578393249750700666862493958027524961554026563705670345324875949489625227105 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanH0) = N3.frac (20648340902316000373558266142240525829717421063300816578393249750700666862493958027524961554026563705670345324875949489625227105) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12106933985 : Int) * (9917680020379135791046366448380687310774286774729053567289683476433273910565889868251222168228424619897510541074462890625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (120072697291083651693549112664663891420471469217103217800704953220722950492644022627697894186310101273647877586630153186129150390625 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanP6) = N3.frac (120072697291083651693549112664663891420471469217103217800704953220722950492644022627697894186310101273647877586630153186129150390625) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (120072697291083651693549112664663891420471469217103217800704953220722950492644022627697894186310101273647877586630153186129150390625 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (120072697291083651693549112664663891420471469217103217800704953220722950492644022627697894186310101273647877586630153186129150390625 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanP6) / (13 : Rat)) = N3.frac (120072697291083651693549112664663891420471469217103217800704953220722950492644022627697894186310101273647877586630153186129150390625) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((20648340902316000373558266142240525829717421063300816578393249750700666862493958027524961554026563705670345324875949489625227105 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (120072697291083651693549112664663891420471469217103217800704953220722950492644022627697894186310101273647877586630153186129150390625 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (20281878864824396928743146845028750507848133738059470140525143141103520807941869917059886282783023414764920536987768412582332915529576735113992116753515 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanH0) - ((q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanP6) / (13 : Rat))) = N3.frac (20281878864824396928743146845028750507848133738059470140525143141103520807941869917059886282783023414764920536987768412582332915529576735113992116753515) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((20648340902316000373558266142240525829717421063300816578393249750700666862493958027524961554026563705670345324875949489625227105 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (120072697291083651693549112664663891420471469217103217800704953220722950492644022627697894186310101273647877586630153186129150390625 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (20281878864824397095163905290470691755107203891283623649298599476008580679718935080981895665587638776754201879213568777858291250598969051088994558159765 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanH0) + ((q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanP6) / (13 : Rat))) = N3.frac (20281878864824397095163905290470691755107203891283623649298599476008580679718935080981895665587638776754201879213568777858291250598969051088994558159765) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((48427735941 : Int) * 274877906944 - (12106933985 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G001082P04AtanUp - q11EdgeS001G001082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((20281878864824397095163905290470691755107203891283623649298599476008580679718935080981895665587638776754201879213568777858291250598969051088994558159765 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (20281878865243474859463369128996058678964037993683108770478250573933441172801711359165166186627360708010540820790330989515945778407174697557614682057621 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanH0) + ((q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G001082P04AtanUp - q11EdgeS001G001082P04AtanDown)) = N3.frac (20281878865243474859463369128996058678964037993683108770478250573933441172801711359165166186627360708010540820790330989515945778407174697557614682057621) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G001082P04AtanSeries.lo = N3.frac (20281878864824396928743146845028750507848133738059470140525143141103520807941869917059886282783023414764920536987768412582332915529576735113992116753515) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b0aa4bbbbf8c5667
  have hBridge52 : q11EdgeS001G001082P04AtanSeries.hi = N3.frac (20281878865243474859463369128996058678964037993683108770478250573933441172801711359165166186627360708010540820790330989515945778407174697557614682057621) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_52c690458dc537d2
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (20281878864824396928743146845028750507848133738059470140525143141103520807941869917059886282783023414764920536987768412582332915529576735113992116753515 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (20281878864824396928743146845028750507848133738059470140525143141103520807941869917059886282783023414764920536987768412582332915529576735113992116753515 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanH0) - ((q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanP6) / (13 : Rat))) = q11EdgeS001G001082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (20281878865243474859463369128996058678964037993683108770478250573933441172801711359165166186627360708010540820790330989515945778407174697557614682057621 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (20281878865243474859463369128996058678964037993683108770478250573933441172801711359165166186627360708010540820790330989515945778407174697557614682057621 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanH0) + ((q11EdgeS001G001082P04AtanDown * q11EdgeS001G001082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G001082P04AtanUp - q11EdgeS001G001082P04AtanDown)) = q11EdgeS001G001082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f6ada819054011c1 : q11EdgeS001G001082P04AtanShifted.lo = N3.frac (20281878864824396928743146845028750507848133738059470140525143141103520807941869917059886282783023414764920536987768412582332915529576735113992116753515) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G001082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c88b6b2dbbb85ff3 : q11EdgeS001G001082P04AtanShifted.hi = N3.frac (20281878865243474859463369128996058678964037993683108770478250573933441172801711359165166186627360708010540820790330989515945778407174697557614682057621) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G001082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P04AtanShifted_exact : atanS q11EdgeS001G001082P04AtanReduced = q11EdgeS001G001082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G001082P04AtanReduced q11EdgeS001G001082P04AtanRatio q11EdgeS001G001082P04AtanIndex q11EdgeS001G001082P04AtanSeries q11EdgeS001G001082P04AtanShifted
    q11EdgeS001G001082P04AtanIndex_exact q11EdgeS001G001082P04AtanRatio_exact q11EdgeS001G001082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P04AtanSeries.lo = N3.frac (20281878864824396928743146845028750507848133738059470140525143141103520807941869917059886282783023414764920536987768412582332915529576735113992116753515) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b0aa4bbbbf8c5667
  have hBridge5 : q11EdgeS001G001082P04AtanSeries.hi = N3.frac (20281878865243474859463369128996058678964037993683108770478250573933441172801711359165166186627360708010540820790330989515945778407174697557614682057621) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_52c690458dc537d2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (20281878864824396928743146845028750507848133738059470140525143141103520807941869917059886282783023414764920536987768412582332915529576735113992116753515 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (20281878864824396928743146845028750507848133738059470140525143141103520807941869917059886282783023414764920536987768412582332915529576735113992116753515 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G001082P04AtanSeries.lo) = N3.frac (20281878864824396928743146845028750507848133738059470140525143141103520807941869917059886282783023414764920536987768412582332915529576735113992116753515) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (20281878865243474859463369128996058678964037993683108770478250573933441172801711359165166186627360708010540820790330989515945778407174697557614682057621 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (20281878865243474859463369128996058678964037993683108770478250573933441172801711359165166186627360708010540820790330989515945778407174697557614682057621 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G001082P04AtanSeries.hi) = N3.frac (20281878865243474859463369128996058678964037993683108770478250573933441172801711359165166186627360708010540820790330989515945778407174697557614682057621) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G001082P04AtanShifted.lo = N3.frac (20281878864824396928743146845028750507848133738059470140525143141103520807941869917059886282783023414764920536987768412582332915529576735113992116753515) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f6ada819054011c1
  have hBridge17 : q11EdgeS001G001082P04AtanShifted.hi = N3.frac (20281878865243474859463369128996058678964037993683108770478250573933441172801711359165166186627360708010540820790330989515945778407174697557614682057621) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c88b6b2dbbb85ff3
  have hInt18 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (20281878864824396928743146845028750507848133738059470140525143141103520807941869917059886282783023414764920536987768412582332915529576735113992116753515 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (20281878864824396928743146845028750507848133738059470140525143141103520807941869917059886282783023414764920536987768412582332915529576735113992116753515 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G001082P04AtanSeries.lo) = q11EdgeS001G001082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (20281878865243474859463369128996058678964037993683108770478250573933441172801711359165166186627360708010540820790330989515945778407174697557614682057621 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (20281878865243474859463369128996058678964037993683108770478250573933441172801711359165166186627360708010540820790330989515945778407174697557614682057621 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G001082P04AtanSeries.hi) = q11EdgeS001G001082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G001082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0814ce00c933f7cc : q11EdgeS001G001082P04AtanPositive.lo = N3.frac (67092039748348908825129690217189564046867440933388671509124273980578026284739514854894043891810809996218501090206392117576953621359772995368421382167253113220587133563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G001082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3d7fa0322f4f6dd9 : q11EdgeS001G001082P04AtanPositive.hi = N3.frac (67092039748388875211259463038417158412771417496385643229772976239440767213856277600230678200961216941107981859054132347068266294914628897853973865220121049608375166341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G001082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P04AtanPositive_exact : atanP q11EdgeS001G001082P04AtanMagnitude = q11EdgeS001G001082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G001082P04AtanMagnitude q11EdgeS001G001082P04AtanReduced q11EdgeS001G001082P04AtanShifted q11EdgeS001G001082P04AtanPositive
    q11EdgeS001G001082P04AtanReduced_exact q11EdgeS001G001082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P04AtanMagnitude = N3.frac (331097468237914530259) (14583111590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt7 : (1 : Int) * 14583111590000000000 < (331097468237914530259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316514356647914530258 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G001082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G001082P04AtanShifted.lo = N3.frac (20281878864824396928743146845028750507848133738059470140525143141103520807941869917059886282783023414764920536987768412582332915529576735113992116753515) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f6ada819054011c1
  have hBridge24 : q11EdgeS001G001082P04AtanShifted.hi = N3.frac (20281878865243474859463369128996058678964037993683108770478250573933441172801711359165166186627360708010540820790330989515945778407174697557614682057621) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c88b6b2dbbb85ff3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (20281878865243474859463369128996058678964037993683108770478250573933441172801711359165166186627360708010540820790330989515945778407174697557614682057621 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67092039748348908825129690217189564046867440933388671509124273980578026284739514854894043891810809996218501090206392117576953621359772995368421382167253113220587133563 : Int) * 100000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082P04AtanShifted.hi) = N3.frac (67092039748348908825129690217189564046867440933388671509124273980578026284739514854894043891810809996218501090206392117576953621359772995368421382167253113220587133563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (20281878864824396928743146845028750507848133738059470140525143141103520807941869917059886282783023414764920536987768412582332915529576735113992116753515 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67092039748388875211259463038417158412771417496385643229772976239440767213856277600230678200961216941107981859054132347068266294914628897853973865220121049608375166341 : Int) * 200000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082P04AtanShifted.lo) = N3.frac (67092039748388875211259463038417158412771417496385643229772976239440767213856277600230678200961216941107981859054132347068266294914628897853973865220121049608375166341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G001082P04AtanPositive.lo = N3.frac (67092039748348908825129690217189564046867440933388671509124273980578026284739514854894043891810809996218501090206392117576953621359772995368421382167253113220587133563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0814ce00c933f7cc
  have hBridge46 : q11EdgeS001G001082P04AtanPositive.hi = N3.frac (67092039748388875211259463038417158412771417496385643229772976239440767213856277600230678200961216941107981859054132347068266294914628897853973865220121049608375166341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3d7fa0322f4f6dd9
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (67092039748348908825129690217189564046867440933388671509124273980578026284739514854894043891810809996218501090206392117576953621359772995368421382167253113220587133563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67092039748348908825129690217189564046867440933388671509124273980578026284739514854894043891810809996218501090206392117576953621359772995368421382167253113220587133563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082P04AtanShifted.hi) = q11EdgeS001G001082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (67092039748388875211259463038417158412771417496385643229772976239440767213856277600230678200961216941107981859054132347068266294914628897853973865220121049608375166341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67092039748388875211259463038417158412771417496385643229772976239440767213856277600230678200961216941107981859054132347068266294914628897853973865220121049608375166341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082P04AtanShifted.lo) = q11EdgeS001G001082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G001082P04AtanValue_exact : atanI q11EdgeS001G001082P04AtanArgument = q11EdgeS001G001082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G001082P04AtanArgument q11EdgeS001G001082P04AtanMagnitude q11EdgeS001G001082P04AtanPositive q11EdgeS001G001082P04AtanValue
    q11EdgeS001G001082P04AtanMagnitude_exact q11EdgeS001G001082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P04AtanArgument = N3.frac (331097468237914530259) (14583111590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt7 : (0 : Int) * 14583111590000000000 ≤ (331097468237914530259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 331097468237914530259 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G001082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082P04AtanPositive.lo = N3.frac (67092039748348908825129690217189564046867440933388671509124273980578026284739514854894043891810809996218501090206392117576953621359772995368421382167253113220587133563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0814ce00c933f7cc
  have hBridge10 : q11EdgeS001G001082P04AtanPositive.hi = N3.frac (67092039748388875211259463038417158412771417496385643229772976239440767213856277600230678200961216941107981859054132347068266294914628897853973865220121049608375166341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3d7fa0322f4f6dd9
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1678712369499 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (67092039748348908825129690217189564046867440933388671509124273980578026284739514854894043891810809996218501090206392117576953621359772995368421382167253113220587133563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15800364276883885988611905708859660813189933063262115734222777994316866277430616086437895629008059848467177343007263912211339954573969863994455305371384978296052645888 rfl
  have hInt13 : (67092039748348908825129690217189564046867440933388671509124273980578026284739514854894043891810809996218501090206392117576953621359772995368421382167253113220587133563 : Int) * 1099511627776 < ((1678712369499 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28143124300923573405945609046150706762574317979345267231543073645159655589799490900536850749896626351812323942106411502890364440574011639637370000228615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G001082P04AtanPositive.lo) = N3.frac (1678712369499) 1099511627776 := root129_rdn_cert (1678712369499 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1678712369501 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (67092039748388875211259463038417158412771417496385643229772976239440767213856277600230678200961216941107981859054132347068266294914628897853973865220121049608375166341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15800381968947090039090518777577117729579867549748904072597327884990784502877851438676300838351498223414527685086586648387757330437323324500108602666226466087675887615 rfl
  have hInt17 : (67092039748388875211259463038417158412771417496385643229772976239440767213856277600230678200961216941107981859054132347068266294914628897853973865220121049608375166341 : Int) * 1099511627776 ≤ (1678712369501 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28143106608860369355466995977433249846184383492858478893168523754485737364352255548298445540553187976864973600027088766713947064710658179131716702933773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G001082P04AtanPositive.hi) = N3.frac (1678712369501) 1099511627776 := root129_rup_cert (1678712369501 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G001082P04AtanValue.lo = N3.frac (1678712369499) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G001082P04AtanValue.hi = N3.frac (1678712369501) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1678712369499 : Int) * 1099511627776 = (1678712369499 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G001082P04AtanPositive.lo) = q11EdgeS001G001082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1678712369501 : Int) * 1099511627776 = (1678712369501 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G001082P04AtanPositive.hi) = q11EdgeS001G001082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G001082P04 : EV := ⟨⟨((-194886304531 : Rat) / 274877906944), ((-779545216843 : Rat) / 1099511627776)⟩, ⟨((554210084911 : Rat) / 1099511627776), ((554210085685 : Rat) / 1099511627776)⟩, ⟨((1678712369499 : Rat) / 1099511627776), ((1678712369501 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G001082P04AtU_exact : edge q11EdgeS001G001082P04U q11EdgeS001G001082Y = q11EdgeS001G001082P04 := by
  refine q11Edge082_exact q11EdgeS001G001082P04U q11EdgeS001G001082Y q11EdgeS001G001082P04LogArgument q11EdgeS001G001082P04AtanArgument q11EdgeS001G001082P04LogValue q11EdgeS001G001082P04AtanValue q11EdgeS001G001082P04
    q11EdgeS001G001082P04LogArgument_exact q11EdgeS001G001082P04AtanArgument_exact q11EdgeS001G001082P04LogValue_exact q11EdgeS001G001082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P04U = N3.frac (331097468237914530259) (200202768009426205000) := rfl
  have hBridge5 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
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
  have hInt17 : 0 < (200202768009426205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200202768009426204999 rfl
  have hInt18 : (0 : Int) * 200202768009426205000 ≤ (331097468237914530259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 331097468237914530259 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G001082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40040553601885241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40040553601885240 rfl
  have hInt22 : (0 : Int) * 40040553601885241 ≤ (2916622318000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2916622318000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G001082P04LogValue.lo = N3.frac (554210084911) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G001082P04LogValue.hi = N3.frac (554210085685) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (554210084911 : Int) * (1099511627776 : Int) = (554210084911 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P04LogValue.lo) = N3.frac (554210084911) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (554210085685 : Int) * (1099511627776 : Int) = (554210085685 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P04LogValue.hi) = N3.frac (554210085685) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G001082P04AtanValue.lo = N3.frac (1678712369499) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G001082P04AtanValue.hi = N3.frac (1678712369501) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((554210084911 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-545301542865 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P04LogValue.lo) - (1 : Rat)) = N3.frac (-545301542865) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (44025054267861021194260054016000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (331097468237914530259 : Int) * (-545301542865 : Int) * (44025054267861021194260054016000 : Int) = (-36109592053766025248046885610407 : Int) * 200202768009426205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P04LogValue.lo) - (1 : Rat))) = N3.frac (-36109592053766025248046885610407) (44025054267861021194260054016000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2916622318000000 : Int) * (1678712369499 : Int) * (343945736467664228080156672 : Int) = (38251327831120670927203125 : Int) * 40040553601885241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G001082Y * q11EdgeS001G001082P04AtanValue.lo) = N3.frac (38251327831120670927203125) (343945736467664228080156672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (44025054267861021194260054016000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (44025054267861021194260054016000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-36109592053766025248046885610407 : Int) * 343945736467664228080156672 + (38251327831120670927203125 : Int) * 44025054267861021194260054016000) * (44025054267861021194260054016000 : Int) = (-31213422091382579369364885610407 : Int) * 44025054267861021194260054016000 * 343945736467664228080156672 := rfl
  have hBridge57 : ((q11EdgeS001G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P04AtanValue.lo)) = N3.frac (-31213422091382579369364885610407) (44025054267861021194260054016000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((554210085685 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-545301542091 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P04LogValue.hi) - (1 : Rat)) = N3.frac (-545301542091) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (220125271339305105971300270080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (331097468237914530259 : Int) * (-545301542091 : Int) * (220125271339305105971300270080000 : Int) = (-180547960012560685824088581631569 : Int) * 200202768009426205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P04LogValue.hi) - (1 : Rat))) = N3.frac (-180547960012560685824088581631569) (220125271339305105971300270080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2916622318000000 : Int) * (1678712369501 : Int) * (343945736467664228080156672 : Int) = (38251327831166243150921875 : Int) * 40040553601885241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G001082Y * q11EdgeS001G001082P04AtanValue.hi) = N3.frac (38251327831166243150921875) (343945736467664228080156672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (220125271339305105971300270080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (220125271339305105971300270080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-180547960012560685824088581631569 : Int) * 343945736467664228080156672 + (38251327831166243150921875 : Int) * 220125271339305105971300270080000) * (220125271339305105971300270080000 : Int) = (-156067110200614290207498581631569 : Int) * 220125271339305105971300270080000 * 343945736467664228080156672 := rfl
  have hBridge77 : ((q11EdgeS001G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P04AtanValue.hi)) = N3.frac (-156067110200614290207498581631569) (220125271339305105971300270080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (44025054267861021194260054016000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-779545218124 : Int) * 44025054267861021194260054016000 ≤ (-31213422091382579369364885610407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5238825016939859888102250119168 rfl
  have hInt80 : (-31213422091382579369364885610407 : Int) * 1099511627776 < ((-779545218124 : Int)+1) * 44025054267861021194260054016000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38786229250921161306157803896831 rfl
  have hBridge81 : (rdn ((q11EdgeS001G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P04AtanValue.lo))) = N3.frac (-779545218124) 1099511627776 := root129_rdn_cert (-779545218124 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (220125271339305105971300270080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-779545216843 : Int)-1) * 220125271339305105971300270080000 < (-156067110200614290207498581631569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69144993500045989211720128659455 rfl
  have hInt84 : (-156067110200614290207498581631569 : Int) * 1099511627776 ≤ (-779545216843 : Int) * 220125271339305105971300270080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150980277839259116759580141420544 rfl
  have hBridge85 : (rup ((q11EdgeS001G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P04AtanValue.hi))) = N3.frac (-779545216843) 1099511627776 := root129_rup_cert (-779545216843 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G001082P04.g.lo = N3.frac (-194886304531) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-779545218124 : Int) * 274877906944 = (-194886304531 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P04AtanValue.lo))) = q11EdgeS001G001082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G001082P04.g.hi = N3.frac (-779545216843) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-779545216843 : Int) * 1099511627776 = (-779545216843 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G001082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P04AtanValue.hi))) = q11EdgeS001G001082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G001082P04.l.lo = N3.frac (554210084911) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (554210084911 : Int) * 1099511627776 = (554210084911 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P04LogValue.lo) = q11EdgeS001G001082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G001082P04.l.hi = N3.frac (554210085685) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (554210085685 : Int) * 1099511627776 = (554210085685 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P04LogValue.hi) = q11EdgeS001G001082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G001082P04.a.lo = N3.frac (1678712369499) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1678712369499 : Int) * 1099511627776 = (1678712369499 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G001082P04AtanValue.lo = q11EdgeS001G001082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G001082P04.a.hi = N3.frac (1678712369501) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1678712369501 : Int) * 1099511627776 = (1678712369501 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G001082P04AtanValue.hi = q11EdgeS001G001082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G001082P04_exact : edge (q11EdgeS001G001082X - pinnedEdge 4) q11EdgeS001G001082Y = q11EdgeS001G001082P04 := by
  rw [q11EdgeS001G001082P04U_exact]
  exact q11EdgeS001G001082P04AtU_exact

end Li2Lean.P0.Q11Data
end
