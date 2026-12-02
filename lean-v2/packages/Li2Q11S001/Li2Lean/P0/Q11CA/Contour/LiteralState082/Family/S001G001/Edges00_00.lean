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
def q11EdgeS001G001082P00U : Rat := ((431198852242627632759 : Rat) / 200202768009426205000)
def q11EdgeS001G001082P00LogArgument : Rat := ((186145117319005809805284953514236169952081 : Rat) / 40081148318636128665559733340702025000000)
def q11EdgeS001G001082P00AtanArgument : Rat := ((431198852242627632759 : Rat) / 14583111590000000000)
theorem q11EdgeS001G001082P00U_exact : q11EdgeS001G001082X - pinnedEdge 0 = q11EdgeS001G001082P00U := by
  have hBridge1 : q11EdgeS001G001082X = N3.frac (481249544244984184009) (200202768009426205000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481249544244984184009 : Int) * 32 - (8 : Int) * 200202768009426205000) * (200202768009426205000 : Int) = (431198852242627632759 : Int) * 200202768009426205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G001082X - pinnedEdge 0) = N3.frac (431198852242627632759) (200202768009426205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G001082P00U = N3.frac (431198852242627632759) (200202768009426205000) := rfl
  have hInt9 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (431198852242627632759 : Int) * 200202768009426205000 = (431198852242627632759 : Int) * 200202768009426205000 := rfl
  have hBridge12 : (q11EdgeS001G001082X - pinnedEdge 0) = q11EdgeS001G001082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G001082P00LogArgument_exact : q11EdgeS001G001082P00U ^ 2 + q11EdgeS001G001082Y ^ 2 = q11EdgeS001G001082P00LogArgument := by
  have hBridge1 : q11EdgeS001G001082P00U = N3.frac (431198852242627632759) (200202768009426205000) := rfl
  have hInt2 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (431198852242627632759 : Int) * (431198852242627632759 : Int) * (40081148318636128665559733340702025000000 : Int) = (185932450175359417477184953514236169952081 : Int) * 200202768009426205000 * 200202768009426205000 := rfl
  have hBridge6 : (q11EdgeS001G001082P00U * q11EdgeS001G001082P00U) = N3.frac (185932450175359417477184953514236169952081) (40081148318636128665559733340702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P00U ^ 2) = (q11EdgeS001G001082P00U * q11EdgeS001G001082P00U) := pow_two q11EdgeS001G001082P00U
  have hBridge8 : (q11EdgeS001G001082P00U ^ 2) = N3.frac (185932450175359417477184953514236169952081) (40081148318636128665559733340702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((185932450175359417477184953514236169952081 : Int) * 1603245932745445146622389333628081 + (8506685745855693124000000000000 : Int) * 40081148318636128665559733340702025000000) * (40081148318636128665559733340702025000000 : Int) = (186145117319005809805284953514236169952081 : Int) * 40081148318636128665559733340702025000000 * 1603245932745445146622389333628081 := rfl
  have hBridge21 : ((q11EdgeS001G001082P00U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = N3.frac (186145117319005809805284953514236169952081) (40081148318636128665559733340702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G001082P00LogArgument = N3.frac (186145117319005809805284953514236169952081) (40081148318636128665559733340702025000000) := rfl
  have hInt23 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186145117319005809805284953514236169952081 : Int) * 40081148318636128665559733340702025000000 = (186145117319005809805284953514236169952081 : Int) * 40081148318636128665559733340702025000000 := rfl
  have hBridge26 : ((q11EdgeS001G001082P00U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = q11EdgeS001G001082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G001082P00AtanArgument_exact : q11EdgeS001G001082P00U / q11EdgeS001G001082Y = q11EdgeS001G001082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G001082P00U = N3.frac (431198852242627632759) (200202768009426205000) := rfl
  have hBridge2 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2916622318000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (431198852242627632759 : Int) * 40040553601885241 * (14583111590000000000 : Int) = (431198852242627632759 : Int) * 200202768009426205000 * (2916622318000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G001082P00U / q11EdgeS001G001082Y) = N3.frac (431198852242627632759) (14583111590000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G001082P00AtanArgument = N3.frac (431198852242627632759) (14583111590000000000) := rfl
  have hInt10 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (431198852242627632759 : Int) * 14583111590000000000 = (431198852242627632759 : Int) * 14583111590000000000 := rfl
  have hBridge13 : (q11EdgeS001G001082P00U / q11EdgeS001G001082Y) = q11EdgeS001G001082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G001082P00LogK : Int := 2
def q11EdgeS001G001082P00LogDown : Rat := ((638294839131 : Rat) / 549755813888)
def q11EdgeS001G001082P00LogUp : Rat := ((1276589678263 : Rat) / 1099511627776)
def q11EdgeS001G001082P00LogY : Rat := ((88539025243 : Rat) / 1188050653019)
theorem q11EdgeS001G001082P00LogK_exact : logRed q11EdgeS001G001082P00LogArgument = q11EdgeS001G001082P00LogK := by
  have hBridge1 : q11EdgeS001G001082P00LogArgument = N3.frac (186145117319005809805284953514236169952081) (40081148318636128665559733340702025000000) := rfl
  have hInt2 : (40081148318636128665559733340702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-13220193376443792648758427409175978377679 : Int) * 186145117319005809805284953514236169952081 + (61397303976290151940112162439422440013502 : Int) * 40081148318636128665559733340702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G001082P00LogArgument.num = (186145117319005809805284953514236169952081 : Int) ∧ q11EdgeS001G001082P00LogArgument.den = (40081148318636128665559733340702025000000 : Nat) := N3.canonical hInt2 (-13220193376443792648758427409175978377679) (61397303976290151940112162439422440013502) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 186145117319005809805284953514236169952081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (186145117319005809805284953514236169952081 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 186145117319005809805284953514236169952081 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40081148318636128665559733340702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40081148318636128665559733340702025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40081148318636128665559733340702025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (320649186549089029324477866725616200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (186145117319005809805284953514236169952081 : Int) * 1 * (320649186549089029324477866725616200000000 : Int) = (186145117319005809805284953514236169952081 : Int) * 40081148318636128665559733340702025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G001082P00LogArgument / pow2z (3 : Int)) = N3.frac (186145117319005809805284953514236169952081) (320649186549089029324477866725616200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (320649186549089029324477866725616200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320649186549089029324477866725616199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (186145117319005809805284953514236169952081 : Int) * 3 ≤ (4 : Int) * 320649186549089029324477866725616200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 724161394239338687882056606359756290143757 rfl
  have hBridge42 : (q11EdgeS001G001082P00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (320649186549089029324477866725616200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320649186549089029324477866725616199999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (186145117319005809805284953514236169952081 : Int) * 3 < (2 : Int) * 320649186549089029324477866725616200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82863021141160629233100872908523890143756 rfl
  have hBridge46 : (q11EdgeS001G001082P00LogArgument / pow2z (3 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G001082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G001082P00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 186145117319005809805284953514236169952081 : Int) - (Nat.log2 40081148318636128665559733340702025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS001G001082P00LogArgument 3 he hBridge42 hBridge46
theorem q11EdgeS001G001082P00LogDown_exact : rdn (q11EdgeS001G001082P00LogArgument / pow2z q11EdgeS001G001082P00LogK) = q11EdgeS001G001082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G001082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G001082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P00LogArgument = N3.frac (186145117319005809805284953514236169952081) (40081148318636128665559733340702025000000) := rfl
  have hInt10 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160324593274544514662238933362808100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (186145117319005809805284953514236169952081 : Int) * 1 * (160324593274544514662238933362808100000000 : Int) = (186145117319005809805284953514236169952081 : Int) * 40081148318636128665559733340702025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P00LogArgument / pow2z q11EdgeS001G001082P00LogK) = N3.frac (186145117319005809805284953514236169952081) (160324593274544514662238933362808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160324593274544514662238933362808100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1276589678262 : Int) * 160324593274544514662238933362808100000000 ≤ (186145117319005809805284953514236169952081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137775993745379303761052717460838028601856 rfl
  have hInt18 : (186145117319005809805284953514236169952081 : Int) * 1099511627776 < ((1276589678262 : Int)+1) * 160324593274544514662238933362808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22548599529165210901186215901970071398143 rfl
  have hBridge19 : (rdn (q11EdgeS001G001082P00LogArgument / pow2z q11EdgeS001G001082P00LogK)) = N3.frac (1276589678262) 1099511627776 := root129_rdn_cert (1276589678262 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082P00LogDown = N3.frac (638294839131) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276589678262 : Int) * 549755813888 = (638294839131 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G001082P00LogArgument / pow2z q11EdgeS001G001082P00LogK)) = q11EdgeS001G001082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082P00LogUp_exact : rup (q11EdgeS001G001082P00LogArgument / pow2z q11EdgeS001G001082P00LogK) = q11EdgeS001G001082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G001082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G001082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P00LogArgument = N3.frac (186145117319005809805284953514236169952081) (40081148318636128665559733340702025000000) := rfl
  have hInt10 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160324593274544514662238933362808100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (186145117319005809805284953514236169952081 : Int) * 1 * (160324593274544514662238933362808100000000 : Int) = (186145117319005809805284953514236169952081 : Int) * 40081148318636128665559733340702025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P00LogArgument / pow2z q11EdgeS001G001082P00LogK) = N3.frac (186145117319005809805284953514236169952081) (160324593274544514662238933362808100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160324593274544514662238933362808100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1276589678263 : Int)-1) * 160324593274544514662238933362808100000000 < (186145117319005809805284953514236169952081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137775993745379303761052717460838028601855 rfl
  have hInt18 : (186145117319005809805284953514236169952081 : Int) * 1099511627776 ≤ (1276589678263 : Int) * 160324593274544514662238933362808100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22548599529165210901186215901970071398144 rfl
  have hBridge19 : (rup (q11EdgeS001G001082P00LogArgument / pow2z q11EdgeS001G001082P00LogK)) = N3.frac (1276589678263) 1099511627776 := root129_rup_cert (1276589678263 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082P00LogUp = N3.frac (1276589678263) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276589678263 : Int) * 1099511627776 = (1276589678263 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G001082P00LogArgument / pow2z q11EdgeS001G001082P00LogK)) = q11EdgeS001G001082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082P00LogY_exact : logCoordinate q11EdgeS001G001082P00LogDown = q11EdgeS001G001082P00LogY := by
  have hBridge1 : q11EdgeS001G001082P00LogDown = N3.frac (638294839131) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((638294839131 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (88539025243 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G001082P00LogDown - (1 : Rat)) = N3.frac (88539025243) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((638294839131 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1188050653019 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G001082P00LogDown + (1 : Rat)) = N3.frac (1188050653019) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88539025243 : Int) * 549755813888 * (1188050653019 : Int) = (88539025243 : Int) * 549755813888 * (1188050653019 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G001082P00LogDown - (1 : Rat)) / (q11EdgeS001G001082P00LogDown + (1 : Rat))) = N3.frac (88539025243) (1188050653019) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G001082P00LogDown = ((q11EdgeS001G001082P00LogDown - (1 : Rat)) / (q11EdgeS001G001082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G001082P00LogDown = N3.frac (88539025243) (1188050653019) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G001082P00LogY = N3.frac (88539025243) (1188050653019) := rfl
  have hInt23 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88539025243 : Int) * 1188050653019 = (88539025243 : Int) * 1188050653019 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G001082P00LogDown = q11EdgeS001G001082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G001082P00LogH0 : Rat := ((19447275484555592348297402782888062559677794567494126454063606264171447856983666749554877137819853984665705677221991523225868 : Rat) / 19411219141369066967592360957681468716577295223526973932772805719150490976644187044377701848853239339018616284945105062830465)
def q11EdgeS001G001082P00LogH1 : Rat := ((4599516762960197979274501476826489655554405386568379238139062134102442525994138165347589590394274947 : Rat) / 13752539399559799103011241008832499920949555282987012045496916146622464381891461649604942768743177065)
def q11EdgeS001G001082P00LogH2 : Rat := ((1956455166246491559825858023814916469216017962588324252157007474311676979808 : Rat) / 9743454986470528160164153590272801509132978748282045222450249053997420107665)
def q11EdgeS001G001082P00LogH3 : Rat := ((198086783577653066582391478417169303985441421668095 : Rat) / 1380616514742232161626327403929522272332845617956453)
def q11EdgeS001G001082P00LogH4 : Rat := ((15596660326446420992839412 : Rat) / 139734971059748361047621739)
def q11EdgeS001G001082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082P00LogP1 : Rat := ((7839158990980591209049 : Rat) / 1411464354138872333814361)
def q11EdgeS001G001082P00LogP2 : Rat := ((61452413685871840884824434520284179619484401 : Rat) / 1992231623004664013890804334674635313611609838321)
def q11EdgeS001G001082P00LogP3 : Rat := ((481735241263060974095329403384265406221199117272052283534585544649 : Rat) / 2811963921059315486338861065013795529331306998061196312395454272437927881)
def q11EdgeS001G001082P00LogP4 : Rat := ((3776399147819528732669215284001847312373411635772423702960548535627975338944481082328801 : Rat) / 3968986839699797720926765081914141391327432982103033779364189364104607325221201053277039760099041)
def q11EdgeS001G001082P00LogP5 : Rat := ((29603793333160901368479150641849985055720809424725735758835319446298568103084608777506274775077697081144520249 : Rat) / 5602083446282559009406164778551650423254630656140540817539049269596101291960804341811746565325610198850971510806668127801)
def q11EdgeS001G001082P00LogP6 : Rat := ((232068842674779564576217610319394189567159715355787329906219089749955661749353011752862426671938592839028274912899471881667972533201 : Rat) / 7907141093339280256086409717020472405131833647081913180842008002063275002358696349992173743165450475910658183421295428067760630930496092957150161)
theorem q11EdgeS001G001082P00LogH6_exact : hsum (q11EdgeS001G001082P00LogY ^ 2) 6 0 = q11EdgeS001G001082P00LogH6 := by
  have hBridge1 : q11EdgeS001G001082P00LogY = N3.frac (88539025243) (1188050653019) := rfl
  have hInt2 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88539025243 : Int) * (88539025243 : Int) * (1411464354138872333814361 : Int) = (7839158990980591209049 : Int) * 1188050653019 * 1188050653019 := rfl
  have hBridge6 : (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogY) = N3.frac (7839158990980591209049) (1411464354138872333814361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P00LogY ^ 2) = (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogY) := pow_two q11EdgeS001G001082P00LogY
  have hBridge8 : (q11EdgeS001G001082P00LogY ^ 2) = N3.frac (7839158990980591209049) (1411464354138872333814361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G001082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G001082P00LogH5_exact : hsum (q11EdgeS001G001082P00LogY ^ 2) 5 1 = q11EdgeS001G001082P00LogH5 := by
  have hBridge1 : q11EdgeS001G001082P00LogY = N3.frac (88539025243) (1188050653019) := rfl
  have hInt2 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88539025243 : Int) * (88539025243 : Int) * (1411464354138872333814361 : Int) = (7839158990980591209049 : Int) * 1188050653019 * 1188050653019 := rfl
  have hBridge6 : (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogY) = N3.frac (7839158990980591209049) (1411464354138872333814361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P00LogY ^ 2) = (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogY) := pow_two q11EdgeS001G001082P00LogY
  have hBridge8 : (q11EdgeS001G001082P00LogY ^ 2) = N3.frac (7839158990980591209049) (1411464354138872333814361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7839158990980591209049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1411464354138872333814361 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G001082P00LogY ^ 2) * q11EdgeS001G001082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082P00LogY ^ 2) * q11EdgeS001G001082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082P00LogY ^ 2) * q11EdgeS001G001082P00LogH6)) = q11EdgeS001G001082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P00LogY ^ 2) 5 0 q11EdgeS001G001082P00LogH6 q11EdgeS001G001082P00LogH5 q11EdgeS001G001082P00LogH6_exact hBridge32
theorem q11EdgeS001G001082P00LogH4_exact : hsum (q11EdgeS001G001082P00LogY ^ 2) 4 2 = q11EdgeS001G001082P00LogH4 := by
  have hBridge1 : q11EdgeS001G001082P00LogY = N3.frac (88539025243) (1188050653019) := rfl
  have hInt2 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88539025243 : Int) * (88539025243 : Int) * (1411464354138872333814361 : Int) = (7839158990980591209049 : Int) * 1188050653019 * 1188050653019 := rfl
  have hBridge6 : (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogY) = N3.frac (7839158990980591209049) (1411464354138872333814361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P00LogY ^ 2) = (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogY) := pow_two q11EdgeS001G001082P00LogY
  have hBridge8 : (q11EdgeS001G001082P00LogY ^ 2) = N3.frac (7839158990980591209049) (1411464354138872333814361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P00LogH4 = N3.frac (15596660326446420992839412) (139734971059748361047621739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15526107895527595671957971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7839158990980591209049 : Int) * (1 : Int) * (15526107895527595671957971 : Int) = (7839158990980591209049 : Int) * 1411464354138872333814361 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G001082P00LogY ^ 2) * q11EdgeS001G001082P00LogH5) = N3.frac (7839158990980591209049) (15526107895527595671957971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15526107895527595671957971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139734971059748361047621739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15526107895527595671957971 + (7839158990980591209049 : Int) * 9) * (139734971059748361047621739 : Int) = (15596660326446420992839412 : Int) * 9 * 15526107895527595671957971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082P00LogY ^ 2) * q11EdgeS001G001082P00LogH5)) = N3.frac (15596660326446420992839412) (139734971059748361047621739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139734971059748361047621739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139734971059748361047621739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15596660326446420992839412 : Int) * 139734971059748361047621739 = (15596660326446420992839412 : Int) * 139734971059748361047621739 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082P00LogY ^ 2) * q11EdgeS001G001082P00LogH5)) = q11EdgeS001G001082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P00LogY ^ 2) 4 1 q11EdgeS001G001082P00LogH5 q11EdgeS001G001082P00LogH4 q11EdgeS001G001082P00LogH5_exact hBridge32
theorem q11EdgeS001G001082P00LogH3_exact : hsum (q11EdgeS001G001082P00LogY ^ 2) 3 3 = q11EdgeS001G001082P00LogH3 := by
  have hBridge1 : q11EdgeS001G001082P00LogY = N3.frac (88539025243) (1188050653019) := rfl
  have hInt2 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88539025243 : Int) * (88539025243 : Int) * (1411464354138872333814361 : Int) = (7839158990980591209049 : Int) * 1188050653019 * 1188050653019 := rfl
  have hBridge6 : (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogY) = N3.frac (7839158990980591209049) (1411464354138872333814361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P00LogY ^ 2) = (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogY) := pow_two q11EdgeS001G001082P00LogY
  have hBridge8 : (q11EdgeS001G001082P00LogY ^ 2) = N3.frac (7839158990980591209049) (1411464354138872333814361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P00LogH3 = N3.frac (198086783577653066582391478417169303985441421668095) (1380616514742232161626327403929522272332845617956453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P00LogH4 = N3.frac (15596660326446420992839412) (139734971059748361047621739) := rfl
  have hInt19 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139734971059748361047621739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197230930677461737375189629132788896047549373993779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7839158990980591209049 : Int) * (15596660326446420992839412 : Int) * (197230930677461737375189629132788896047549373993779 : Int) = (122264700027332743885978469197201133984578239188 : Int) * 1411464354138872333814361 * 139734971059748361047621739 := rfl
  have hBridge23 : ((q11EdgeS001G001082P00LogY ^ 2) * q11EdgeS001G001082P00LogH4) = N3.frac (122264700027332743885978469197201133984578239188) (197230930677461737375189629132788896047549373993779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (197230930677461737375189629132788896047549373993779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1380616514742232161626327403929522272332845617956453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 197230930677461737375189629132788896047549373993779 + (122264700027332743885978469197201133984578239188 : Int) * 7) * (1380616514742232161626327403929522272332845617956453 : Int) = (198086783577653066582391478417169303985441421668095 : Int) * 7 * 197230930677461737375189629132788896047549373993779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082P00LogY ^ 2) * q11EdgeS001G001082P00LogH4)) = N3.frac (198086783577653066582391478417169303985441421668095) (1380616514742232161626327403929522272332845617956453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1380616514742232161626327403929522272332845617956453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1380616514742232161626327403929522272332845617956453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (198086783577653066582391478417169303985441421668095 : Int) * 1380616514742232161626327403929522272332845617956453 = (198086783577653066582391478417169303985441421668095 : Int) * 1380616514742232161626327403929522272332845617956453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082P00LogY ^ 2) * q11EdgeS001G001082P00LogH4)) = q11EdgeS001G001082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P00LogY ^ 2) 3 2 q11EdgeS001G001082P00LogH4 q11EdgeS001G001082P00LogH3 q11EdgeS001G001082P00LogH4_exact hBridge32
theorem q11EdgeS001G001082P00LogH2_exact : hsum (q11EdgeS001G001082P00LogY ^ 2) 2 4 = q11EdgeS001G001082P00LogH2 := by
  have hBridge1 : q11EdgeS001G001082P00LogY = N3.frac (88539025243) (1188050653019) := rfl
  have hInt2 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88539025243 : Int) * (88539025243 : Int) * (1411464354138872333814361 : Int) = (7839158990980591209049 : Int) * 1188050653019 * 1188050653019 := rfl
  have hBridge6 : (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogY) = N3.frac (7839158990980591209049) (1411464354138872333814361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P00LogY ^ 2) = (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogY) := pow_two q11EdgeS001G001082P00LogY
  have hBridge8 : (q11EdgeS001G001082P00LogY ^ 2) = N3.frac (7839158990980591209049) (1411464354138872333814361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P00LogH2 = N3.frac (1956455166246491559825858023814916469216017962588324252157007474311676979808) (9743454986470528160164153590272801509132978748282045222450249053997420107665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P00LogH3 = N3.frac (198086783577653066582391478417169303985441421668095) (1380616514742232161626327403929522272332845617956453) := rfl
  have hInt19 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1380616514742232161626327403929522272332845617956453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1948690997294105632032830718054560301826595749656409044490049810799484021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7839158990980591209049 : Int) * (198086783577653066582391478417169303985441421668095 : Int) * (1948690997294105632032830718054560301826595749656409044490049810799484021533 : Int) = (1552833790477185558605461152071233477884442586383041533391532702438591655 : Int) * 1411464354138872333814361 * 1380616514742232161626327403929522272332845617956453 := rfl
  have hBridge23 : ((q11EdgeS001G001082P00LogY ^ 2) * q11EdgeS001G001082P00LogH3) = N3.frac (1552833790477185558605461152071233477884442586383041533391532702438591655) (1948690997294105632032830718054560301826595749656409044490049810799484021533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1948690997294105632032830718054560301826595749656409044490049810799484021533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9743454986470528160164153590272801509132978748282045222450249053997420107665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1948690997294105632032830718054560301826595749656409044490049810799484021533 + (1552833790477185558605461152071233477884442586383041533391532702438591655 : Int) * 5) * (9743454986470528160164153590272801509132978748282045222450249053997420107665 : Int) = (1956455166246491559825858023814916469216017962588324252157007474311676979808 : Int) * 5 * 1948690997294105632032830718054560301826595749656409044490049810799484021533 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082P00LogY ^ 2) * q11EdgeS001G001082P00LogH3)) = N3.frac (1956455166246491559825858023814916469216017962588324252157007474311676979808) (9743454986470528160164153590272801509132978748282045222450249053997420107665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9743454986470528160164153590272801509132978748282045222450249053997420107665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9743454986470528160164153590272801509132978748282045222450249053997420107665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1956455166246491559825858023814916469216017962588324252157007474311676979808 : Int) * 9743454986470528160164153590272801509132978748282045222450249053997420107665 = (1956455166246491559825858023814916469216017962588324252157007474311676979808 : Int) * 9743454986470528160164153590272801509132978748282045222450249053997420107665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082P00LogY ^ 2) * q11EdgeS001G001082P00LogH3)) = q11EdgeS001G001082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P00LogY ^ 2) 2 3 q11EdgeS001G001082P00LogH3 q11EdgeS001G001082P00LogH2 q11EdgeS001G001082P00LogH3_exact hBridge32
theorem q11EdgeS001G001082P00LogH1_exact : hsum (q11EdgeS001G001082P00LogY ^ 2) 1 5 = q11EdgeS001G001082P00LogH1 := by
  have hBridge1 : q11EdgeS001G001082P00LogY = N3.frac (88539025243) (1188050653019) := rfl
  have hInt2 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88539025243 : Int) * (88539025243 : Int) * (1411464354138872333814361 : Int) = (7839158990980591209049 : Int) * 1188050653019 * 1188050653019 := rfl
  have hBridge6 : (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogY) = N3.frac (7839158990980591209049) (1411464354138872333814361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P00LogY ^ 2) = (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogY) := pow_two q11EdgeS001G001082P00LogY
  have hBridge8 : (q11EdgeS001G001082P00LogY ^ 2) = N3.frac (7839158990980591209049) (1411464354138872333814361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P00LogH1 = N3.frac (4599516762960197979274501476826489655554405386568379238139062134102442525994138165347589590394274947) (13752539399559799103011241008832499920949555282987012045496916146622464381891461649604942768743177065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P00LogH2 = N3.frac (1956455166246491559825858023814916469216017962588324252157007474311676979808) (9743454986470528160164153590272801509132978748282045222450249053997420107665) := rfl
  have hInt19 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9743454986470528160164153590272801509132978748282045222450249053997420107665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13752539399559799103011241008832499920949555282987012045496916146622464381891461649604942768743177065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7839158990980591209049 : Int) * (1956455166246491559825858023814916469216017962588324252157007474311676979808 : Int) * (13752539399559799103011241008832499920949555282987012045496916146622464381891461649604942768743177065 : Int) = (15336963106931611604087807215656348571220292239375222973423418561621065363650948812608667479882592 : Int) * 1411464354138872333814361 * 9743454986470528160164153590272801509132978748282045222450249053997420107665 := rfl
  have hBridge23 : ((q11EdgeS001G001082P00LogY ^ 2) * q11EdgeS001G001082P00LogH2) = N3.frac (15336963106931611604087807215656348571220292239375222973423418561621065363650948812608667479882592) (13752539399559799103011241008832499920949555282987012045496916146622464381891461649604942768743177065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13752539399559799103011241008832499920949555282987012045496916146622464381891461649604942768743177065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13752539399559799103011241008832499920949555282987012045496916146622464381891461649604942768743177065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13752539399559799103011241008832499920949555282987012045496916146622464381891461649604942768743177065 + (15336963106931611604087807215656348571220292239375222973423418561621065363650948812608667479882592 : Int) * 3) * (13752539399559799103011241008832499920949555282987012045496916146622464381891461649604942768743177065 : Int) = (4599516762960197979274501476826489655554405386568379238139062134102442525994138165347589590394274947 : Int) * 3 * 13752539399559799103011241008832499920949555282987012045496916146622464381891461649604942768743177065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082P00LogY ^ 2) * q11EdgeS001G001082P00LogH2)) = N3.frac (4599516762960197979274501476826489655554405386568379238139062134102442525994138165347589590394274947) (13752539399559799103011241008832499920949555282987012045496916146622464381891461649604942768743177065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13752539399559799103011241008832499920949555282987012045496916146622464381891461649604942768743177065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13752539399559799103011241008832499920949555282987012045496916146622464381891461649604942768743177065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4599516762960197979274501476826489655554405386568379238139062134102442525994138165347589590394274947 : Int) * 13752539399559799103011241008832499920949555282987012045496916146622464381891461649604942768743177065 = (4599516762960197979274501476826489655554405386568379238139062134102442525994138165347589590394274947 : Int) * 13752539399559799103011241008832499920949555282987012045496916146622464381891461649604942768743177065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082P00LogY ^ 2) * q11EdgeS001G001082P00LogH2)) = q11EdgeS001G001082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P00LogY ^ 2) 1 4 q11EdgeS001G001082P00LogH2 q11EdgeS001G001082P00LogH1 q11EdgeS001G001082P00LogH2_exact hBridge32
theorem q11EdgeS001G001082P00LogH0_exact : hsum (q11EdgeS001G001082P00LogY ^ 2) 0 6 = q11EdgeS001G001082P00LogH0 := by
  have hBridge1 : q11EdgeS001G001082P00LogY = N3.frac (88539025243) (1188050653019) := rfl
  have hInt2 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88539025243 : Int) * (88539025243 : Int) * (1411464354138872333814361 : Int) = (7839158990980591209049 : Int) * 1188050653019 * 1188050653019 := rfl
  have hBridge6 : (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogY) = N3.frac (7839158990980591209049) (1411464354138872333814361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P00LogY ^ 2) = (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogY) := pow_two q11EdgeS001G001082P00LogY
  have hBridge8 : (q11EdgeS001G001082P00LogY ^ 2) = N3.frac (7839158990980591209049) (1411464354138872333814361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P00LogH0 = N3.frac (19447275484555592348297402782888062559677794567494126454063606264171447856983666749554877137819853984665705677221991523225868) (19411219141369066967592360957681468716577295223526973932772805719150490976644187044377701848853239339018616284945105062830465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P00LogH1 = N3.frac (4599516762960197979274501476826489655554405386568379238139062134102442525994138165347589590394274947) (13752539399559799103011241008832499920949555282987012045496916146622464381891461649604942768743177065) := rfl
  have hInt19 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13752539399559799103011241008832499920949555282987012045496916146622464381891461649604942768743177065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19411219141369066967592360957681468716577295223526973932772805719150490976644187044377701848853239339018616284945105062830465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7839158990980591209049 : Int) * (4599516762960197979274501476826489655554405386568379238139062134102442525994138165347589590394274947 : Int) * (19411219141369066967592360957681468716577295223526973932772805719150490976644187044377701848853239339018616284945105062830465 : Int) = (36056343186525380705041825206593843100499343967152521290800545020956880339479705177175288966614645647089392276886460395403 : Int) * 1411464354138872333814361 * 13752539399559799103011241008832499920949555282987012045496916146622464381891461649604942768743177065 := rfl
  have hBridge23 : ((q11EdgeS001G001082P00LogY ^ 2) * q11EdgeS001G001082P00LogH1) = N3.frac (36056343186525380705041825206593843100499343967152521290800545020956880339479705177175288966614645647089392276886460395403) (19411219141369066967592360957681468716577295223526973932772805719150490976644187044377701848853239339018616284945105062830465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19411219141369066967592360957681468716577295223526973932772805719150490976644187044377701848853239339018616284945105062830465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19411219141369066967592360957681468716577295223526973932772805719150490976644187044377701848853239339018616284945105062830465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19411219141369066967592360957681468716577295223526973932772805719150490976644187044377701848853239339018616284945105062830465 + (36056343186525380705041825206593843100499343967152521290800545020956880339479705177175288966614645647089392276886460395403 : Int) * 1) * (19411219141369066967592360957681468716577295223526973932772805719150490976644187044377701848853239339018616284945105062830465 : Int) = (19447275484555592348297402782888062559677794567494126454063606264171447856983666749554877137819853984665705677221991523225868 : Int) * 1 * 19411219141369066967592360957681468716577295223526973932772805719150490976644187044377701848853239339018616284945105062830465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082P00LogY ^ 2) * q11EdgeS001G001082P00LogH1)) = N3.frac (19447275484555592348297402782888062559677794567494126454063606264171447856983666749554877137819853984665705677221991523225868) (19411219141369066967592360957681468716577295223526973932772805719150490976644187044377701848853239339018616284945105062830465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19411219141369066967592360957681468716577295223526973932772805719150490976644187044377701848853239339018616284945105062830465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19411219141369066967592360957681468716577295223526973932772805719150490976644187044377701848853239339018616284945105062830465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19447275484555592348297402782888062559677794567494126454063606264171447856983666749554877137819853984665705677221991523225868 : Int) * 19411219141369066967592360957681468716577295223526973932772805719150490976644187044377701848853239339018616284945105062830465 = (19447275484555592348297402782888062559677794567494126454063606264171447856983666749554877137819853984665705677221991523225868 : Int) * 19411219141369066967592360957681468716577295223526973932772805719150490976644187044377701848853239339018616284945105062830465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082P00LogY ^ 2) * q11EdgeS001G001082P00LogH1)) = q11EdgeS001G001082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P00LogY ^ 2) 0 5 q11EdgeS001G001082P00LogH1 q11EdgeS001G001082P00LogH0 q11EdgeS001G001082P00LogH1_exact hBridge32
theorem q11EdgeS001G001082P00LogP0_exact : (q11EdgeS001G001082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G001082P00LogP0 := by
  have hBridge1 : q11EdgeS001G001082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G001082P00LogP1_exact : (q11EdgeS001G001082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G001082P00LogP1 := by
  have hBridge1 : q11EdgeS001G001082P00LogP1 = N3.frac (7839158990980591209049) (1411464354138872333814361) := rfl
  have hBridge2 : q11EdgeS001G001082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082P00LogY = N3.frac (88539025243) (1188050653019) := rfl
  have hInt4 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88539025243 : Int) * (88539025243 : Int) * (1411464354138872333814361 : Int) = (7839158990980591209049 : Int) * 1188050653019 * 1188050653019 := rfl
  have hBridge8 : (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogY) = N3.frac (7839158990980591209049) (1411464354138872333814361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P00LogY ^ 2) = (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogY) := pow_two q11EdgeS001G001082P00LogY
  have hBridge10 : (q11EdgeS001G001082P00LogY ^ 2) = N3.frac (7839158990980591209049) (1411464354138872333814361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7839158990980591209049 : Int) * (1411464354138872333814361 : Int) = (7839158990980591209049 : Int) * 1 * 1411464354138872333814361 := rfl
  have hBridge15 : (q11EdgeS001G001082P00LogP0 * (q11EdgeS001G001082P00LogY ^ 2)) = N3.frac (7839158990980591209049) (1411464354138872333814361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7839158990980591209049 : Int) * 1411464354138872333814361 = (7839158990980591209049 : Int) * 1411464354138872333814361 := rfl
  have hBridge19 : (q11EdgeS001G001082P00LogP0 * (q11EdgeS001G001082P00LogY ^ 2)) = q11EdgeS001G001082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P00LogY ^ 2) 0 q11EdgeS001G001082P00LogP0 q11EdgeS001G001082P00LogP1 q11EdgeS001G001082P00LogP0_exact hBridge19
theorem q11EdgeS001G001082P00LogP2_exact : (q11EdgeS001G001082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G001082P00LogP2 := by
  have hBridge1 : q11EdgeS001G001082P00LogP2 = N3.frac (61452413685871840884824434520284179619484401) (1992231623004664013890804334674635313611609838321) := rfl
  have hBridge2 : q11EdgeS001G001082P00LogP1 = N3.frac (7839158990980591209049) (1411464354138872333814361) := rfl
  have hBridge3 : q11EdgeS001G001082P00LogY = N3.frac (88539025243) (1188050653019) := rfl
  have hInt4 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88539025243 : Int) * (88539025243 : Int) * (1411464354138872333814361 : Int) = (7839158990980591209049 : Int) * 1188050653019 * 1188050653019 := rfl
  have hBridge8 : (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogY) = N3.frac (7839158990980591209049) (1411464354138872333814361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P00LogY ^ 2) = (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogY) := pow_two q11EdgeS001G001082P00LogY
  have hBridge10 : (q11EdgeS001G001082P00LogY ^ 2) = N3.frac (7839158990980591209049) (1411464354138872333814361) := hBridge9.trans hBridge8
  have hInt11 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1992231623004664013890804334674635313611609838321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7839158990980591209049 : Int) * (7839158990980591209049 : Int) * (1992231623004664013890804334674635313611609838321 : Int) = (61452413685871840884824434520284179619484401 : Int) * 1411464354138872333814361 * 1411464354138872333814361 := rfl
  have hBridge15 : (q11EdgeS001G001082P00LogP1 * (q11EdgeS001G001082P00LogY ^ 2)) = N3.frac (61452413685871840884824434520284179619484401) (1992231623004664013890804334674635313611609838321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1992231623004664013890804334674635313611609838321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1992231623004664013890804334674635313611609838321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61452413685871840884824434520284179619484401 : Int) * 1992231623004664013890804334674635313611609838321 = (61452413685871840884824434520284179619484401 : Int) * 1992231623004664013890804334674635313611609838321 := rfl
  have hBridge19 : (q11EdgeS001G001082P00LogP1 * (q11EdgeS001G001082P00LogY ^ 2)) = q11EdgeS001G001082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P00LogY ^ 2) 1 q11EdgeS001G001082P00LogP1 q11EdgeS001G001082P00LogP2 q11EdgeS001G001082P00LogP1_exact hBridge19
theorem q11EdgeS001G001082P00LogP3_exact : (q11EdgeS001G001082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G001082P00LogP3 := by
  have hBridge1 : q11EdgeS001G001082P00LogP3 = N3.frac (481735241263060974095329403384265406221199117272052283534585544649) (2811963921059315486338861065013795529331306998061196312395454272437927881) := rfl
  have hBridge2 : q11EdgeS001G001082P00LogP2 = N3.frac (61452413685871840884824434520284179619484401) (1992231623004664013890804334674635313611609838321) := rfl
  have hBridge3 : q11EdgeS001G001082P00LogY = N3.frac (88539025243) (1188050653019) := rfl
  have hInt4 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88539025243 : Int) * (88539025243 : Int) * (1411464354138872333814361 : Int) = (7839158990980591209049 : Int) * 1188050653019 * 1188050653019 := rfl
  have hBridge8 : (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogY) = N3.frac (7839158990980591209049) (1411464354138872333814361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P00LogY ^ 2) = (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogY) := pow_two q11EdgeS001G001082P00LogY
  have hBridge10 : (q11EdgeS001G001082P00LogY ^ 2) = N3.frac (7839158990980591209049) (1411464354138872333814361) := hBridge9.trans hBridge8
  have hInt11 : (1992231623004664013890804334674635313611609838321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2811963921059315486338861065013795529331306998061196312395454272437927881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61452413685871840884824434520284179619484401 : Int) * (7839158990980591209049 : Int) * (2811963921059315486338861065013795529331306998061196312395454272437927881 : Int) = (481735241263060974095329403384265406221199117272052283534585544649 : Int) * 1992231623004664013890804334674635313611609838321 * 1411464354138872333814361 := rfl
  have hBridge15 : (q11EdgeS001G001082P00LogP2 * (q11EdgeS001G001082P00LogY ^ 2)) = N3.frac (481735241263060974095329403384265406221199117272052283534585544649) (2811963921059315486338861065013795529331306998061196312395454272437927881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2811963921059315486338861065013795529331306998061196312395454272437927881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2811963921059315486338861065013795529331306998061196312395454272437927881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (481735241263060974095329403384265406221199117272052283534585544649 : Int) * 2811963921059315486338861065013795529331306998061196312395454272437927881 = (481735241263060974095329403384265406221199117272052283534585544649 : Int) * 2811963921059315486338861065013795529331306998061196312395454272437927881 := rfl
  have hBridge19 : (q11EdgeS001G001082P00LogP2 * (q11EdgeS001G001082P00LogY ^ 2)) = q11EdgeS001G001082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P00LogY ^ 2) 2 q11EdgeS001G001082P00LogP2 q11EdgeS001G001082P00LogP3 q11EdgeS001G001082P00LogP2_exact hBridge19
theorem q11EdgeS001G001082P00LogP4_exact : (q11EdgeS001G001082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G001082P00LogP4 := by
  have hBridge1 : q11EdgeS001G001082P00LogP4 = N3.frac (3776399147819528732669215284001847312373411635772423702960548535627975338944481082328801) (3968986839699797720926765081914141391327432982103033779364189364104607325221201053277039760099041) := rfl
  have hBridge2 : q11EdgeS001G001082P00LogP3 = N3.frac (481735241263060974095329403384265406221199117272052283534585544649) (2811963921059315486338861065013795529331306998061196312395454272437927881) := rfl
  have hBridge3 : q11EdgeS001G001082P00LogY = N3.frac (88539025243) (1188050653019) := rfl
  have hInt4 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88539025243 : Int) * (88539025243 : Int) * (1411464354138872333814361 : Int) = (7839158990980591209049 : Int) * 1188050653019 * 1188050653019 := rfl
  have hBridge8 : (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogY) = N3.frac (7839158990980591209049) (1411464354138872333814361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P00LogY ^ 2) = (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogY) := pow_two q11EdgeS001G001082P00LogY
  have hBridge10 : (q11EdgeS001G001082P00LogY ^ 2) = N3.frac (7839158990980591209049) (1411464354138872333814361) := hBridge9.trans hBridge8
  have hInt11 : (2811963921059315486338861065013795529331306998061196312395454272437927881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3968986839699797720926765081914141391327432982103033779364189364104607325221201053277039760099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (481735241263060974095329403384265406221199117272052283534585544649 : Int) * (7839158990980591209049 : Int) * (3968986839699797720926765081914141391327432982103033779364189364104607325221201053277039760099041 : Int) = (3776399147819528732669215284001847312373411635772423702960548535627975338944481082328801 : Int) * 2811963921059315486338861065013795529331306998061196312395454272437927881 * 1411464354138872333814361 := rfl
  have hBridge15 : (q11EdgeS001G001082P00LogP3 * (q11EdgeS001G001082P00LogY ^ 2)) = N3.frac (3776399147819528732669215284001847312373411635772423702960548535627975338944481082328801) (3968986839699797720926765081914141391327432982103033779364189364104607325221201053277039760099041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3968986839699797720926765081914141391327432982103033779364189364104607325221201053277039760099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3968986839699797720926765081914141391327432982103033779364189364104607325221201053277039760099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3776399147819528732669215284001847312373411635772423702960548535627975338944481082328801 : Int) * 3968986839699797720926765081914141391327432982103033779364189364104607325221201053277039760099041 = (3776399147819528732669215284001847312373411635772423702960548535627975338944481082328801 : Int) * 3968986839699797720926765081914141391327432982103033779364189364104607325221201053277039760099041 := rfl
  have hBridge19 : (q11EdgeS001G001082P00LogP3 * (q11EdgeS001G001082P00LogY ^ 2)) = q11EdgeS001G001082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P00LogY ^ 2) 3 q11EdgeS001G001082P00LogP3 q11EdgeS001G001082P00LogP4 q11EdgeS001G001082P00LogP3_exact hBridge19
theorem q11EdgeS001G001082P00LogP5_exact : (q11EdgeS001G001082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G001082P00LogP5 := by
  have hBridge1 : q11EdgeS001G001082P00LogP5 = N3.frac (29603793333160901368479150641849985055720809424725735758835319446298568103084608777506274775077697081144520249) (5602083446282559009406164778551650423254630656140540817539049269596101291960804341811746565325610198850971510806668127801) := rfl
  have hBridge2 : q11EdgeS001G001082P00LogP4 = N3.frac (3776399147819528732669215284001847312373411635772423702960548535627975338944481082328801) (3968986839699797720926765081914141391327432982103033779364189364104607325221201053277039760099041) := rfl
  have hBridge3 : q11EdgeS001G001082P00LogY = N3.frac (88539025243) (1188050653019) := rfl
  have hInt4 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88539025243 : Int) * (88539025243 : Int) * (1411464354138872333814361 : Int) = (7839158990980591209049 : Int) * 1188050653019 * 1188050653019 := rfl
  have hBridge8 : (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogY) = N3.frac (7839158990980591209049) (1411464354138872333814361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P00LogY ^ 2) = (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogY) := pow_two q11EdgeS001G001082P00LogY
  have hBridge10 : (q11EdgeS001G001082P00LogY ^ 2) = N3.frac (7839158990980591209049) (1411464354138872333814361) := hBridge9.trans hBridge8
  have hInt11 : (3968986839699797720926765081914141391327432982103033779364189364104607325221201053277039760099041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5602083446282559009406164778551650423254630656140540817539049269596101291960804341811746565325610198850971510806668127801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3776399147819528732669215284001847312373411635772423702960548535627975338944481082328801 : Int) * (7839158990980591209049 : Int) * (5602083446282559009406164778551650423254630656140540817539049269596101291960804341811746565325610198850971510806668127801 : Int) = (29603793333160901368479150641849985055720809424725735758835319446298568103084608777506274775077697081144520249 : Int) * 3968986839699797720926765081914141391327432982103033779364189364104607325221201053277039760099041 * 1411464354138872333814361 := rfl
  have hBridge15 : (q11EdgeS001G001082P00LogP4 * (q11EdgeS001G001082P00LogY ^ 2)) = N3.frac (29603793333160901368479150641849985055720809424725735758835319446298568103084608777506274775077697081144520249) (5602083446282559009406164778551650423254630656140540817539049269596101291960804341811746565325610198850971510806668127801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5602083446282559009406164778551650423254630656140540817539049269596101291960804341811746565325610198850971510806668127801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5602083446282559009406164778551650423254630656140540817539049269596101291960804341811746565325610198850971510806668127801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29603793333160901368479150641849985055720809424725735758835319446298568103084608777506274775077697081144520249 : Int) * 5602083446282559009406164778551650423254630656140540817539049269596101291960804341811746565325610198850971510806668127801 = (29603793333160901368479150641849985055720809424725735758835319446298568103084608777506274775077697081144520249 : Int) * 5602083446282559009406164778551650423254630656140540817539049269596101291960804341811746565325610198850971510806668127801 := rfl
  have hBridge19 : (q11EdgeS001G001082P00LogP4 * (q11EdgeS001G001082P00LogY ^ 2)) = q11EdgeS001G001082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P00LogY ^ 2) 4 q11EdgeS001G001082P00LogP4 q11EdgeS001G001082P00LogP5 q11EdgeS001G001082P00LogP4_exact hBridge19
theorem q11EdgeS001G001082P00LogP6_exact : (q11EdgeS001G001082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G001082P00LogP6 := by
  have hBridge1 : q11EdgeS001G001082P00LogP6 = N3.frac (232068842674779564576217610319394189567159715355787329906219089749955661749353011752862426671938592839028274912899471881667972533201) (7907141093339280256086409717020472405131833647081913180842008002063275002358696349992173743165450475910658183421295428067760630930496092957150161) := rfl
  have hBridge2 : q11EdgeS001G001082P00LogP5 = N3.frac (29603793333160901368479150641849985055720809424725735758835319446298568103084608777506274775077697081144520249) (5602083446282559009406164778551650423254630656140540817539049269596101291960804341811746565325610198850971510806668127801) := rfl
  have hBridge3 : q11EdgeS001G001082P00LogY = N3.frac (88539025243) (1188050653019) := rfl
  have hInt4 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88539025243 : Int) * (88539025243 : Int) * (1411464354138872333814361 : Int) = (7839158990980591209049 : Int) * 1188050653019 * 1188050653019 := rfl
  have hBridge8 : (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogY) = N3.frac (7839158990980591209049) (1411464354138872333814361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P00LogY ^ 2) = (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogY) := pow_two q11EdgeS001G001082P00LogY
  have hBridge10 : (q11EdgeS001G001082P00LogY ^ 2) = N3.frac (7839158990980591209049) (1411464354138872333814361) := hBridge9.trans hBridge8
  have hInt11 : (5602083446282559009406164778551650423254630656140540817539049269596101291960804341811746565325610198850971510806668127801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7907141093339280256086409717020472405131833647081913180842008002063275002358696349992173743165450475910658183421295428067760630930496092957150161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29603793333160901368479150641849985055720809424725735758835319446298568103084608777506274775077697081144520249 : Int) * (7839158990980591209049 : Int) * (7907141093339280256086409717020472405131833647081913180842008002063275002358696349992173743165450475910658183421295428067760630930496092957150161 : Int) = (232068842674779564576217610319394189567159715355787329906219089749955661749353011752862426671938592839028274912899471881667972533201 : Int) * 5602083446282559009406164778551650423254630656140540817539049269596101291960804341811746565325610198850971510806668127801 * 1411464354138872333814361 := rfl
  have hBridge15 : (q11EdgeS001G001082P00LogP5 * (q11EdgeS001G001082P00LogY ^ 2)) = N3.frac (232068842674779564576217610319394189567159715355787329906219089749955661749353011752862426671938592839028274912899471881667972533201) (7907141093339280256086409717020472405131833647081913180842008002063275002358696349992173743165450475910658183421295428067760630930496092957150161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7907141093339280256086409717020472405131833647081913180842008002063275002358696349992173743165450475910658183421295428067760630930496092957150161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7907141093339280256086409717020472405131833647081913180842008002063275002358696349992173743165450475910658183421295428067760630930496092957150161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (232068842674779564576217610319394189567159715355787329906219089749955661749353011752862426671938592839028274912899471881667972533201 : Int) * 7907141093339280256086409717020472405131833647081913180842008002063275002358696349992173743165450475910658183421295428067760630930496092957150161 = (232068842674779564576217610319394189567159715355787329906219089749955661749353011752862426671938592839028274912899471881667972533201 : Int) * 7907141093339280256086409717020472405131833647081913180842008002063275002358696349992173743165450475910658183421295428067760630930496092957150161 := rfl
  have hBridge19 : (q11EdgeS001G001082P00LogP5 * (q11EdgeS001G001082P00LogY ^ 2)) = q11EdgeS001G001082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P00LogY ^ 2) 5 q11EdgeS001G001082P00LogP5 q11EdgeS001G001082P00LogP6 q11EdgeS001G001082P00LogP5_exact hBridge19
def q11EdgeS001G001082P00LogPositive : QI := ⟨((844216277527 : Rat) / 549755813888), ((105527034691 : Rat) / 68719476736)⟩
theorem q11EdgeS001G001082P00LogPositive_exact : logPos q11EdgeS001G001082P00LogArgument q11EdgeS001G001082P00LogK = q11EdgeS001G001082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G001082P00LogArgument q11EdgeS001G001082P00LogK q11EdgeS001G001082P00LogDown q11EdgeS001G001082P00LogUp q11EdgeS001G001082P00LogY q11EdgeS001G001082P00LogH0 q11EdgeS001G001082P00LogP6 q11EdgeS001G001082P00LogPositive
    q11EdgeS001G001082P00LogDown_exact q11EdgeS001G001082P00LogUp_exact q11EdgeS001G001082P00LogY_exact q11EdgeS001G001082P00LogH0_exact q11EdgeS001G001082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P00LogDown = N3.frac (638294839131) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G001082P00LogUp = N3.frac (1276589678263) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G001082P00LogY = N3.frac (88539025243) (1188050653019) := rfl
  have hBridge7 : q11EdgeS001G001082P00LogH0 = N3.frac (19447275484555592348297402782888062559677794567494126454063606264171447856983666749554877137819853984665705677221991523225868) (19411219141369066967592360957681468716577295223526973932772805719150490976644187044377701848853239339018616284945105062830465) := rfl
  have hBridge8 : q11EdgeS001G001082P00LogP6 = N3.frac (232068842674779564576217610319394189567159715355787329906219089749955661749353011752862426671938592839028274912899471881667972533201) (7907141093339280256086409717020472405131833647081913180842008002063275002358696349992173743165450475910658183421295428067760630930496092957150161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (638294839131 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 638294839130 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G001082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1188050653019 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1188050653018 rfl
  have hInt15 : (0 : Int) * 1188050653019 ≤ (88539025243 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88539025243 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G001082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19411219141369066967592360957681468716577295223526973932772805719150490976644187044377701848853239339018616284945105062830465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23061511576798432488534846545969429132924675420899970953191722440001558718736593495283308214012574633014567003926819848463296967737423835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88539025243 : Int) * (19447275484555592348297402782888062559677794567494126454063606264171447856983666749554877137819853984665705677221991523225868 : Int) * (23061511576798432488534846545969429132924675420899970953191722440001558718736593495283308214012574633014567003926819848463296967737423835 : Int) = (1721842815034642647562721393065464619414675447157930729370571714951088748289335124177539025919195641934891049871966317589627147642585924 : Int) * 1188050653019 * 19411219141369066967592360957681468716577295223526973932772805719150490976644187044377701848853239339018616284945105062830465 := rfl
  have hBridge21 : (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogH0) = N3.frac (1721842815034642647562721393065464619414675447157930729370571714951088748289335124177539025919195641934891049871966317589627147642585924) (23061511576798432488534846545969429132924675420899970953191722440001558718736593495283308214012574633014567003926819848463296967737423835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (23061511576798432488534846545969429132924675420899970953191722440001558718736593495283308214012574633014567003926819848463296967737423835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23061511576798432488534846545969429132924675420899970953191722440001558718736593495283308214012574633014567003926819848463296967737423835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1721842815034642647562721393065464619414675447157930729370571714951088748289335124177539025919195641934891049871966317589627147642585924 : Int) * (23061511576798432488534846545969429132924675420899970953191722440001558718736593495283308214012574633014567003926819848463296967737423835 : Int) = (3443685630069285295125442786130929238829350894315861458741143429902177496578670248355078051838391283869782099743932635179254295285171848 : Int) * 1 * 23061511576798432488534846545969429132924675420899970953191722440001558718736593495283308214012574633014567003926819848463296967737423835 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogH0)) = N3.frac (3443685630069285295125442786130929238829350894315861458741143429902177496578670248355078051838391283869782099743932635179254295285171848) (23061511576798432488534846545969429132924675420899970953191722440001558718736593495283308214012574633014567003926819848463296967737423835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7907141093339280256086409717020472405131833647081913180842008002063275002358696349992173743165450475910658183421295428067760630930496092957150161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9394084139455101539566912613597359239908744491200543338283211047118497365910027963881733791107019026064961783515766312906822158957955332839370375561290986059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88539025243 : Int) * (232068842674779564576217610319394189567159715355787329906219089749955661749353011752862426671938592839028274912899471881667972533201 : Int) * (9394084139455101539566912613597359239908744491200543338283211047118497365910027963881733791107019026064961783515766312906822158957955332839370375561290986059 : Int) = (20547149119696103507474279597529979442554281281698749128706300810059806893756735846504762072613007551120623468103949967252369329061713994592843 : Int) * 1188050653019 * 7907141093339280256086409717020472405131833647081913180842008002063275002358696349992173743165450475910658183421295428067760630930496092957150161 := rfl
  have hBridge31 : (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogP6) = N3.frac (20547149119696103507474279597529979442554281281698749128706300810059806893756735846504762072613007551120623468103949967252369329061713994592843) (9394084139455101539566912613597359239908744491200543338283211047118497365910027963881733791107019026064961783515766312906822158957955332839370375561290986059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1188050653019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (88539025243 : Int) * (88539025243 : Int) * (1411464354138872333814361 : Int) = (7839158990980591209049 : Int) * 1188050653019 * 1188050653019 := rfl
  have hBridge36 : (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogY) = N3.frac (7839158990980591209049) (1411464354138872333814361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G001082P00LogY ^ 2) = (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogY) := pow_two q11EdgeS001G001082P00LogY
  have hBridge38 : (q11EdgeS001G001082P00LogY ^ 2) = N3.frac (7839158990980591209049) (1411464354138872333814361) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1411464354138872333814361 - (7839158990980591209049 : Int) * 1) * (1411464354138872333814361 : Int) = (1403625195147891742605312 : Int) * 1 * 1411464354138872333814361 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G001082P00LogY ^ 2)) = N3.frac (1403625195147891742605312) (1411464354138872333814361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9394084139455101539566912613597359239908744491200543338283211047118497365910027963881733791107019026064961783515766312906822158957955332839370375561290986059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1411464354138872333814361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9341910155090639079832425947057790095418812537841285914793202979112782443330825423862693054677548028521582505843943110353517306457060440673749913040561635328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1403625195147891742605312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (20547149119696103507474279597529979442554281281698749128706300810059806893756735846504762072613007551120623468103949967252369329061713994592843 : Int) * 1411464354138872333814361 * (9341910155090639079832425947057790095418812537841285914793202979112782443330825423862693054677548028521582505843943110353517306457060440673749913040561635328 : Int) = (20547149119696103507474279597529979442554281281698749128706300810059806893756735846504762072613007551120623468103949967252369329061713994592843 : Int) * 9394084139455101539566912613597359239908744491200543338283211047118497365910027963881733791107019026064961783515766312906822158957955332839370375561290986059 * (1403625195147891742605312 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogP6) / ((1 : Rat) - (q11EdgeS001G001082P00LogY ^ 2))) = N3.frac (20547149119696103507474279597529979442554281281698749128706300810059806893756735846504762072613007551120623468103949967252369329061713994592843) (9341910155090639079832425947057790095418812537841285914793202979112782443330825423862693054677548028521582505843943110353517306457060440673749913040561635328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9341910155090639079832425947057790095418812537841285914793202979112782443330825423862693054677548028521582505843943110353517306457060440673749913040561635328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4670955077545319539916212973528895047709406268920642957396601489556391221665412711931346527338774014260791252921971555176758653228530220336874956520280817664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (20547149119696103507474279597529979442554281281698749128706300810059806893756735846504762072613007551120623468103949967252369329061713994592843 : Int) * (4670955077545319539916212973528895047709406268920642957396601489556391221665412711931346527338774014260791252921971555176758653228530220336874956520280817664 : Int) = (20547149119696103507474279597529979442554281281698749128706300810059806893756735846504762072613007551120623468103949967252369329061713994592843 : Int) * 1 * 9341910155090639079832425947057790095418812537841285914793202979112782443330825423862693054677548028521582505843943110353517306457060440673749913040561635328 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogP6) / ((1 : Rat) - (q11EdgeS001G001082P00LogY ^ 2)))) = N3.frac (20547149119696103507474279597529979442554281281698749128706300810059806893756735846504762072613007551120623468103949967252369329061713994592843) (4670955077545319539916212973528895047709406268920642957396601489556391221665412711931346527338774014260791252921971555176758653228530220336874956520280817664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G001082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G001082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G001082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G001082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1276589678263 : Int) * 549755813888 - (638294839131 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G001082P00LogUp - q11EdgeS001G001082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1276589678262 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (638294839131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1276589678262 : Int) = (1 : Int) * 1099511627776 * (638294839131 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G001082P00LogUp - q11EdgeS001G001082P00LogDown) / q11EdgeS001G001082P00LogDown) = N3.frac (1) (1276589678262) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (23061511576798432488534846545969429132924675420899970953191722440001558718736593495283308214012574633014567003926819848463296967737423835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4670955077545319539916212973528895047709406268920642957396601489556391221665412711931346527338774014260791252921971555176758653228530220336874956520280817664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5394953114564844068603225984425873780104364240603342615793074720437631861023551682280705239076283986471213897124877146229156244478952404489090574780924344401920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3443685630069285295125442786130929238829350894315861458741143429902177496578670248355078051838391283869782099743932635179254295285171848 : Int) * 4670955077545319539916212973528895047709406268920642957396601489556391221665412711931346527338774014260791252921971555176758653228530220336874956520280817664 - (20547149119696103507474279597529979442554281281698749128706300810059806893756735846504762072613007551120623468103949967252369329061713994592843 : Int) * 23061511576798432488534846545969429132924675420899970953191722440001558718736593495283308214012574633014567003926819848463296967737423835) * (5394953114564844068603225984425873780104364240603342615793074720437631861023551682280705239076283986471213897124877146229156244478952404489090574780924344401920 : Int) = (805607319088974785492250184207774519058441154494613385725523737815327057521473512854914428909049828218585840230296084985507367251412268015731864946625771542431 : Int) * 23061511576798432488534846545969429132924675420899970953191722440001558718736593495283308214012574633014567003926819848463296967737423835 * 4670955077545319539916212973528895047709406268920642957396601489556391221665412711931346527338774014260791252921971555176758653228530220336874956520280817664 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogP6) / ((1 : Rat) - (q11EdgeS001G001082P00LogY ^ 2))))) = N3.frac (805607319088974785492250184207774519058441154494613385725523737815327057521473512854914428909049828218585840230296084985507367251412268015731864946625771542431) (5394953114564844068603225984425873780104364240603342615793074720437631861023551682280705239076283986471213897124877146229156244478952404489090574780924344401920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G001082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5394953114564844068603225984425873780104364240603342615793074720437631861023551682280705239076283986471213897124877146229156244478952404489090574780924344401920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (514502822357639700756380651896083238611637519893965016917521926921618639089923065403051875980022810599442853653419222472110390136618843506726319768993792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((805607319088974785492250184207774519058441154494613385725523737815327057521473512854914428909049828218585840230296084985507367251412268015731864946625771542431 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 5394953114564844068603225984425873780104364240603342615793074720437631861023551682280705239076283986471213897124877146229156244478952404489090574780924344401920) * (514502822357639700756380651896083238611637519893965016917521926921618639089923065403051875980022810599442853653419222472110390136618843506726319768993792000000000000000000000 : Int) = (790081062347069678700141369517478206271785940783592372671177671560861929757807553225737420728766886816886096983957834594177381248298532607136365360822615544013632507515137903 : Int) * 5394953114564844068603225984425873780104364240603342615793074720437631861023551682280705239076283986471213897124877146229156244478952404489090574780924344401920 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogP6) / ((1 : Rat) - (q11EdgeS001G001082P00LogY ^ 2))))) + ((q11EdgeS001G001082P00LogK : Rat) * L2.lo)) = N3.frac (790081062347069678700141369517478206271785940783592372671177671560861929757807553225737420728766886816886096983957834594177381248298532607136365360822615544013632507515137903) (514502822357639700756380651896083238611637519893965016917521926921618639089923065403051875980022810599442853653419222472110390136618843506726319768993792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (23061511576798432488534846545969429132924675420899970953191722440001558718736593495283308214012574633014567003926819848463296967737423835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4670955077545319539916212973528895047709406268920642957396601489556391221665412711931346527338774014260791252921971555176758653228530220336874956520280817664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5394953114564844068603225984425873780104364240603342615793074720437631861023551682280705239076283986471213897124877146229156244478952404489090574780924344401920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3443685630069285295125442786130929238829350894315861458741143429902177496578670248355078051838391283869782099743932635179254295285171848 : Int) * 4670955077545319539916212973528895047709406268920642957396601489556391221665412711931346527338774014260791252921971555176758653228530220336874956520280817664 + (20547149119696103507474279597529979442554281281698749128706300810059806893756735846504762072613007551120623468103949967252369329061713994592843 : Int) * 23061511576798432488534846545969429132924675420899970953191722440001558718736593495283308214012574633014567003926819848463296967737423835) * (5394953114564844068603225984425873780104364240603342615793074720437631861023551682280705239076283986471213897124877146229156244478952404489090574780924344401920 : Int) = (805607319089022249406716682206876784644311448747125686115284461925814369076344751008839006968855254218973576277739173625718687375836620988881997505953281009761 : Int) * 23061511576798432488534846545969429132924675420899970953191722440001558718736593495283308214012574633014567003926819848463296967737423835 * 4670955077545319539916212973528895047709406268920642957396601489556391221665412711931346527338774014260791252921971555176758653228530220336874956520280817664 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogP6) / ((1 : Rat) - (q11EdgeS001G001082P00LogY ^ 2))))) = N3.frac (805607319089022249406716682206876784644311448747125686115284461925814369076344751008839006968855254218973576277739173625718687375836620988881997505953281009761) (5394953114564844068603225984425873780104364240603342615793074720437631861023551682280705239076283986471213897124877146229156244478952404489090574780924344401920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5394953114564844068603225984425873780104364240603342615793074720437631861023551682280705239076283986471213897124877146229156244478952404489090574780924344401920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1276589678262 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5394953114564844068603225984425873780104364240603342615793074720437631861023551682280705239076283986471213897124877146229156244478952404489090574780924344401920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((805607319089022249406716682206876784644311448747125686115284461925814369076344751008839006968855254218973576277739173625718687375836620988881997505953281009761 : Int) * 1276589678262 + (1 : Int) * 5394953114564844068603225984425873780104364240603342615793074720437631861023551682280705239076283986471213897124877146229156244478952404489090574780924344401920) * (5394953114564844068603225984425873780104364240603342615793074720437631861023551682280705239076283986471213897124877146229156244478952404489090574780924344401920 : Int) = (805607319093248316095513467696895816574820985120104933806556159424750193916780634395974893112884614817752122495618929025119920221764451872413440812048892749921 : Int) * 5394953114564844068603225984425873780104364240603342615793074720437631861023551682280705239076283986471213897124877146229156244478952404489090574780924344401920 * 1276589678262 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogP6) / ((1 : Rat) - (q11EdgeS001G001082P00LogY ^ 2))))) + ((q11EdgeS001G001082P00LogUp - q11EdgeS001G001082P00LogDown) / q11EdgeS001G001082P00LogDown)) = N3.frac (805607319093248316095513467696895816574820985120104933806556159424750193916780634395974893112884614817752122495618929025119920221764451872413440812048892749921) (5394953114564844068603225984425873780104364240603342615793074720437631861023551682280705239076283986471213897124877146229156244478952404489090574780924344401920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G001082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5394953114564844068603225984425873780104364240603342615793074720437631861023551682280705239076283986471213897124877146229156244478952404489090574780924344401920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (514502822357639700756380651896083238611637519893965016917521926921618639089923065403051875980022810599442853653419222472110390136618843506726319768993792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((805607319093248316095513467696895816574820985120104933806556159424750193916780634395974893112884614817752122495618929025119920221764451872413440812048892749921 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 5394953114564844068603225984425873780104364240603342615793074720437631861023551682280705239076283986471213897124877146229156244478952404489090574780924344401920) * (514502822357639700756380651896083238611637519893965016917521926921618639089923065403051875980022810599442853653419222472110390136618843506726319768993792000000000000000000000 : Int) = (790081062347477234338841205267891241250040858175783620195557511466660824795162334470199980230975776774669575982473479813270225330616069738363847999599492567373711428791406737 : Int) * 5394953114564844068603225984425873780104364240603342615793074720437631861023551682280705239076283986471213897124877146229156244478952404489090574780924344401920 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogP6) / ((1 : Rat) - (q11EdgeS001G001082P00LogY ^ 2))))) + ((q11EdgeS001G001082P00LogUp - q11EdgeS001G001082P00LogDown) / q11EdgeS001G001082P00LogDown)) + ((q11EdgeS001G001082P00LogK : Rat) * L2.hi)) = N3.frac (790081062347477234338841205267891241250040858175783620195557511466660824795162334470199980230975776774669575982473479813270225330616069738363847999599492567373711428791406737) (514502822357639700756380651896083238611637519893965016917521926921618639089923065403051875980022810599442853653419222472110390136618843506726319768993792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (514502822357639700756380651896083238611637519893965016917521926921618639089923065403051875980022810599442853653419222472110390136618843506726319768993792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1688432555054 : Int) * 514502822357639700756380651896083238611637519893965016917521926921618639089923065403051875980022810599442853653419222472110390136618843506726319768993792000000000000000000000 ≤ (790081062347069678700141369517478206271785940783592372671177671560861929757807553225737420728766886816886096983957834594177381248298532607136365360822615544013632507515137903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 414049366441992525166397996385766680140085959600696602450775453606473709415481753184399551662776995511266491608736554085544346680220869209916321968044082672637828688645193728 rfl
  have hInt114 : (790081062347069678700141369517478206271785940783592372671177671560861929757807553225737420728766886816886096983957834594177381248298532607136365360822615544013632507515137903 : Int) * 1099511627776 < ((1688432555054 : Int)+1) * 514502822357639700756380651896083238611637519893965016917521926921618639089923065403051875980022810599442853653419222472110390136618843506726319768993792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100453455915647175589982655510316558471551560293268414466746473315144929674441312218652324317245815088176362044682668386566043456397974296809997800949709327362171311354806271 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogP6) / ((1 : Rat) - (q11EdgeS001G001082P00LogY ^ 2))))) + ((q11EdgeS001G001082P00LogK : Rat) * L2.lo))) = N3.frac (1688432555054) 1099511627776 := root129_rdn_cert (1688432555054 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (514502822357639700756380651896083238611637519893965016917521926921618639089923065403051875980022810599442853653419222472110390136618843506726319768993792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1688432555056 : Int)-1) * 514502822357639700756380651896083238611637519893965016917521926921618639089923065403051875980022810599442853653419222472110390136618843506726319768993792000000000000000000000 < (790081062347477234338841205267891241250040858175783620195557511466660824795162334470199980230975776774669575982473479813270225330616069738363847999599492567373711428791406737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347658707800496570610491897759172427293059996737739605276479110908978921640982472342300540743327099530071000603002482635758146210852782811533875823464242380934333759762726911 rfl
  have hInt118 : (790081062347477234338841205267891241250040858175783620195557511466660824795162334470199980230975776774669575982473479813270225330616069738363847999599492567373711428791406737 : Int) * 1099511627776 ≤ (1688432555056 : Int) * 514502822357639700756380651896083238611637519893965016917521926921618639089923065403051875980022810599442853653419222472110390136618843506726319768993792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166844114557143130145888754136910811318577523156225411641042816012639717448940593060751335236695711069371853050416739836352243925766060695192443945529549619065666240237273088 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogP6) / ((1 : Rat) - (q11EdgeS001G001082P00LogY ^ 2))))) + ((q11EdgeS001G001082P00LogUp - q11EdgeS001G001082P00LogDown) / q11EdgeS001G001082P00LogDown)) + ((q11EdgeS001G001082P00LogK : Rat) * L2.hi))) = N3.frac (1688432555056) 1099511627776 := root129_rup_cert (1688432555056 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G001082P00LogPositive.lo = N3.frac (844216277527) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G001082P00LogPositive.hi = N3.frac (105527034691) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1688432555054 : Int) * 549755813888 = (844216277527 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogP6) / ((1 : Rat) - (q11EdgeS001G001082P00LogY ^ 2))))) + ((q11EdgeS001G001082P00LogK : Rat) * L2.lo))) = q11EdgeS001G001082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1688432555056 : Int) * 68719476736 = (105527034691 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G001082P00LogY * q11EdgeS001G001082P00LogP6) / ((1 : Rat) - (q11EdgeS001G001082P00LogY ^ 2))))) + ((q11EdgeS001G001082P00LogUp - q11EdgeS001G001082P00LogDown) / q11EdgeS001G001082P00LogDown)) + ((q11EdgeS001G001082P00LogK : Rat) * L2.hi))) = q11EdgeS001G001082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G001082P00LogValue : QI := ⟨((844216277527 : Rat) / 549755813888), ((105527034691 : Rat) / 68719476736)⟩
theorem q11EdgeS001G001082P00LogValue_exact : logI q11EdgeS001G001082P00LogArgument = q11EdgeS001G001082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G001082P00LogArgument q11EdgeS001G001082P00LogK q11EdgeS001G001082P00LogPositive q11EdgeS001G001082P00LogValue q11EdgeS001G001082P00LogK_exact q11EdgeS001G001082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P00LogArgument = N3.frac (186145117319005809805284953514236169952081) (40081148318636128665559733340702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40081148318636128665559733340702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40081148318636128665559733340702024999999 rfl
  have hInt7 : (0 : Int) * 40081148318636128665559733340702025000000 < (186145117319005809805284953514236169952081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186145117319005809805284953514236169952080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G001082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082P00LogPositive.lo = N3.frac (844216277527) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G001082P00LogPositive.hi = N3.frac (105527034691) (68719476736) := rfl
  have hBridge11 : q11EdgeS001G001082P00LogValue.lo = N3.frac (844216277527) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G001082P00LogValue.hi = N3.frac (105527034691) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (844216277527 : Int) * 549755813888 = (844216277527 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G001082P00LogPositive.lo = q11EdgeS001G001082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (105527034691 : Int) * 68719476736 = (105527034691 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS001G001082P00LogPositive.hi = q11EdgeS001G001082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G001082P00AtanMagnitude : Rat := ((431198852242627632759 : Rat) / 14583111590000000000)
def q11EdgeS001G001082P00AtanReduced : Rat := ((14583111590000000000 : Rat) / 431198852242627632759)
def q11EdgeS001G001082P00AtanRatio : Rat := ((14583111590000000000 : Rat) / 431198852242627632759)
def q11EdgeS001G001082P00AtanDown : Rat := ((37185397593 : Rat) / 1099511627776)
def q11EdgeS001G001082P00AtanUp : Rat := ((18592698797 : Rat) / 549755813888)
def q11EdgeS001G001082P00AtanIndex : Nat := 0
theorem q11EdgeS001G001082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G001082P00AtanArgument = q11EdgeS001G001082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G001082P00AtanArgument = N3.frac (431198852242627632759) (14583111590000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt5 : (0 : Int) * 14583111590000000000 ≤ (431198852242627632759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 431198852242627632759 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G001082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G001082P00AtanMagnitude = N3.frac (431198852242627632759) (14583111590000000000) := rfl
  have hInt8 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (431198852242627632759 : Int) * 14583111590000000000 = (431198852242627632759 : Int) * 14583111590000000000 := rfl
  have hBridge11 : q11EdgeS001G001082P00AtanArgument = q11EdgeS001G001082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G001082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G001082P00AtanMagnitude = q11EdgeS001G001082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G001082P00AtanMagnitude = N3.frac (431198852242627632759) (14583111590000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt5 : (1 : Int) * 14583111590000000000 < (431198852242627632759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 416615740652627632758 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G001082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (431198852242627632759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (431198852242627632759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 14583111590000000000 * (431198852242627632759 : Int) = (14583111590000000000 : Int) * 1 * (431198852242627632759 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G001082P00AtanMagnitude) = N3.frac (14583111590000000000) (431198852242627632759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G001082P00AtanReduced = N3.frac (14583111590000000000) (431198852242627632759) := rfl
  have hInt14 : (431198852242627632759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (431198852242627632759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14583111590000000000 : Int) * 431198852242627632759 = (14583111590000000000 : Int) * 431198852242627632759 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G001082P00AtanMagnitude) = q11EdgeS001G001082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G001082P00AtanIndex_exact : atIdx q11EdgeS001G001082P00AtanReduced = q11EdgeS001G001082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G001082P00AtanReduced = N3.frac (14583111590000000000) (431198852242627632759) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (431198852242627632759 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 431198852242627632758 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (14583111590000000000 : Int) * 8 < (1 : Int) * 431198852242627632759 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314533959522627632758 rfl
  have hBridge13 : q11EdgeS001G001082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G001082P00AtanIndex]
theorem q11EdgeS001G001082P00AtanRatio_exact : (q11EdgeS001G001082P00AtanReduced - (q11EdgeS001G001082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G001082P00AtanReduced * ((q11EdgeS001G001082P00AtanIndex : Rat) / 4)) = q11EdgeS001G001082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G001082P00AtanReduced = N3.frac (14583111590000000000) (431198852242627632759) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G001082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G001082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G001082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G001082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (431198852242627632759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (431198852242627632759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14583111590000000000 : Int) * 1 - (0 : Int) * 431198852242627632759) * (431198852242627632759 : Int) = (14583111590000000000 : Int) * 431198852242627632759 * 1 := rfl
  have hBridge16 : (q11EdgeS001G001082P00AtanReduced - ((q11EdgeS001G001082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (14583111590000000000) (431198852242627632759) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (431198852242627632759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14583111590000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 431198852242627632759 * 1 := rfl
  have hBridge22 : (q11EdgeS001G001082P00AtanReduced * ((q11EdgeS001G001082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G001082P00AtanReduced * ((q11EdgeS001G001082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (431198852242627632759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (431198852242627632759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (14583111590000000000 : Int) * 1 * (431198852242627632759 : Int) = (14583111590000000000 : Int) * 431198852242627632759 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082P00AtanReduced - ((q11EdgeS001G001082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082P00AtanReduced * ((q11EdgeS001G001082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14583111590000000000) (431198852242627632759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G001082P00AtanRatio = N3.frac (14583111590000000000) (431198852242627632759) := rfl
  have hInt35 : (431198852242627632759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (431198852242627632759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (14583111590000000000 : Int) * 431198852242627632759 = (14583111590000000000 : Int) * 431198852242627632759 := rfl
  have hBridge38 : ((q11EdgeS001G001082P00AtanReduced - ((q11EdgeS001G001082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082P00AtanReduced * ((q11EdgeS001G001082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G001082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G001082P00AtanDown_exact : rdn q11EdgeS001G001082P00AtanRatio = q11EdgeS001G001082P00AtanDown := by
  have hBridge1 : q11EdgeS001G001082P00AtanRatio = N3.frac (14583111590000000000) (431198852242627632759) := rfl
  have hInt2 : 0 < (431198852242627632759 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (37185397593 : Int) * 431198852242627632759 ≤ (14583111590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72583296648193450913 rfl
  have hInt4 : (14583111590000000000 : Int) * 1099511627776 < ((37185397593 : Int)+1) * 431198852242627632759 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 358615555594434181845 rfl
  have hBridge5 : (rdn q11EdgeS001G001082P00AtanRatio) = N3.frac (37185397593) 1099511627776 := root129_rdn_cert (37185397593 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082P00AtanDown = N3.frac (37185397593) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37185397593 : Int) * 1099511627776 = (37185397593 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G001082P00AtanRatio) = q11EdgeS001G001082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G001082P00AtanUp_exact : rup q11EdgeS001G001082P00AtanRatio = q11EdgeS001G001082P00AtanUp := by
  have hBridge1 : q11EdgeS001G001082P00AtanRatio = N3.frac (14583111590000000000) (431198852242627632759) := rfl
  have hInt2 : 0 < (431198852242627632759 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((37185397594 : Int)-1) * 431198852242627632759 < (14583111590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72583296648193450912 rfl
  have hInt4 : (14583111590000000000 : Int) * 1099511627776 ≤ (37185397594 : Int) * 431198852242627632759 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 358615555594434181846 rfl
  have hBridge5 : (rup q11EdgeS001G001082P00AtanRatio) = N3.frac (37185397594) 1099511627776 := root129_rup_cert (37185397594 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082P00AtanUp = N3.frac (18592698797) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37185397594 : Int) * 549755813888 = (18592698797 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G001082P00AtanRatio) = q11EdgeS001G001082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G001082P00AtanH0 : Rat := ((993787424804986129972914312550088029791843365455715896851120659586856669305183191676112790685902938691646252560705182847437 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G001082P00AtanH1 : Rat := ((821791110050775548017182953626307459303948842922723715752589424800823283089353919399446982438768681 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G001082P00AtanH2 : Rat := ((135936173443824309676621820726924723097542113409503773663854409077179445357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G001082P00AtanH3 : Rat := ((16062229527938358674900280159314075487576724933671 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G001082P00AtanH4 : Rat := ((13285739231613575510025095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G001082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082P00AtanP1 : Rat := ((1382753794149490193649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G001082P00AtanP2 : Rat := ((1912008055234810700890246226609215519935201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G001082P00AtanP3 : Rat := ((2643836392820322511963286887280016840665184981625683417421738449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G001082P00AtanP4 : Rat := ((3655774803282802928059828977672919502771710169453753714158424459332769287043238910401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G001082P00AtanP5 : Rat := ((5055036479795401887008918668495538783244322186533092601264697185484281305676107451456942262746017250243249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G001082P00AtanP6 : Rat := ((6989870872001174685283715504688377793748719460586793061096668344399420427352301797884869607241830377206614334879063785364925601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G001082P00AtanH6_exact : hsum (-q11EdgeS001G001082P00AtanDown ^ 2) 6 0 = q11EdgeS001G001082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G001082P00AtanDown = N3.frac (37185397593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37185397593 : Int) * (37185397593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1382753794149490193649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanDown) = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P00AtanDown ^ 2) = (q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanDown) := pow_two q11EdgeS001G001082P00AtanDown
  have hBridge8 : (q11EdgeS001G001082P00AtanDown ^ 2) = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P00AtanDown ^ 2)) = N3.frac (-1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G001082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G001082P00AtanH5_exact : hsum (-q11EdgeS001G001082P00AtanDown ^ 2) 5 1 = q11EdgeS001G001082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G001082P00AtanDown = N3.frac (37185397593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37185397593 : Int) * (37185397593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1382753794149490193649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanDown) = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P00AtanDown ^ 2) = (q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanDown) := pow_two q11EdgeS001G001082P00AtanDown
  have hBridge8 : (q11EdgeS001G001082P00AtanDown ^ 2) = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P00AtanDown ^ 2)) = N3.frac (-1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1382753794149490193649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P00AtanDown ^ 2)) * q11EdgeS001G001082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082P00AtanDown ^ 2)) * q11EdgeS001G001082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082P00AtanDown ^ 2)) * q11EdgeS001G001082P00AtanH6)) = q11EdgeS001G001082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P00AtanDown ^ 2) 5 0 q11EdgeS001G001082P00AtanH6 q11EdgeS001G001082P00AtanH5 q11EdgeS001G001082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c8804336058b308a : q11EdgeS001G001082P00AtanH4 = N3.frac (13285739231613575510025095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G001082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P00AtanH4_exact : hsum (-q11EdgeS001G001082P00AtanDown ^ 2) 4 2 = q11EdgeS001G001082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G001082P00AtanDown = N3.frac (37185397593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37185397593 : Int) * (37185397593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1382753794149490193649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanDown) = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P00AtanDown ^ 2) = (q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanDown) := pow_two q11EdgeS001G001082P00AtanDown
  have hBridge8 : (q11EdgeS001G001082P00AtanDown ^ 2) = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P00AtanDown ^ 2)) = N3.frac (-1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P00AtanH4 = N3.frac (13285739231613575510025095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c8804336058b308a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1382753794149490193649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1382753794149490193649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P00AtanDown ^ 2)) * q11EdgeS001G001082P00AtanH5) = N3.frac (-1382753794149490193649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1382753794149490193649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13285739231613575510025095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082P00AtanDown ^ 2)) * q11EdgeS001G001082P00AtanH5)) = N3.frac (13285739231613575510025095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13285739231613575510025095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13285739231613575510025095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082P00AtanDown ^ 2)) * q11EdgeS001G001082P00AtanH5)) = q11EdgeS001G001082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P00AtanDown ^ 2) 4 1 q11EdgeS001G001082P00AtanH5 q11EdgeS001G001082P00AtanH4 q11EdgeS001G001082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f48a5615c002bdc9 : q11EdgeS001G001082P00AtanH3 = N3.frac (16062229527938358674900280159314075487576724933671) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G001082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P00AtanH3_exact : hsum (-q11EdgeS001G001082P00AtanDown ^ 2) 3 3 = q11EdgeS001G001082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G001082P00AtanDown = N3.frac (37185397593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37185397593 : Int) * (37185397593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1382753794149490193649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanDown) = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P00AtanDown ^ 2) = (q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanDown) := pow_two q11EdgeS001G001082P00AtanDown
  have hBridge8 : (q11EdgeS001G001082P00AtanDown ^ 2) = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P00AtanDown ^ 2)) = N3.frac (-1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P00AtanH3 = N3.frac (16062229527938358674900280159314075487576724933671) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f48a5615c002bdc9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P00AtanH4 = N3.frac (13285739231613575510025095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c8804336058b308a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1382753794149490193649 : Int) * (13285739231613575510025095 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2041211814510489334321857223576818376933291295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P00AtanDown ^ 2)) * q11EdgeS001G001082P00AtanH4) = N3.frac (-2041211814510489334321857223576818376933291295) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2041211814510489334321857223576818376933291295 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16062229527938358674900280159314075487576724933671 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082P00AtanDown ^ 2)) * q11EdgeS001G001082P00AtanH4)) = N3.frac (16062229527938358674900280159314075487576724933671) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16062229527938358674900280159314075487576724933671 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16062229527938358674900280159314075487576724933671 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082P00AtanDown ^ 2)) * q11EdgeS001G001082P00AtanH4)) = q11EdgeS001G001082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P00AtanDown ^ 2) 3 2 q11EdgeS001G001082P00AtanH4 q11EdgeS001G001082P00AtanH3 q11EdgeS001G001082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_898526534b4a5364 : q11EdgeS001G001082P00AtanH2 = N3.frac (135936173443824309676621820726924723097542113409503773663854409077179445357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G001082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P00AtanH2_exact : hsum (-q11EdgeS001G001082P00AtanDown ^ 2) 2 4 = q11EdgeS001G001082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G001082P00AtanDown = N3.frac (37185397593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37185397593 : Int) * (37185397593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1382753794149490193649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanDown) = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P00AtanDown ^ 2) = (q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanDown) := pow_two q11EdgeS001G001082P00AtanDown
  have hBridge8 : (q11EdgeS001G001082P00AtanDown ^ 2) = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P00AtanDown ^ 2)) = N3.frac (-1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P00AtanH2 = N3.frac (135936173443824309676621820726924723097542113409503773663854409077179445357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_898526534b4a5364
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P00AtanH3 = N3.frac (16062229527938358674900280159314075487576724933671) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f48a5615c002bdc9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1382753794149490193649 : Int) * (16062229527938358674900280159314075487576724933671 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-22210108822256740258417366056000524234829329983777222301853684470455479 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P00AtanDown ^ 2)) * q11EdgeS001G001082P00AtanH3) = N3.frac (-22210108822256740258417366056000524234829329983777222301853684470455479) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-22210108822256740258417366056000524234829329983777222301853684470455479 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135936173443824309676621820726924723097542113409503773663854409077179445357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082P00AtanDown ^ 2)) * q11EdgeS001G001082P00AtanH3)) = N3.frac (135936173443824309676621820726924723097542113409503773663854409077179445357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135936173443824309676621820726924723097542113409503773663854409077179445357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135936173443824309676621820726924723097542113409503773663854409077179445357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082P00AtanDown ^ 2)) * q11EdgeS001G001082P00AtanH3)) = q11EdgeS001G001082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P00AtanDown ^ 2) 2 3 q11EdgeS001G001082P00AtanH3 q11EdgeS001G001082P00AtanH2 q11EdgeS001G001082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_12be053bdc62c50e : q11EdgeS001G001082P00AtanH1 = N3.frac (821791110050775548017182953626307459303948842922723715752589424800823283089353919399446982438768681) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G001082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P00AtanH1_exact : hsum (-q11EdgeS001G001082P00AtanDown ^ 2) 1 5 = q11EdgeS001G001082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G001082P00AtanDown = N3.frac (37185397593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37185397593 : Int) * (37185397593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1382753794149490193649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanDown) = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P00AtanDown ^ 2) = (q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanDown) := pow_two q11EdgeS001G001082P00AtanDown
  have hBridge8 : (q11EdgeS001G001082P00AtanDown ^ 2) = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P00AtanDown ^ 2)) = N3.frac (-1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P00AtanH1 = N3.frac (821791110050775548017182953626307459303948842922723715752589424800823283089353919399446982438768681) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_12be053bdc62c50e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P00AtanH2 = N3.frac (135936173443824309676621820726924723097542113409503773663854409077179445357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_898526534b4a5364
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1382753794149490193649 : Int) * (135936173443824309676621820726924723097542113409503773663854409077179445357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-187966259591611234966801082990034939364132728195866892340531403577103778730897453131140343937693 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P00AtanDown ^ 2)) * q11EdgeS001G001082P00AtanH2) = N3.frac (-187966259591611234966801082990034939364132728195866892340531403577103778730897453131140343937693) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-187966259591611234966801082990034939364132728195866892340531403577103778730897453131140343937693 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821791110050775548017182953626307459303948842922723715752589424800823283089353919399446982438768681 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082P00AtanDown ^ 2)) * q11EdgeS001G001082P00AtanH2)) = N3.frac (821791110050775548017182953626307459303948842922723715752589424800823283089353919399446982438768681) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821791110050775548017182953626307459303948842922723715752589424800823283089353919399446982438768681 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821791110050775548017182953626307459303948842922723715752589424800823283089353919399446982438768681 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082P00AtanDown ^ 2)) * q11EdgeS001G001082P00AtanH2)) = q11EdgeS001G001082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P00AtanDown ^ 2) 1 4 q11EdgeS001G001082P00AtanH2 q11EdgeS001G001082P00AtanH1 q11EdgeS001G001082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_29df0683fe202443 : q11EdgeS001G001082P00AtanH0 = N3.frac (993787424804986129972914312550088029791843365455715896851120659586856669305183191676112790685902938691646252560705182847437) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G001082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P00AtanH0_exact : hsum (-q11EdgeS001G001082P00AtanDown ^ 2) 0 6 = q11EdgeS001G001082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G001082P00AtanDown = N3.frac (37185397593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37185397593 : Int) * (37185397593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1382753794149490193649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanDown) = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P00AtanDown ^ 2) = (q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanDown) := pow_two q11EdgeS001G001082P00AtanDown
  have hBridge8 : (q11EdgeS001G001082P00AtanDown ^ 2) = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P00AtanDown ^ 2)) = N3.frac (-1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P00AtanH0 = N3.frac (993787424804986129972914312550088029791843365455715896851120659586856669305183191676112790685902938691646252560705182847437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_29df0683fe202443
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P00AtanH1 = N3.frac (821791110050775548017182953626307459303948842922723715752589424800823283089353919399446982438768681) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_12be053bdc62c50e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1382753794149490193649 : Int) * (821791110050775548017182953626307459303948842922723715752589424800823283089353919399446982438768681 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-378778258473677044614568671071541825093364783535155588683192681292665171300668256300670326950126411176468648802602102323 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P00AtanDown ^ 2)) * q11EdgeS001G001082P00AtanH1) = N3.frac (-378778258473677044614568671071541825093364783535155588683192681292665171300668256300670326950126411176468648802602102323) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-378778258473677044614568671071541825093364783535155588683192681292665171300668256300670326950126411176468648802602102323 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993787424804986129972914312550088029791843365455715896851120659586856669305183191676112790685902938691646252560705182847437 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082P00AtanDown ^ 2)) * q11EdgeS001G001082P00AtanH1)) = N3.frac (993787424804986129972914312550088029791843365455715896851120659586856669305183191676112790685902938691646252560705182847437) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993787424804986129972914312550088029791843365455715896851120659586856669305183191676112790685902938691646252560705182847437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993787424804986129972914312550088029791843365455715896851120659586856669305183191676112790685902938691646252560705182847437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082P00AtanDown ^ 2)) * q11EdgeS001G001082P00AtanH1)) = q11EdgeS001G001082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P00AtanDown ^ 2) 0 5 q11EdgeS001G001082P00AtanH1 q11EdgeS001G001082P00AtanH0 q11EdgeS001G001082P00AtanH1_exact hBridge33
theorem q11EdgeS001G001082P00AtanP0_exact : (q11EdgeS001G001082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G001082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G001082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e1342f2e428f2081 : q11EdgeS001G001082P00AtanP1 = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G001082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P00AtanP1_exact : (q11EdgeS001G001082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G001082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G001082P00AtanP1 = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e1342f2e428f2081
  have hBridge2 : q11EdgeS001G001082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082P00AtanDown = N3.frac (37185397593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37185397593 : Int) * (37185397593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1382753794149490193649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanDown) = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P00AtanDown ^ 2) = (q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanDown) := pow_two q11EdgeS001G001082P00AtanDown
  have hBridge10 : (q11EdgeS001G001082P00AtanDown ^ 2) = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1382753794149490193649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1382753794149490193649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P00AtanP0 * (q11EdgeS001G001082P00AtanDown ^ 2)) = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1382753794149490193649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1382753794149490193649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P00AtanP0 * (q11EdgeS001G001082P00AtanDown ^ 2)) = q11EdgeS001G001082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P00AtanDown ^ 2) 0 q11EdgeS001G001082P00AtanP0 q11EdgeS001G001082P00AtanP1 q11EdgeS001G001082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_49f9a5587533445f : q11EdgeS001G001082P00AtanP2 = N3.frac (1912008055234810700890246226609215519935201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G001082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P00AtanP2_exact : (q11EdgeS001G001082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G001082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G001082P00AtanP2 = N3.frac (1912008055234810700890246226609215519935201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_49f9a5587533445f
  have hBridge2 : q11EdgeS001G001082P00AtanP1 = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e1342f2e428f2081
  have hBridge3 : q11EdgeS001G001082P00AtanDown = N3.frac (37185397593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37185397593 : Int) * (37185397593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1382753794149490193649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanDown) = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P00AtanDown ^ 2) = (q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanDown) := pow_two q11EdgeS001G001082P00AtanDown
  have hBridge10 : (q11EdgeS001G001082P00AtanDown ^ 2) = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1382753794149490193649 : Int) * (1382753794149490193649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1912008055234810700890246226609215519935201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P00AtanP1 * (q11EdgeS001G001082P00AtanDown ^ 2)) = N3.frac (1912008055234810700890246226609215519935201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1912008055234810700890246226609215519935201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1912008055234810700890246226609215519935201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P00AtanP1 * (q11EdgeS001G001082P00AtanDown ^ 2)) = q11EdgeS001G001082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P00AtanDown ^ 2) 1 q11EdgeS001G001082P00AtanP1 q11EdgeS001G001082P00AtanP2 q11EdgeS001G001082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_13a556a7c3a58e9d : q11EdgeS001G001082P00AtanP3 = N3.frac (2643836392820322511963286887280016840665184981625683417421738449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G001082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P00AtanP3_exact : (q11EdgeS001G001082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G001082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G001082P00AtanP3 = N3.frac (2643836392820322511963286887280016840665184981625683417421738449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_13a556a7c3a58e9d
  have hBridge2 : q11EdgeS001G001082P00AtanP2 = N3.frac (1912008055234810700890246226609215519935201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_49f9a5587533445f
  have hBridge3 : q11EdgeS001G001082P00AtanDown = N3.frac (37185397593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37185397593 : Int) * (37185397593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1382753794149490193649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanDown) = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P00AtanDown ^ 2) = (q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanDown) := pow_two q11EdgeS001G001082P00AtanDown
  have hBridge10 : (q11EdgeS001G001082P00AtanDown ^ 2) = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1912008055234810700890246226609215519935201 : Int) * (1382753794149490193649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2643836392820322511963286887280016840665184981625683417421738449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P00AtanP2 * (q11EdgeS001G001082P00AtanDown ^ 2)) = N3.frac (2643836392820322511963286887280016840665184981625683417421738449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2643836392820322511963286887280016840665184981625683417421738449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2643836392820322511963286887280016840665184981625683417421738449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P00AtanP2 * (q11EdgeS001G001082P00AtanDown ^ 2)) = q11EdgeS001G001082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P00AtanDown ^ 2) 2 q11EdgeS001G001082P00AtanP2 q11EdgeS001G001082P00AtanP3 q11EdgeS001G001082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c9bf5d607c5d8dce : q11EdgeS001G001082P00AtanP4 = N3.frac (3655774803282802928059828977672919502771710169453753714158424459332769287043238910401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G001082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P00AtanP4_exact : (q11EdgeS001G001082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G001082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G001082P00AtanP4 = N3.frac (3655774803282802928059828977672919502771710169453753714158424459332769287043238910401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c9bf5d607c5d8dce
  have hBridge2 : q11EdgeS001G001082P00AtanP3 = N3.frac (2643836392820322511963286887280016840665184981625683417421738449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_13a556a7c3a58e9d
  have hBridge3 : q11EdgeS001G001082P00AtanDown = N3.frac (37185397593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37185397593 : Int) * (37185397593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1382753794149490193649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanDown) = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P00AtanDown ^ 2) = (q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanDown) := pow_two q11EdgeS001G001082P00AtanDown
  have hBridge10 : (q11EdgeS001G001082P00AtanDown ^ 2) = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2643836392820322511963286887280016840665184981625683417421738449 : Int) * (1382753794149490193649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3655774803282802928059828977672919502771710169453753714158424459332769287043238910401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P00AtanP3 * (q11EdgeS001G001082P00AtanDown ^ 2)) = N3.frac (3655774803282802928059828977672919502771710169453753714158424459332769287043238910401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3655774803282802928059828977672919502771710169453753714158424459332769287043238910401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3655774803282802928059828977672919502771710169453753714158424459332769287043238910401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P00AtanP3 * (q11EdgeS001G001082P00AtanDown ^ 2)) = q11EdgeS001G001082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P00AtanDown ^ 2) 3 q11EdgeS001G001082P00AtanP3 q11EdgeS001G001082P00AtanP4 q11EdgeS001G001082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9e8fecc2eb1140ab : q11EdgeS001G001082P00AtanP5 = N3.frac (5055036479795401887008918668495538783244322186533092601264697185484281305676107451456942262746017250243249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G001082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P00AtanP5_exact : (q11EdgeS001G001082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G001082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G001082P00AtanP5 = N3.frac (5055036479795401887008918668495538783244322186533092601264697185484281305676107451456942262746017250243249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9e8fecc2eb1140ab
  have hBridge2 : q11EdgeS001G001082P00AtanP4 = N3.frac (3655774803282802928059828977672919502771710169453753714158424459332769287043238910401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c9bf5d607c5d8dce
  have hBridge3 : q11EdgeS001G001082P00AtanDown = N3.frac (37185397593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37185397593 : Int) * (37185397593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1382753794149490193649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanDown) = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P00AtanDown ^ 2) = (q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanDown) := pow_two q11EdgeS001G001082P00AtanDown
  have hBridge10 : (q11EdgeS001G001082P00AtanDown ^ 2) = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3655774803282802928059828977672919502771710169453753714158424459332769287043238910401 : Int) * (1382753794149490193649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5055036479795401887008918668495538783244322186533092601264697185484281305676107451456942262746017250243249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P00AtanP4 * (q11EdgeS001G001082P00AtanDown ^ 2)) = N3.frac (5055036479795401887008918668495538783244322186533092601264697185484281305676107451456942262746017250243249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5055036479795401887008918668495538783244322186533092601264697185484281305676107451456942262746017250243249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5055036479795401887008918668495538783244322186533092601264697185484281305676107451456942262746017250243249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P00AtanP4 * (q11EdgeS001G001082P00AtanDown ^ 2)) = q11EdgeS001G001082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P00AtanDown ^ 2) 4 q11EdgeS001G001082P00AtanP4 q11EdgeS001G001082P00AtanP5 q11EdgeS001G001082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_89dbb00ae02f65d3 : q11EdgeS001G001082P00AtanP6 = N3.frac (6989870872001174685283715504688377793748719460586793061096668344399420427352301797884869607241830377206614334879063785364925601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G001082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P00AtanP6_exact : (q11EdgeS001G001082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G001082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G001082P00AtanP6 = N3.frac (6989870872001174685283715504688377793748719460586793061096668344399420427352301797884869607241830377206614334879063785364925601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_89dbb00ae02f65d3
  have hBridge2 : q11EdgeS001G001082P00AtanP5 = N3.frac (5055036479795401887008918668495538783244322186533092601264697185484281305676107451456942262746017250243249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9e8fecc2eb1140ab
  have hBridge3 : q11EdgeS001G001082P00AtanDown = N3.frac (37185397593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37185397593 : Int) * (37185397593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1382753794149490193649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanDown) = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P00AtanDown ^ 2) = (q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanDown) := pow_two q11EdgeS001G001082P00AtanDown
  have hBridge10 : (q11EdgeS001G001082P00AtanDown ^ 2) = N3.frac (1382753794149490193649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5055036479795401887008918668495538783244322186533092601264697185484281305676107451456942262746017250243249 : Int) * (1382753794149490193649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6989870872001174685283715504688377793748719460586793061096668344399420427352301797884869607241830377206614334879063785364925601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P00AtanP5 * (q11EdgeS001G001082P00AtanDown ^ 2)) = N3.frac (6989870872001174685283715504688377793748719460586793061096668344399420427352301797884869607241830377206614334879063785364925601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6989870872001174685283715504688377793748719460586793061096668344399420427352301797884869607241830377206614334879063785364925601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6989870872001174685283715504688377793748719460586793061096668344399420427352301797884869607241830377206614334879063785364925601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P00AtanP5 * (q11EdgeS001G001082P00AtanDown ^ 2)) = q11EdgeS001G001082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P00AtanDown ^ 2) 5 q11EdgeS001G001082P00AtanP5 q11EdgeS001G001082P00AtanP6 q11EdgeS001G001082P00AtanP5_exact hBridge19
def q11EdgeS001G001082P00AtanSeries : QI := ⟨((580776361770765965996157868167053885878725069642280947017759161602633171865595133974694364819545074380425757162051617469000709324251409822238153942647940711303 : Rat) / (5005 * 2 ^ 520)), ((580776361786390317690628677459420615035037504431157388268385820181616275106023847332982409358440418697578288621578446560933050910799377451922819074544021404793 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G001082P00AtanShifted : QI := ⟨((580776361770765965996157868167053885878725069642280947017759161602633171865595133974694364819545074380425757162051617469000709324251409822238153942647940711303 : Rat) / (5005 * 2 ^ 520)), ((580776361786390317690628677459420615035037504431157388268385820181616275106023847332982409358440418697578288621578446560933050910799377451922819074544021404793 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G001082P00AtanPositive : QI := ⟨((503619747302891259573232221438494989582521718095428512847099134716661486254182524309922057719607050209992158248437334790112405650036803393191628088191530956816888241090874923 : Rat) / (95462799072265625 * 2 ^ 520)), ((503619747303189270433300859095941869602949869579677291645807296409700926641440614088657164256875851244334658152369968747233029461431187240731036848390935391005632452840763861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G001082P00AtanValue : QI := ⟨((52810549883 : Rat) / 34359738368), ((844968798129 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_75343469c6c24e61 : q11EdgeS001G001082P00AtanSeries.lo = N3.frac (580776361770765965996157868167053885878725069642280947017759161602633171865595133974694364819545074380425757162051617469000709324251409822238153942647940711303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_183979a983438c95 : q11EdgeS001G001082P00AtanSeries.hi = N3.frac (580776361786390317690628677459420615035037504431157388268385820181616275106023847332982409358440418697578288621578446560933050910799377451922819074544021404793) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P00AtanSeries_exact : atser q11EdgeS001G001082P00AtanRatio = q11EdgeS001G001082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G001082P00AtanRatio q11EdgeS001G001082P00AtanDown q11EdgeS001G001082P00AtanUp q11EdgeS001G001082P00AtanH0 q11EdgeS001G001082P00AtanP6 q11EdgeS001G001082P00AtanSeries
    q11EdgeS001G001082P00AtanDown_exact q11EdgeS001G001082P00AtanUp_exact q11EdgeS001G001082P00AtanH0_exact q11EdgeS001G001082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P00AtanDown = N3.frac (37185397593) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G001082P00AtanUp = N3.frac (18592698797) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G001082P00AtanH0 = N3.frac (993787424804986129972914312550088029791843365455715896851120659586856669305183191676112790685902938691646252560705182847437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_29df0683fe202443
  have hBridge7 : q11EdgeS001G001082P00AtanP6 = N3.frac (6989870872001174685283715504688377793748719460586793061096668344399420427352301797884869607241830377206614334879063785364925601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_89dbb00ae02f65d3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (37185397593 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37185397593 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G001082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (37185397593 : Int) * (993787424804986129972914312550088029791843365455715896851120659586856669305183191676112790685902938691646252560705182847437 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (36954380514296999731893193033095293114959724572849997258859498454353672365216956038176982202368087955455969129178316592637708706019141 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanH0) = N3.frac (36954380514296999731893193033095293114959724572849997258859498454353672365216956038176982202368087955455969129178316592637708706019141) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (37185397593 : Int) * (6989870872001174685283715504688377793748719460586793061096668344399420427352301797884869607241830377206614334879063785364925601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (259921127499093292235321607050135983826738283076536393061693152994149503389861314638077602784249214677493118751891234430402373070049478393 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanP6) = N3.frac (259921127499093292235321607050135983826738283076536393061693152994149503389861314638077602784249214677493118751891234430402373070049478393) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (259921127499093292235321607050135983826738283076536393061693152994149503389861314638077602784249214677493118751891234430402373070049478393 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (259921127499093292235321607050135983826738283076536393061693152994149503389861314638077602784249214677493118751891234430402373070049478393 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanP6) / (13 : Rat)) = N3.frac (259921127499093292235321607050135983826738283076536393061693152994149503389861314638077602784249214677493118751891234430402373070049478393) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((36954380514296999731893193033095293114959724572849997258859498454353672365216956038176982202368087955455969129178316592637708706019141 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (259921127499093292235321607050135983826738283076536393061693152994149503389861314638077602784249214677493118751891234430402373070049478393 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (580776361770765965996157868167053885878725069642280947017759161602633171865595133974694364819545074380425757162051617469000709324251409822238153942647940711303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanH0) - ((q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanP6) / (13 : Rat))) = N3.frac (580776361770765965996157868167053885878725069642280947017759161602633171865595133974694364819545074380425757162051617469000709324251409822238153942647940711303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((36954380514296999731893193033095293114959724572849997258859498454353672365216956038176982202368087955455969129178316592637708706019141 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (259921127499093292235321607050135983826738283076536393061693152994149503389861314638077602784249214677493118751891234430402373070049478393 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (580776361770765966196297136341355720899922707070885654564347639571566194523098861780189482429738286651745511305923512770670410763207660333647981206586039073913 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanH0) + ((q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanP6) / (13 : Rat))) = N3.frac (580776361770765966196297136341355720899922707070885654564347639571566194523098861780189482429738286651745511305923512770670410763207660333647981206586039073913) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((18592698797 : Int) * 1099511627776 - (37185397593 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G001082P00AtanUp - q11EdgeS001G001082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((580776361770765966196297136341355720899922707070885654564347639571566194523098861780189482429738286651745511305923512770670410763207660333647981206586039073913 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (580776361786390317690628677459420615035037504431157388268385820181616275106023847332982409358440418697578288621578446560933050910799377451922819074544021404793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanH0) + ((q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G001082P00AtanUp - q11EdgeS001G001082P00AtanDown)) = N3.frac (580776361786390317690628677459420615035037504431157388268385820181616275106023847332982409358440418697578288621578446560933050910799377451922819074544021404793) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G001082P00AtanSeries.lo = N3.frac (580776361770765965996157868167053885878725069642280947017759161602633171865595133974694364819545074380425757162051617469000709324251409822238153942647940711303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75343469c6c24e61
  have hBridge52 : q11EdgeS001G001082P00AtanSeries.hi = N3.frac (580776361786390317690628677459420615035037504431157388268385820181616275106023847332982409358440418697578288621578446560933050910799377451922819074544021404793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_183979a983438c95
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (580776361770765965996157868167053885878725069642280947017759161602633171865595133974694364819545074380425757162051617469000709324251409822238153942647940711303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (580776361770765965996157868167053885878725069642280947017759161602633171865595133974694364819545074380425757162051617469000709324251409822238153942647940711303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanH0) - ((q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanP6) / (13 : Rat))) = q11EdgeS001G001082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (580776361786390317690628677459420615035037504431157388268385820181616275106023847332982409358440418697578288621578446560933050910799377451922819074544021404793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (580776361786390317690628677459420615035037504431157388268385820181616275106023847332982409358440418697578288621578446560933050910799377451922819074544021404793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanH0) + ((q11EdgeS001G001082P00AtanDown * q11EdgeS001G001082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G001082P00AtanUp - q11EdgeS001G001082P00AtanDown)) = q11EdgeS001G001082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_84f06dee9b033983 : q11EdgeS001G001082P00AtanShifted.lo = N3.frac (580776361770765965996157868167053885878725069642280947017759161602633171865595133974694364819545074380425757162051617469000709324251409822238153942647940711303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d02bd6a476b157d : q11EdgeS001G001082P00AtanShifted.hi = N3.frac (580776361786390317690628677459420615035037504431157388268385820181616275106023847332982409358440418697578288621578446560933050910799377451922819074544021404793) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P00AtanShifted_exact : atanS q11EdgeS001G001082P00AtanReduced = q11EdgeS001G001082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G001082P00AtanReduced q11EdgeS001G001082P00AtanRatio q11EdgeS001G001082P00AtanIndex q11EdgeS001G001082P00AtanSeries q11EdgeS001G001082P00AtanShifted
    q11EdgeS001G001082P00AtanIndex_exact q11EdgeS001G001082P00AtanRatio_exact q11EdgeS001G001082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P00AtanSeries.lo = N3.frac (580776361770765965996157868167053885878725069642280947017759161602633171865595133974694364819545074380425757162051617469000709324251409822238153942647940711303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75343469c6c24e61
  have hBridge5 : q11EdgeS001G001082P00AtanSeries.hi = N3.frac (580776361786390317690628677459420615035037504431157388268385820181616275106023847332982409358440418697578288621578446560933050910799377451922819074544021404793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_183979a983438c95
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (580776361770765965996157868167053885878725069642280947017759161602633171865595133974694364819545074380425757162051617469000709324251409822238153942647940711303 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (580776361770765965996157868167053885878725069642280947017759161602633171865595133974694364819545074380425757162051617469000709324251409822238153942647940711303 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G001082P00AtanSeries.lo) = N3.frac (580776361770765965996157868167053885878725069642280947017759161602633171865595133974694364819545074380425757162051617469000709324251409822238153942647940711303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (580776361786390317690628677459420615035037504431157388268385820181616275106023847332982409358440418697578288621578446560933050910799377451922819074544021404793 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (580776361786390317690628677459420615035037504431157388268385820181616275106023847332982409358440418697578288621578446560933050910799377451922819074544021404793 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G001082P00AtanSeries.hi) = N3.frac (580776361786390317690628677459420615035037504431157388268385820181616275106023847332982409358440418697578288621578446560933050910799377451922819074544021404793) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G001082P00AtanShifted.lo = N3.frac (580776361770765965996157868167053885878725069642280947017759161602633171865595133974694364819545074380425757162051617469000709324251409822238153942647940711303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84f06dee9b033983
  have hBridge17 : q11EdgeS001G001082P00AtanShifted.hi = N3.frac (580776361786390317690628677459420615035037504431157388268385820181616275106023847332982409358440418697578288621578446560933050910799377451922819074544021404793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d02bd6a476b157d
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (580776361770765965996157868167053885878725069642280947017759161602633171865595133974694364819545074380425757162051617469000709324251409822238153942647940711303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (580776361770765965996157868167053885878725069642280947017759161602633171865595133974694364819545074380425757162051617469000709324251409822238153942647940711303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G001082P00AtanSeries.lo) = q11EdgeS001G001082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (580776361786390317690628677459420615035037504431157388268385820181616275106023847332982409358440418697578288621578446560933050910799377451922819074544021404793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (580776361786390317690628677459420615035037504431157388268385820181616275106023847332982409358440418697578288621578446560933050910799377451922819074544021404793 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G001082P00AtanSeries.hi) = q11EdgeS001G001082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G001082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ff7954b7749fb873 : q11EdgeS001G001082P00AtanPositive.lo = N3.frac (503619747302891259573232221438494989582521718095428512847099134716661486254182524309922057719607050209992158248437334790112405650036803393191628088191530956816888241090874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf888a8c90265daf : q11EdgeS001G001082P00AtanPositive.hi = N3.frac (503619747303189270433300859095941869602949869579677291645807296409700926641440614088657164256875851244334658152369968747233029461431187240731036848390935391005632452840763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P00AtanPositive_exact : atanP q11EdgeS001G001082P00AtanMagnitude = q11EdgeS001G001082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G001082P00AtanMagnitude q11EdgeS001G001082P00AtanReduced q11EdgeS001G001082P00AtanShifted q11EdgeS001G001082P00AtanPositive
    q11EdgeS001G001082P00AtanReduced_exact q11EdgeS001G001082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P00AtanMagnitude = N3.frac (431198852242627632759) (14583111590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt7 : (1 : Int) * 14583111590000000000 < (431198852242627632759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 416615740652627632758 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G001082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G001082P00AtanShifted.lo = N3.frac (580776361770765965996157868167053885878725069642280947017759161602633171865595133974694364819545074380425757162051617469000709324251409822238153942647940711303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84f06dee9b033983
  have hBridge24 : q11EdgeS001G001082P00AtanShifted.hi = N3.frac (580776361786390317690628677459420615035037504431157388268385820181616275106023847332982409358440418697578288621578446560933050910799377451922819074544021404793) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d02bd6a476b157d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (580776361786390317690628677459420615035037504431157388268385820181616275106023847332982409358440418697578288621578446560933050910799377451922819074544021404793 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (503619747302891259573232221438494989582521718095428512847099134716661486254182524309922057719607050209992158248437334790112405650036803393191628088191530956816888241090874923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082P00AtanShifted.hi) = N3.frac (503619747302891259573232221438494989582521718095428512847099134716661486254182524309922057719607050209992158248437334790112405650036803393191628088191530956816888241090874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (580776361770765965996157868167053885878725069642280947017759161602633171865595133974694364819545074380425757162051617469000709324251409822238153942647940711303 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (503619747303189270433300859095941869602949869579677291645807296409700926641440614088657164256875851244334658152369968747233029461431187240731036848390935391005632452840763861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082P00AtanShifted.lo) = N3.frac (503619747303189270433300859095941869602949869579677291645807296409700926641440614088657164256875851244334658152369968747233029461431187240731036848390935391005632452840763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G001082P00AtanPositive.lo = N3.frac (503619747302891259573232221438494989582521718095428512847099134716661486254182524309922057719607050209992158248437334790112405650036803393191628088191530956816888241090874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff7954b7749fb873
  have hBridge46 : q11EdgeS001G001082P00AtanPositive.hi = N3.frac (503619747303189270433300859095941869602949869579677291645807296409700926641440614088657164256875851244334658152369968747233029461431187240731036848390935391005632452840763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf888a8c90265daf
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (503619747302891259573232221438494989582521718095428512847099134716661486254182524309922057719607050209992158248437334790112405650036803393191628088191530956816888241090874923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (503619747302891259573232221438494989582521718095428512847099134716661486254182524309922057719607050209992158248437334790112405650036803393191628088191530956816888241090874923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082P00AtanShifted.hi) = q11EdgeS001G001082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (503619747303189270433300859095941869602949869579677291645807296409700926641440614088657164256875851244334658152369968747233029461431187240731036848390935391005632452840763861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (503619747303189270433300859095941869602949869579677291645807296409700926641440614088657164256875851244334658152369968747233029461431187240731036848390935391005632452840763861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082P00AtanShifted.lo) = q11EdgeS001G001082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G001082P00AtanValue_exact : atanI q11EdgeS001G001082P00AtanArgument = q11EdgeS001G001082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G001082P00AtanArgument q11EdgeS001G001082P00AtanMagnitude q11EdgeS001G001082P00AtanPositive q11EdgeS001G001082P00AtanValue
    q11EdgeS001G001082P00AtanMagnitude_exact q11EdgeS001G001082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P00AtanArgument = N3.frac (431198852242627632759) (14583111590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt7 : (0 : Int) * 14583111590000000000 ≤ (431198852242627632759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 431198852242627632759 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G001082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082P00AtanPositive.lo = N3.frac (503619747302891259573232221438494989582521718095428512847099134716661486254182524309922057719607050209992158248437334790112405650036803393191628088191530956816888241090874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff7954b7749fb873
  have hBridge10 : q11EdgeS001G001082P00AtanPositive.hi = N3.frac (503619747303189270433300859095941869602949869579677291645807296409700926641440614088657164256875851244334658152369968747233029461431187240731036848390935391005632452840763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf888a8c90265daf
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1689937596256 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (503619747302891259573232221438494989582521718095428512847099134716661486254182524309922057719607050209992158248437334790112405650036803393191628088191530956816888241090874923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 90996753332197883947062419835416045631940146230623116104614393893427018842932120917802651383788176930640773563082063305617998525049544483461336525308327928901416527748661248 rfl
  have hInt13 : (503619747302891259573232221438494989582521718095428512847099134716661486254182524309922057719607050209992158248437334790112405650036803393191628088191530956816888241090874923 : Int) * 1099511627776 < ((1689937596256 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 236669646518205917241257868817026629504945722578287669322663072052995974177175802026012684858034829200162983518086699802404648855193583361176849086388209671098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G001082P00AtanPositive.lo) = N3.frac (1689937596256) 1099511627776 := root129_rdn_cert (1689937596256 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1689937596258 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (503619747303189270433300859095941869602949869579677291645807296409700926641440614088657164256875851244334658152369968747233029461431187240731036848390935391005632452840763861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 90996759330787632584892670696502341396139478929481039767740077109262127864208857083185549671759718069931002522782573044379551657423554874304362694230204607319828135344603135 rfl
  have hInt17 : (503619747303189270433300859095941869602949869579677291645807296409700926641440614088657164256875851244334658152369968747233029461431187240731036848390935391005632452840763861 : Int) * 1099511627776 ≤ (1689937596258 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 236669640519616168603427617955940333740746389879429745659537388837160865155899065860629786570063288060872754558386190063643095722819572970333822917466332992680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G001082P00AtanPositive.hi) = N3.frac (1689937596258) 1099511627776 := root129_rup_cert (1689937596258 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G001082P00AtanValue.lo = N3.frac (52810549883) (34359738368) := rfl
  have hBridge20 : q11EdgeS001G001082P00AtanValue.hi = N3.frac (844968798129) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1689937596256 : Int) * 34359738368 = (52810549883 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G001082P00AtanPositive.lo) = q11EdgeS001G001082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1689937596258 : Int) * 549755813888 = (844968798129 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G001082P00AtanPositive.hi) = q11EdgeS001G001082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G001082P00 : EV := ⟨⟨((-213379950521 : Rat) / 549755813888), ((-426759901039 : Rat) / 1099511627776)⟩, ⟨((844216277527 : Rat) / 1099511627776), ((105527034691 : Rat) / 137438953472)⟩, ⟨((52810549883 : Rat) / 34359738368), ((844968798129 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G001082P00AtU_exact : edge q11EdgeS001G001082P00U q11EdgeS001G001082Y = q11EdgeS001G001082P00 := by
  refine q11Edge082_exact q11EdgeS001G001082P00U q11EdgeS001G001082Y q11EdgeS001G001082P00LogArgument q11EdgeS001G001082P00AtanArgument q11EdgeS001G001082P00LogValue q11EdgeS001G001082P00AtanValue q11EdgeS001G001082P00
    q11EdgeS001G001082P00LogArgument_exact q11EdgeS001G001082P00AtanArgument_exact q11EdgeS001G001082P00LogValue_exact q11EdgeS001G001082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P00U = N3.frac (431198852242627632759) (200202768009426205000) := rfl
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
  have hInt18 : (0 : Int) * 200202768009426205000 ≤ (431198852242627632759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 431198852242627632759 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G001082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40040553601885241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40040553601885240 rfl
  have hInt22 : (0 : Int) * 40040553601885241 ≤ (2916622318000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2916622318000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G001082P00LogValue.lo = N3.frac (844216277527) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G001082P00LogValue.hi = N3.frac (105527034691) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (844216277527 : Int) * (1099511627776 : Int) = (844216277527 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P00LogValue.lo) = N3.frac (844216277527) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (105527034691 : Int) * (137438953472 : Int) = (105527034691 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P00LogValue.hi) = N3.frac (105527034691) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G001082P00AtanValue.lo = N3.frac (52810549883) (34359738368) := rfl
  have hBridge37 : q11EdgeS001G001082P00AtanValue.hi = N3.frac (844968798129) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((844216277527 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-255295350249 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P00LogValue.lo) - (1 : Rat)) = N3.frac (-255295350249) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220125271339305105971300270080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (431198852242627632759 : Int) * (-255295350249 : Int) * (220125271339305105971300270080000 : Int) = (-110083062010248420633294651206991 : Int) * 200202768009426205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P00LogValue.lo) - (1 : Rat))) = N3.frac (-110083062010248420633294651206991) (220125271339305105971300270080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10748304264614507127504896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2916622318000000 : Int) * (52810549883 : Int) * (10748304264614507127504896 : Int) = (1203347096989141318703125 : Int) * 40040553601885241 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS001G001082Y * q11EdgeS001G001082P00AtanValue.lo) = N3.frac (1203347096989141318703125) (10748304264614507127504896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220125271339305105971300270080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10748304264614507127504896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (220125271339305105971300270080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-110083062010248420633294651206991 : Int) * 10748304264614507127504896 + (1203347096989141318703125 : Int) * 220125271339305105971300270080000) * (220125271339305105971300270080000 : Int) = (-85438513463910806426254651206991 : Int) * 220125271339305105971300270080000 * 10748304264614507127504896 := rfl
  have hBridge57 : ((q11EdgeS001G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P00AtanValue.lo)) = N3.frac (-85438513463910806426254651206991) (220125271339305105971300270080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((105527034691 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-31911918781 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P00LogValue.hi) - (1 : Rat)) = N3.frac (-31911918781) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27515658917413138246412533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (431198852242627632759 : Int) * (-31911918781 : Int) * (27515658917413138246412533760000 : Int) = (-13760382751227152722631502946779 : Int) * 200202768009426205000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS001G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P00LogValue.hi) - (1 : Rat))) = N3.frac (-13760382751227152722631502946779) (27515658917413138246412533760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (171972868233832114040078336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2916622318000000 : Int) * (844968798129 : Int) * (171972868233832114040078336 : Int) = (19253553551849047211109375 : Int) * 40040553601885241 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G001082Y * q11EdgeS001G001082P00AtanValue.hi) = N3.frac (19253553551849047211109375) (171972868233832114040078336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27515658917413138246412533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (171972868233832114040078336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27515658917413138246412533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-13760382751227152722631502946779 : Int) * 171972868233832114040078336 + (19253553551849047211109375 : Int) * 27515658917413138246412533760000) * (27515658917413138246412533760000 : Int) = (-10679814182931305168854002946779 : Int) * 27515658917413138246412533760000 * 171972868233832114040078336 := rfl
  have hBridge77 : ((q11EdgeS001G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P00AtanValue.hi)) = N3.frac (-10679814182931305168854002946779) (27515658917413138246412533760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (220125271339305105971300270080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-426759901042 : Int) * 220125271339305105971300270080000 ≤ (-85438513463910806426254651206991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138982824749333699718875902377984 rfl
  have hInt80 : (-85438513463910806426254651206991 : Int) * 1099511627776 < ((-426759901042 : Int)+1) * 220125271339305105971300270080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81142446589971406252424367702015 rfl
  have hBridge81 : (rdn ((q11EdgeS001G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P00AtanValue.lo))) = N3.frac (-426759901042) 1099511627776 := root129_rdn_cert (-426759901042 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27515658917413138246412533760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-426759901039 : Int)-1) * 27515658917413138246412533760000 < (-10679814182931305168854002946779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25613629439984725926780124266495 rfl
  have hInt84 : (-10679814182931305168854002946779 : Int) * 1099511627776 ≤ (-426759901039 : Int) * 27515658917413138246412533760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1902029477428412319632409493504 rfl
  have hBridge85 : (rup ((q11EdgeS001G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P00AtanValue.hi))) = N3.frac (-426759901039) 1099511627776 := root129_rup_cert (-426759901039 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G001082P00.g.lo = N3.frac (-213379950521) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-426759901042 : Int) * 549755813888 = (-213379950521 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P00AtanValue.lo))) = q11EdgeS001G001082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G001082P00.g.hi = N3.frac (-426759901039) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-426759901039 : Int) * 1099511627776 = (-426759901039 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G001082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P00AtanValue.hi))) = q11EdgeS001G001082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G001082P00.l.lo = N3.frac (844216277527) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (844216277527 : Int) * 1099511627776 = (844216277527 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P00LogValue.lo) = q11EdgeS001G001082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G001082P00.l.hi = N3.frac (105527034691) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (105527034691 : Int) * 137438953472 = (105527034691 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P00LogValue.hi) = q11EdgeS001G001082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G001082P00.a.lo = N3.frac (52810549883) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (52810549883 : Int) * 34359738368 = (52810549883 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS001G001082P00AtanValue.lo = q11EdgeS001G001082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G001082P00.a.hi = N3.frac (844968798129) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (844968798129 : Int) * 549755813888 = (844968798129 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G001082P00AtanValue.hi = q11EdgeS001G001082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G001082P00_exact : edge (q11EdgeS001G001082X - pinnedEdge 0) q11EdgeS001G001082Y = q11EdgeS001G001082P00 := by
  rw [q11EdgeS001G001082P00U_exact]
  exact q11EdgeS001G001082P00AtU_exact

end Li2Lean.P0.Q11Data
end
