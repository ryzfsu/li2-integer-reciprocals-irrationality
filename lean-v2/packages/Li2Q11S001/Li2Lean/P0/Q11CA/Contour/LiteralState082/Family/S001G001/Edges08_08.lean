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
def q11EdgeS001G001082P08U : Rat := ((230996084233201427759 : Rat) / 200202768009426205000)
def q11EdgeS001G001082P08LogArgument : Rat := ((53571858074718681573558697420836095762081 : Rat) / 40081148318636128665559733340702025000000)
def q11EdgeS001G001082P08AtanArgument : Rat := ((230996084233201427759 : Rat) / 14583111590000000000)
theorem q11EdgeS001G001082P08U_exact : q11EdgeS001G001082X - pinnedEdge 8 = q11EdgeS001G001082P08U := by
  have hBridge1 : q11EdgeS001G001082X = N3.frac (481249544244984184009) (200202768009426205000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481249544244984184009 : Int) * 32 - (40 : Int) * 200202768009426205000) * (200202768009426205000 : Int) = (230996084233201427759 : Int) * 200202768009426205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G001082X - pinnedEdge 8) = N3.frac (230996084233201427759) (200202768009426205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G001082P08U = N3.frac (230996084233201427759) (200202768009426205000) := rfl
  have hInt9 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (230996084233201427759 : Int) * 200202768009426205000 = (230996084233201427759 : Int) * 200202768009426205000 := rfl
  have hBridge12 : (q11EdgeS001G001082X - pinnedEdge 8) = q11EdgeS001G001082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G001082P08LogArgument_exact : q11EdgeS001G001082P08U ^ 2 + q11EdgeS001G001082Y ^ 2 = q11EdgeS001G001082P08LogArgument := by
  have hBridge1 : q11EdgeS001G001082P08U = N3.frac (230996084233201427759) (200202768009426205000) := rfl
  have hInt2 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (230996084233201427759 : Int) * (230996084233201427759 : Int) * (40081148318636128665559733340702025000000 : Int) = (53359190931072289245458697420836095762081 : Int) * 200202768009426205000 * 200202768009426205000 := rfl
  have hBridge6 : (q11EdgeS001G001082P08U * q11EdgeS001G001082P08U) = N3.frac (53359190931072289245458697420836095762081) (40081148318636128665559733340702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P08U ^ 2) = (q11EdgeS001G001082P08U * q11EdgeS001G001082P08U) := pow_two q11EdgeS001G001082P08U
  have hBridge8 : (q11EdgeS001G001082P08U ^ 2) = N3.frac (53359190931072289245458697420836095762081) (40081148318636128665559733340702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((53359190931072289245458697420836095762081 : Int) * 1603245932745445146622389333628081 + (8506685745855693124000000000000 : Int) * 40081148318636128665559733340702025000000) * (40081148318636128665559733340702025000000 : Int) = (53571858074718681573558697420836095762081 : Int) * 40081148318636128665559733340702025000000 * 1603245932745445146622389333628081 := rfl
  have hBridge21 : ((q11EdgeS001G001082P08U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = N3.frac (53571858074718681573558697420836095762081) (40081148318636128665559733340702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G001082P08LogArgument = N3.frac (53571858074718681573558697420836095762081) (40081148318636128665559733340702025000000) := rfl
  have hInt23 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53571858074718681573558697420836095762081 : Int) * 40081148318636128665559733340702025000000 = (53571858074718681573558697420836095762081 : Int) * 40081148318636128665559733340702025000000 := rfl
  have hBridge26 : ((q11EdgeS001G001082P08U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = q11EdgeS001G001082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G001082P08AtanArgument_exact : q11EdgeS001G001082P08U / q11EdgeS001G001082Y = q11EdgeS001G001082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G001082P08U = N3.frac (230996084233201427759) (200202768009426205000) := rfl
  have hBridge2 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2916622318000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (230996084233201427759 : Int) * 40040553601885241 * (14583111590000000000 : Int) = (230996084233201427759 : Int) * 200202768009426205000 * (2916622318000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G001082P08U / q11EdgeS001G001082Y) = N3.frac (230996084233201427759) (14583111590000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G001082P08AtanArgument = N3.frac (230996084233201427759) (14583111590000000000) := rfl
  have hInt10 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230996084233201427759 : Int) * 14583111590000000000 = (230996084233201427759 : Int) * 14583111590000000000 := rfl
  have hBridge13 : (q11EdgeS001G001082P08U / q11EdgeS001G001082Y) = q11EdgeS001G001082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G001082P08LogK : Int := 1
def q11EdgeS001G001082P08LogDown : Rat := ((734795325803 : Rat) / 1099511627776)
def q11EdgeS001G001082P08LogUp : Rat := ((183698831451 : Rat) / 274877906944)
def q11EdgeS001G001082P08LogY : Rat := ((-364716301973 : Rat) / 1834306953579)
theorem q11EdgeS001G001082P08LogK_exact : logRed q11EdgeS001G001082P08LogArgument = q11EdgeS001G001082P08LogK := by
  have hBridge1 : q11EdgeS001G001082P08LogArgument = N3.frac (53571858074718681573558697420836095762081) (40081148318636128665559733340702025000000) := rfl
  have hInt2 : (40081148318636128665559733340702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-15629753821999238108861096771639006587679 : Int) * 53571858074718681573558697420836095762081 + (20890493127553861553489553828280160570594 : Int) * 40081148318636128665559733340702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G001082P08LogArgument.num = (53571858074718681573558697420836095762081 : Int) ∧ q11EdgeS001G001082P08LogArgument.den = (40081148318636128665559733340702025000000 : Nat) := N3.canonical hInt2 (-15629753821999238108861096771639006587679) (20890493127553861553489553828280160570594) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 53571858074718681573558697420836095762081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (53571858074718681573558697420836095762081 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 53571858074718681573558697420836095762081 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40081148318636128665559733340702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40081148318636128665559733340702025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40081148318636128665559733340702025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (80162296637272257331119466681404050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53571858074718681573558697420836095762081 : Int) * 1 * (80162296637272257331119466681404050000000 : Int) = (53571858074718681573558697420836095762081 : Int) * 40081148318636128665559733340702025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G001082P08LogArgument / pow2z (1 : Int)) = N3.frac (53571858074718681573558697420836095762081) (80162296637272257331119466681404050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (80162296637272257331119466681404050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80162296637272257331119466681404049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (53571858074718681573558697420836095762081 : Int) * 3 ≤ (4 : Int) * 80162296637272257331119466681404050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 159933612324932984603801774463107912713757 rfl
  have hBridge42 : (q11EdgeS001G001082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (80162296637272257331119466681404050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80162296637272257331119466681404049999999 rfl
  have hInt45 : (2 : Int) * 80162296637272257331119466681404050000000 ≤ (53571858074718681573558697420836095762081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 390980949611530058437158899700187286243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G001082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G001082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G001082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 53571858074718681573558697420836095762081 : Int) - (Nat.log2 40081148318636128665559733340702025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G001082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G001082P08LogDown_exact : rdn (q11EdgeS001G001082P08LogArgument / pow2z q11EdgeS001G001082P08LogK) = q11EdgeS001G001082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G001082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G001082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P08LogArgument = N3.frac (53571858074718681573558697420836095762081) (40081148318636128665559733340702025000000) := rfl
  have hInt10 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80162296637272257331119466681404050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53571858074718681573558697420836095762081 : Int) * 1 * (80162296637272257331119466681404050000000 : Int) = (53571858074718681573558697420836095762081 : Int) * 40081148318636128665559733340702025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P08LogArgument / pow2z q11EdgeS001G001082P08LogK) = N3.frac (53571858074718681573558697420836095762081) (80162296637272257331119466681404050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80162296637272257331119466681404050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734795325803 : Int) * 80162296637272257331119466681404050000000 ≤ (53571858074718681573558697420836095762081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17587371386956711387856429028593377161856 rfl
  have hInt18 : (53571858074718681573558697420836095762081 : Int) * 1099511627776 < ((734795325803 : Int)+1) * 80162296637272257331119466681404050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62574925250315545943263037652810672838143 rfl
  have hBridge19 : (rdn (q11EdgeS001G001082P08LogArgument / pow2z q11EdgeS001G001082P08LogK)) = N3.frac (734795325803) 1099511627776 := root129_rdn_cert (734795325803 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082P08LogDown = N3.frac (734795325803) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734795325803 : Int) * 1099511627776 = (734795325803 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G001082P08LogArgument / pow2z q11EdgeS001G001082P08LogK)) = q11EdgeS001G001082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082P08LogUp_exact : rup (q11EdgeS001G001082P08LogArgument / pow2z q11EdgeS001G001082P08LogK) = q11EdgeS001G001082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G001082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G001082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P08LogArgument = N3.frac (53571858074718681573558697420836095762081) (40081148318636128665559733340702025000000) := rfl
  have hInt10 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80162296637272257331119466681404050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53571858074718681573558697420836095762081 : Int) * 1 * (80162296637272257331119466681404050000000 : Int) = (53571858074718681573558697420836095762081 : Int) * 40081148318636128665559733340702025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P08LogArgument / pow2z q11EdgeS001G001082P08LogK) = N3.frac (53571858074718681573558697420836095762081) (80162296637272257331119466681404050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80162296637272257331119466681404050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734795325804 : Int)-1) * 80162296637272257331119466681404050000000 < (53571858074718681573558697420836095762081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17587371386956711387856429028593377161855 rfl
  have hInt18 : (53571858074718681573558697420836095762081 : Int) * 1099511627776 ≤ (734795325804 : Int) * 80162296637272257331119466681404050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62574925250315545943263037652810672838144 rfl
  have hBridge19 : (rup (q11EdgeS001G001082P08LogArgument / pow2z q11EdgeS001G001082P08LogK)) = N3.frac (734795325804) 1099511627776 := root129_rup_cert (734795325804 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082P08LogUp = N3.frac (183698831451) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734795325804 : Int) * 274877906944 = (183698831451 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G001082P08LogArgument / pow2z q11EdgeS001G001082P08LogK)) = q11EdgeS001G001082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082P08LogY_exact : logCoordinate q11EdgeS001G001082P08LogDown = q11EdgeS001G001082P08LogY := by
  have hBridge1 : q11EdgeS001G001082P08LogDown = N3.frac (734795325803) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((734795325803 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-364716301973 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G001082P08LogDown - (1 : Rat)) = N3.frac (-364716301973) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((734795325803 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1834306953579 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G001082P08LogDown + (1 : Rat)) = N3.frac (1834306953579) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-364716301973 : Int) * 1099511627776 * (1834306953579 : Int) = (-364716301973 : Int) * 1099511627776 * (1834306953579 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G001082P08LogDown - (1 : Rat)) / (q11EdgeS001G001082P08LogDown + (1 : Rat))) = N3.frac (-364716301973) (1834306953579) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G001082P08LogDown = ((q11EdgeS001G001082P08LogDown - (1 : Rat)) / (q11EdgeS001G001082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G001082P08LogDown = N3.frac (-364716301973) (1834306953579) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G001082P08LogY = N3.frac (-364716301973) (1834306953579) := rfl
  have hInt23 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-364716301973 : Int) * 1834306953579 = (-364716301973 : Int) * 1834306953579 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G001082P08LogDown = q11EdgeS001G001082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G001082P08LogH0 : Rat := ((168269116826880535369640256886551734958330145078864674622255292293336009484986131137142537067405454929659693295692124205357612 : Rat) / 166027815444815038621177816622631080985873841677067970347000120690920059698675193904396145426923496685800158321447406808447385)
def q11EdgeS001G001082P08LogH1 : Rat := ((16849612108693544057703938321314737420431597398657155077001737854037814011160671983726138755409102763 : Rat) / 49344281405305920839443761796979670749571677691574501285110747414692328801242179378002535030817045985)
def q11EdgeS001G001082P08LogH2 : Rat := ((3018526549066432469801182382126861558484298120817297938047292587379173399392 : Rat) / 14665362553151987524075715614762509878870363998903845012751825136548395540585)
def q11EdgeS001G001082P08LogH3 : Rat := ((128484942925583003112983368624236377536917653081095 : Rat) / 871723541979744390640205769481759818014806618098237)
def q11EdgeS001G001082P08LogH4 : Rat := ((4245407091972748109248468 : Rat) / 37011501999430988270001651)
def q11EdgeS001G001082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082P08LogP1 : Rat := ((133017980924860523692729 : Rat) / 3364681999948271660909241)
def q11EdgeS001G001082P08LogP2 : Rat := ((17693783249326558142064892820028939954407467441 : Rat) / 11321084960775901177145529473789088545646839196081)
def q11EdgeS001G001082P08LogP3 : Rat := ((2353591322747536766487821809419535502941954835612303218265462155936489 : Rat) / 38091850787407759802794066531850675010052893503646350682472273081943884521)
def q11EdgeS001G001082P08LogP4 : Rat := ((313069965674149093968891365920165733642523135369730434565422090747570453534164105143475088481 : Rat) / 128166964689106287894659121550596547401484877120972730610677266012187867016213452929876714365758561)
def q11EdgeS001G001082P08LogP5 : Rat := ((41643934722190703104430335213673929285431473255961226068514721481350058407420120391120611807153215141943290131354649 : Rat) / 431241079077441658756306017201639171391880108252124598303896417379013142074481023128301676433567523859221190445317939762201)
def q11EdgeS001G001082P08LogP6 : Rat := ((5539392114512499777522166875915381465823646673554281246093641298288315757893925687604937955120176399150997721693360192877652802024601647121 : Rat) / 1450989096410137170499102524097187646924564146165333252026972559983495341584918539617794569890863390522766649804918719281683961707572676390983399441)
theorem q11EdgeS001G001082P08LogH6_exact : hsum (q11EdgeS001G001082P08LogY ^ 2) 6 0 = q11EdgeS001G001082P08LogH6 := by
  have hBridge1 : q11EdgeS001G001082P08LogY = N3.frac (-364716301973) (1834306953579) := rfl
  have hInt2 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364716301973 : Int) * (-364716301973 : Int) * (3364681999948271660909241 : Int) = (133017980924860523692729 : Int) * 1834306953579 * 1834306953579 := rfl
  have hBridge6 : (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogY) = N3.frac (133017980924860523692729) (3364681999948271660909241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P08LogY ^ 2) = (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogY) := pow_two q11EdgeS001G001082P08LogY
  have hBridge8 : (q11EdgeS001G001082P08LogY ^ 2) = N3.frac (133017980924860523692729) (3364681999948271660909241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G001082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G001082P08LogH5_exact : hsum (q11EdgeS001G001082P08LogY ^ 2) 5 1 = q11EdgeS001G001082P08LogH5 := by
  have hBridge1 : q11EdgeS001G001082P08LogY = N3.frac (-364716301973) (1834306953579) := rfl
  have hInt2 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364716301973 : Int) * (-364716301973 : Int) * (3364681999948271660909241 : Int) = (133017980924860523692729 : Int) * 1834306953579 * 1834306953579 := rfl
  have hBridge6 : (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogY) = N3.frac (133017980924860523692729) (3364681999948271660909241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P08LogY ^ 2) = (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogY) := pow_two q11EdgeS001G001082P08LogY
  have hBridge8 : (q11EdgeS001G001082P08LogY ^ 2) = N3.frac (133017980924860523692729) (3364681999948271660909241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133017980924860523692729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3364681999948271660909241 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G001082P08LogY ^ 2) * q11EdgeS001G001082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082P08LogY ^ 2) * q11EdgeS001G001082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082P08LogY ^ 2) * q11EdgeS001G001082P08LogH6)) = q11EdgeS001G001082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P08LogY ^ 2) 5 0 q11EdgeS001G001082P08LogH6 q11EdgeS001G001082P08LogH5 q11EdgeS001G001082P08LogH6_exact hBridge32
theorem q11EdgeS001G001082P08LogH4_exact : hsum (q11EdgeS001G001082P08LogY ^ 2) 4 2 = q11EdgeS001G001082P08LogH4 := by
  have hBridge1 : q11EdgeS001G001082P08LogY = N3.frac (-364716301973) (1834306953579) := rfl
  have hInt2 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364716301973 : Int) * (-364716301973 : Int) * (3364681999948271660909241 : Int) = (133017980924860523692729 : Int) * 1834306953579 * 1834306953579 := rfl
  have hBridge6 : (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogY) = N3.frac (133017980924860523692729) (3364681999948271660909241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P08LogY ^ 2) = (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogY) := pow_two q11EdgeS001G001082P08LogY
  have hBridge8 : (q11EdgeS001G001082P08LogY ^ 2) = N3.frac (133017980924860523692729) (3364681999948271660909241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P08LogH4 = N3.frac (4245407091972748109248468) (37011501999430988270001651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37011501999430988270001651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133017980924860523692729 : Int) * (1 : Int) * (37011501999430988270001651 : Int) = (133017980924860523692729 : Int) * 3364681999948271660909241 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G001082P08LogY ^ 2) * q11EdgeS001G001082P08LogH5) = N3.frac (133017980924860523692729) (37011501999430988270001651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37011501999430988270001651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37011501999430988270001651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37011501999430988270001651 + (133017980924860523692729 : Int) * 9) * (37011501999430988270001651 : Int) = (4245407091972748109248468 : Int) * 9 * 37011501999430988270001651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082P08LogY ^ 2) * q11EdgeS001G001082P08LogH5)) = N3.frac (4245407091972748109248468) (37011501999430988270001651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37011501999430988270001651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37011501999430988270001651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4245407091972748109248468 : Int) * 37011501999430988270001651 = (4245407091972748109248468 : Int) * 37011501999430988270001651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082P08LogY ^ 2) * q11EdgeS001G001082P08LogH5)) = q11EdgeS001G001082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P08LogY ^ 2) 4 1 q11EdgeS001G001082P08LogH5 q11EdgeS001G001082P08LogH4 q11EdgeS001G001082P08LogH5_exact hBridge32
theorem q11EdgeS001G001082P08LogH3_exact : hsum (q11EdgeS001G001082P08LogY ^ 2) 3 3 = q11EdgeS001G001082P08LogH3 := by
  have hBridge1 : q11EdgeS001G001082P08LogY = N3.frac (-364716301973) (1834306953579) := rfl
  have hInt2 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364716301973 : Int) * (-364716301973 : Int) * (3364681999948271660909241 : Int) = (133017980924860523692729 : Int) * 1834306953579 * 1834306953579 := rfl
  have hBridge6 : (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogY) = N3.frac (133017980924860523692729) (3364681999948271660909241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P08LogY ^ 2) = (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogY) := pow_two q11EdgeS001G001082P08LogY
  have hBridge8 : (q11EdgeS001G001082P08LogY ^ 2) = N3.frac (133017980924860523692729) (3364681999948271660909241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P08LogH3 = N3.frac (128484942925583003112983368624236377536917653081095) (871723541979744390640205769481759818014806618098237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P08LogH4 = N3.frac (4245407091972748109248468) (37011501999430988270001651) := rfl
  have hInt19 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37011501999430988270001651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124531934568534912948600824211679974002115231156891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133017980924860523692729 : Int) * (4245407091972748109248468 : Int) * (124531934568534912948600824211679974002115231156891 : Int) = (564715479578298594911792058936629076400345989172 : Int) * 3364681999948271660909241 * 37011501999430988270001651 := rfl
  have hBridge23 : ((q11EdgeS001G001082P08LogY ^ 2) * q11EdgeS001G001082P08LogH4) = N3.frac (564715479578298594911792058936629076400345989172) (124531934568534912948600824211679974002115231156891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124531934568534912948600824211679974002115231156891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (871723541979744390640205769481759818014806618098237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124531934568534912948600824211679974002115231156891 + (564715479578298594911792058936629076400345989172 : Int) * 7) * (871723541979744390640205769481759818014806618098237 : Int) = (128484942925583003112983368624236377536917653081095 : Int) * 7 * 124531934568534912948600824211679974002115231156891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082P08LogY ^ 2) * q11EdgeS001G001082P08LogH4)) = N3.frac (128484942925583003112983368624236377536917653081095) (871723541979744390640205769481759818014806618098237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (871723541979744390640205769481759818014806618098237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (871723541979744390640205769481759818014806618098237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128484942925583003112983368624236377536917653081095 : Int) * 871723541979744390640205769481759818014806618098237 = (128484942925583003112983368624236377536917653081095 : Int) * 871723541979744390640205769481759818014806618098237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082P08LogY ^ 2) * q11EdgeS001G001082P08LogH4)) = q11EdgeS001G001082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P08LogY ^ 2) 3 2 q11EdgeS001G001082P08LogH4 q11EdgeS001G001082P08LogH3 q11EdgeS001G001082P08LogH4_exact hBridge32
theorem q11EdgeS001G001082P08LogH2_exact : hsum (q11EdgeS001G001082P08LogY ^ 2) 2 4 = q11EdgeS001G001082P08LogH2 := by
  have hBridge1 : q11EdgeS001G001082P08LogY = N3.frac (-364716301973) (1834306953579) := rfl
  have hInt2 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364716301973 : Int) * (-364716301973 : Int) * (3364681999948271660909241 : Int) = (133017980924860523692729 : Int) * 1834306953579 * 1834306953579 := rfl
  have hBridge6 : (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogY) = N3.frac (133017980924860523692729) (3364681999948271660909241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P08LogY ^ 2) = (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogY) := pow_two q11EdgeS001G001082P08LogY
  have hBridge8 : (q11EdgeS001G001082P08LogY ^ 2) = N3.frac (133017980924860523692729) (3364681999948271660909241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P08LogH2 = N3.frac (3018526549066432469801182382126861558484298120817297938047292587379173399392) (14665362553151987524075715614762509878870363998903845012751825136548395540585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P08LogH3 = N3.frac (128484942925583003112983368624236377536917653081095) (871723541979744390640205769481759818014806618098237) := rfl
  have hInt19 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (871723541979744390640205769481759818014806618098237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2933072510630397504815143122952501975774072799780769002550365027309679108117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133017980924860523692729 : Int) * (128484942925583003112983368624236377536917653081095 : Int) * (2933072510630397504815143122952501975774072799780769002550365027309679108117 : Int) = (17090807687206992997207851834871916542045064207305787099385512013898858255 : Int) * 3364681999948271660909241 * 871723541979744390640205769481759818014806618098237 := rfl
  have hBridge23 : ((q11EdgeS001G001082P08LogY ^ 2) * q11EdgeS001G001082P08LogH3) = N3.frac (17090807687206992997207851834871916542045064207305787099385512013898858255) (2933072510630397504815143122952501975774072799780769002550365027309679108117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2933072510630397504815143122952501975774072799780769002550365027309679108117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14665362553151987524075715614762509878870363998903845012751825136548395540585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2933072510630397504815143122952501975774072799780769002550365027309679108117 + (17090807687206992997207851834871916542045064207305787099385512013898858255 : Int) * 5) * (14665362553151987524075715614762509878870363998903845012751825136548395540585 : Int) = (3018526549066432469801182382126861558484298120817297938047292587379173399392 : Int) * 5 * 2933072510630397504815143122952501975774072799780769002550365027309679108117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082P08LogY ^ 2) * q11EdgeS001G001082P08LogH3)) = N3.frac (3018526549066432469801182382126861558484298120817297938047292587379173399392) (14665362553151987524075715614762509878870363998903845012751825136548395540585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14665362553151987524075715614762509878870363998903845012751825136548395540585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14665362553151987524075715614762509878870363998903845012751825136548395540585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3018526549066432469801182382126861558484298120817297938047292587379173399392 : Int) * 14665362553151987524075715614762509878870363998903845012751825136548395540585 = (3018526549066432469801182382126861558484298120817297938047292587379173399392 : Int) * 14665362553151987524075715614762509878870363998903845012751825136548395540585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082P08LogY ^ 2) * q11EdgeS001G001082P08LogH3)) = q11EdgeS001G001082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P08LogY ^ 2) 2 3 q11EdgeS001G001082P08LogH3 q11EdgeS001G001082P08LogH2 q11EdgeS001G001082P08LogH3_exact hBridge32
theorem q11EdgeS001G001082P08LogH1_exact : hsum (q11EdgeS001G001082P08LogY ^ 2) 1 5 = q11EdgeS001G001082P08LogH1 := by
  have hBridge1 : q11EdgeS001G001082P08LogY = N3.frac (-364716301973) (1834306953579) := rfl
  have hInt2 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364716301973 : Int) * (-364716301973 : Int) * (3364681999948271660909241 : Int) = (133017980924860523692729 : Int) * 1834306953579 * 1834306953579 := rfl
  have hBridge6 : (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogY) = N3.frac (133017980924860523692729) (3364681999948271660909241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P08LogY ^ 2) = (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogY) := pow_two q11EdgeS001G001082P08LogY
  have hBridge8 : (q11EdgeS001G001082P08LogY ^ 2) = N3.frac (133017980924860523692729) (3364681999948271660909241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P08LogH1 = N3.frac (16849612108693544057703938321314737420431597398657155077001737854037814011160671983726138755409102763) (49344281405305920839443761796979670749571677691574501285110747414692328801242179378002535030817045985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P08LogH2 = N3.frac (3018526549066432469801182382126861558484298120817297938047292587379173399392) (14665362553151987524075715614762509878870363998903845012751825136548395540585) := rfl
  have hInt19 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14665362553151987524075715614762509878870363998903845012751825136548395540585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49344281405305920839443761796979670749571677691574501285110747414692328801242179378002535030817045985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133017980924860523692729 : Int) * (3018526549066432469801182382126861558484298120817297938047292587379173399392 : Int) * (49344281405305920839443761796979670749571677691574501285110747414692328801242179378002535030817045985 : Int) = (401518306924903777889351055654847170574371501465654648631488715807037744079945524391960411803420768 : Int) * 3364681999948271660909241 * 14665362553151987524075715614762509878870363998903845012751825136548395540585 := rfl
  have hBridge23 : ((q11EdgeS001G001082P08LogY ^ 2) * q11EdgeS001G001082P08LogH2) = N3.frac (401518306924903777889351055654847170574371501465654648631488715807037744079945524391960411803420768) (49344281405305920839443761796979670749571677691574501285110747414692328801242179378002535030817045985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49344281405305920839443761796979670749571677691574501285110747414692328801242179378002535030817045985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49344281405305920839443761796979670749571677691574501285110747414692328801242179378002535030817045985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49344281405305920839443761796979670749571677691574501285110747414692328801242179378002535030817045985 + (401518306924903777889351055654847170574371501465654648631488715807037744079945524391960411803420768 : Int) * 3) * (49344281405305920839443761796979670749571677691574501285110747414692328801242179378002535030817045985 : Int) = (16849612108693544057703938321314737420431597398657155077001737854037814011160671983726138755409102763 : Int) * 3 * 49344281405305920839443761796979670749571677691574501285110747414692328801242179378002535030817045985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082P08LogY ^ 2) * q11EdgeS001G001082P08LogH2)) = N3.frac (16849612108693544057703938321314737420431597398657155077001737854037814011160671983726138755409102763) (49344281405305920839443761796979670749571677691574501285110747414692328801242179378002535030817045985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49344281405305920839443761796979670749571677691574501285110747414692328801242179378002535030817045985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49344281405305920839443761796979670749571677691574501285110747414692328801242179378002535030817045985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16849612108693544057703938321314737420431597398657155077001737854037814011160671983726138755409102763 : Int) * 49344281405305920839443761796979670749571677691574501285110747414692328801242179378002535030817045985 = (16849612108693544057703938321314737420431597398657155077001737854037814011160671983726138755409102763 : Int) * 49344281405305920839443761796979670749571677691574501285110747414692328801242179378002535030817045985 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082P08LogY ^ 2) * q11EdgeS001G001082P08LogH2)) = q11EdgeS001G001082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P08LogY ^ 2) 1 4 q11EdgeS001G001082P08LogH2 q11EdgeS001G001082P08LogH1 q11EdgeS001G001082P08LogH2_exact hBridge32
theorem q11EdgeS001G001082P08LogH0_exact : hsum (q11EdgeS001G001082P08LogY ^ 2) 0 6 = q11EdgeS001G001082P08LogH0 := by
  have hBridge1 : q11EdgeS001G001082P08LogY = N3.frac (-364716301973) (1834306953579) := rfl
  have hInt2 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-364716301973 : Int) * (-364716301973 : Int) * (3364681999948271660909241 : Int) = (133017980924860523692729 : Int) * 1834306953579 * 1834306953579 := rfl
  have hBridge6 : (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogY) = N3.frac (133017980924860523692729) (3364681999948271660909241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P08LogY ^ 2) = (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogY) := pow_two q11EdgeS001G001082P08LogY
  have hBridge8 : (q11EdgeS001G001082P08LogY ^ 2) = N3.frac (133017980924860523692729) (3364681999948271660909241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P08LogH0 = N3.frac (168269116826880535369640256886551734958330145078864674622255292293336009484986131137142537067405454929659693295692124205357612) (166027815444815038621177816622631080985873841677067970347000120690920059698675193904396145426923496685800158321447406808447385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P08LogH1 = N3.frac (16849612108693544057703938321314737420431597398657155077001737854037814011160671983726138755409102763) (49344281405305920839443761796979670749571677691574501285110747414692328801242179378002535030817045985) := rfl
  have hInt19 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49344281405305920839443761796979670749571677691574501285110747414692328801242179378002535030817045985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (166027815444815038621177816622631080985873841677067970347000120690920059698675193904396145426923496685800158321447406808447385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133017980924860523692729 : Int) * (16849612108693544057703938321314737420431597398657155077001737854037814011160671983726138755409102763 : Int) * (166027815444815038621177816622631080985873841677067970347000120690920059698675193904396145426923496685800158321447406808447385 : Int) = (2241301382065496748462440263920653972456303401796704275255171602415949786310937232746391640481958243859534974244717396910227 : Int) * 3364681999948271660909241 * 49344281405305920839443761796979670749571677691574501285110747414692328801242179378002535030817045985 := rfl
  have hBridge23 : ((q11EdgeS001G001082P08LogY ^ 2) * q11EdgeS001G001082P08LogH1) = N3.frac (2241301382065496748462440263920653972456303401796704275255171602415949786310937232746391640481958243859534974244717396910227) (166027815444815038621177816622631080985873841677067970347000120690920059698675193904396145426923496685800158321447406808447385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166027815444815038621177816622631080985873841677067970347000120690920059698675193904396145426923496685800158321447406808447385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (166027815444815038621177816622631080985873841677067970347000120690920059698675193904396145426923496685800158321447406808447385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 166027815444815038621177816622631080985873841677067970347000120690920059698675193904396145426923496685800158321447406808447385 + (2241301382065496748462440263920653972456303401796704275255171602415949786310937232746391640481958243859534974244717396910227 : Int) * 1) * (166027815444815038621177816622631080985873841677067970347000120690920059698675193904396145426923496685800158321447406808447385 : Int) = (168269116826880535369640256886551734958330145078864674622255292293336009484986131137142537067405454929659693295692124205357612 : Int) * 1 * 166027815444815038621177816622631080985873841677067970347000120690920059698675193904396145426923496685800158321447406808447385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082P08LogY ^ 2) * q11EdgeS001G001082P08LogH1)) = N3.frac (168269116826880535369640256886551734958330145078864674622255292293336009484986131137142537067405454929659693295692124205357612) (166027815444815038621177816622631080985873841677067970347000120690920059698675193904396145426923496685800158321447406808447385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (166027815444815038621177816622631080985873841677067970347000120690920059698675193904396145426923496685800158321447406808447385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (166027815444815038621177816622631080985873841677067970347000120690920059698675193904396145426923496685800158321447406808447385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (168269116826880535369640256886551734958330145078864674622255292293336009484986131137142537067405454929659693295692124205357612 : Int) * 166027815444815038621177816622631080985873841677067970347000120690920059698675193904396145426923496685800158321447406808447385 = (168269116826880535369640256886551734958330145078864674622255292293336009484986131137142537067405454929659693295692124205357612 : Int) * 166027815444815038621177816622631080985873841677067970347000120690920059698675193904396145426923496685800158321447406808447385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082P08LogY ^ 2) * q11EdgeS001G001082P08LogH1)) = q11EdgeS001G001082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P08LogY ^ 2) 0 5 q11EdgeS001G001082P08LogH1 q11EdgeS001G001082P08LogH0 q11EdgeS001G001082P08LogH1_exact hBridge32
theorem q11EdgeS001G001082P08LogP0_exact : (q11EdgeS001G001082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G001082P08LogP0 := by
  have hBridge1 : q11EdgeS001G001082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G001082P08LogP1_exact : (q11EdgeS001G001082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G001082P08LogP1 := by
  have hBridge1 : q11EdgeS001G001082P08LogP1 = N3.frac (133017980924860523692729) (3364681999948271660909241) := rfl
  have hBridge2 : q11EdgeS001G001082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082P08LogY = N3.frac (-364716301973) (1834306953579) := rfl
  have hInt4 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364716301973 : Int) * (-364716301973 : Int) * (3364681999948271660909241 : Int) = (133017980924860523692729 : Int) * 1834306953579 * 1834306953579 := rfl
  have hBridge8 : (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogY) = N3.frac (133017980924860523692729) (3364681999948271660909241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P08LogY ^ 2) = (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogY) := pow_two q11EdgeS001G001082P08LogY
  have hBridge10 : (q11EdgeS001G001082P08LogY ^ 2) = N3.frac (133017980924860523692729) (3364681999948271660909241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133017980924860523692729 : Int) * (3364681999948271660909241 : Int) = (133017980924860523692729 : Int) * 1 * 3364681999948271660909241 := rfl
  have hBridge15 : (q11EdgeS001G001082P08LogP0 * (q11EdgeS001G001082P08LogY ^ 2)) = N3.frac (133017980924860523692729) (3364681999948271660909241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133017980924860523692729 : Int) * 3364681999948271660909241 = (133017980924860523692729 : Int) * 3364681999948271660909241 := rfl
  have hBridge19 : (q11EdgeS001G001082P08LogP0 * (q11EdgeS001G001082P08LogY ^ 2)) = q11EdgeS001G001082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P08LogY ^ 2) 0 q11EdgeS001G001082P08LogP0 q11EdgeS001G001082P08LogP1 q11EdgeS001G001082P08LogP0_exact hBridge19
theorem q11EdgeS001G001082P08LogP2_exact : (q11EdgeS001G001082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G001082P08LogP2 := by
  have hBridge1 : q11EdgeS001G001082P08LogP2 = N3.frac (17693783249326558142064892820028939954407467441) (11321084960775901177145529473789088545646839196081) := rfl
  have hBridge2 : q11EdgeS001G001082P08LogP1 = N3.frac (133017980924860523692729) (3364681999948271660909241) := rfl
  have hBridge3 : q11EdgeS001G001082P08LogY = N3.frac (-364716301973) (1834306953579) := rfl
  have hInt4 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364716301973 : Int) * (-364716301973 : Int) * (3364681999948271660909241 : Int) = (133017980924860523692729 : Int) * 1834306953579 * 1834306953579 := rfl
  have hBridge8 : (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogY) = N3.frac (133017980924860523692729) (3364681999948271660909241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P08LogY ^ 2) = (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogY) := pow_two q11EdgeS001G001082P08LogY
  have hBridge10 : (q11EdgeS001G001082P08LogY ^ 2) = N3.frac (133017980924860523692729) (3364681999948271660909241) := hBridge9.trans hBridge8
  have hInt11 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11321084960775901177145529473789088545646839196081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133017980924860523692729 : Int) * (133017980924860523692729 : Int) * (11321084960775901177145529473789088545646839196081 : Int) = (17693783249326558142064892820028939954407467441 : Int) * 3364681999948271660909241 * 3364681999948271660909241 := rfl
  have hBridge15 : (q11EdgeS001G001082P08LogP1 * (q11EdgeS001G001082P08LogY ^ 2)) = N3.frac (17693783249326558142064892820028939954407467441) (11321084960775901177145529473789088545646839196081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11321084960775901177145529473789088545646839196081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11321084960775901177145529473789088545646839196081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17693783249326558142064892820028939954407467441 : Int) * 11321084960775901177145529473789088545646839196081 = (17693783249326558142064892820028939954407467441 : Int) * 11321084960775901177145529473789088545646839196081 := rfl
  have hBridge19 : (q11EdgeS001G001082P08LogP1 * (q11EdgeS001G001082P08LogY ^ 2)) = q11EdgeS001G001082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P08LogY ^ 2) 1 q11EdgeS001G001082P08LogP1 q11EdgeS001G001082P08LogP2 q11EdgeS001G001082P08LogP1_exact hBridge19
theorem q11EdgeS001G001082P08LogP3_exact : (q11EdgeS001G001082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G001082P08LogP3 := by
  have hBridge1 : q11EdgeS001G001082P08LogP3 = N3.frac (2353591322747536766487821809419535502941954835612303218265462155936489) (38091850787407759802794066531850675010052893503646350682472273081943884521) := rfl
  have hBridge2 : q11EdgeS001G001082P08LogP2 = N3.frac (17693783249326558142064892820028939954407467441) (11321084960775901177145529473789088545646839196081) := rfl
  have hBridge3 : q11EdgeS001G001082P08LogY = N3.frac (-364716301973) (1834306953579) := rfl
  have hInt4 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364716301973 : Int) * (-364716301973 : Int) * (3364681999948271660909241 : Int) = (133017980924860523692729 : Int) * 1834306953579 * 1834306953579 := rfl
  have hBridge8 : (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogY) = N3.frac (133017980924860523692729) (3364681999948271660909241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P08LogY ^ 2) = (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogY) := pow_two q11EdgeS001G001082P08LogY
  have hBridge10 : (q11EdgeS001G001082P08LogY ^ 2) = N3.frac (133017980924860523692729) (3364681999948271660909241) := hBridge9.trans hBridge8
  have hInt11 : (11321084960775901177145529473789088545646839196081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38091850787407759802794066531850675010052893503646350682472273081943884521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17693783249326558142064892820028939954407467441 : Int) * (133017980924860523692729 : Int) * (38091850787407759802794066531850675010052893503646350682472273081943884521 : Int) = (2353591322747536766487821809419535502941954835612303218265462155936489 : Int) * 11321084960775901177145529473789088545646839196081 * 3364681999948271660909241 := rfl
  have hBridge15 : (q11EdgeS001G001082P08LogP2 * (q11EdgeS001G001082P08LogY ^ 2)) = N3.frac (2353591322747536766487821809419535502941954835612303218265462155936489) (38091850787407759802794066531850675010052893503646350682472273081943884521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38091850787407759802794066531850675010052893503646350682472273081943884521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38091850787407759802794066531850675010052893503646350682472273081943884521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2353591322747536766487821809419535502941954835612303218265462155936489 : Int) * 38091850787407759802794066531850675010052893503646350682472273081943884521 = (2353591322747536766487821809419535502941954835612303218265462155936489 : Int) * 38091850787407759802794066531850675010052893503646350682472273081943884521 := rfl
  have hBridge19 : (q11EdgeS001G001082P08LogP2 * (q11EdgeS001G001082P08LogY ^ 2)) = q11EdgeS001G001082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P08LogY ^ 2) 2 q11EdgeS001G001082P08LogP2 q11EdgeS001G001082P08LogP3 q11EdgeS001G001082P08LogP2_exact hBridge19
theorem q11EdgeS001G001082P08LogP4_exact : (q11EdgeS001G001082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G001082P08LogP4 := by
  have hBridge1 : q11EdgeS001G001082P08LogP4 = N3.frac (313069965674149093968891365920165733642523135369730434565422090747570453534164105143475088481) (128166964689106287894659121550596547401484877120972730610677266012187867016213452929876714365758561) := rfl
  have hBridge2 : q11EdgeS001G001082P08LogP3 = N3.frac (2353591322747536766487821809419535502941954835612303218265462155936489) (38091850787407759802794066531850675010052893503646350682472273081943884521) := rfl
  have hBridge3 : q11EdgeS001G001082P08LogY = N3.frac (-364716301973) (1834306953579) := rfl
  have hInt4 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364716301973 : Int) * (-364716301973 : Int) * (3364681999948271660909241 : Int) = (133017980924860523692729 : Int) * 1834306953579 * 1834306953579 := rfl
  have hBridge8 : (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogY) = N3.frac (133017980924860523692729) (3364681999948271660909241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P08LogY ^ 2) = (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogY) := pow_two q11EdgeS001G001082P08LogY
  have hBridge10 : (q11EdgeS001G001082P08LogY ^ 2) = N3.frac (133017980924860523692729) (3364681999948271660909241) := hBridge9.trans hBridge8
  have hInt11 : (38091850787407759802794066531850675010052893503646350682472273081943884521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128166964689106287894659121550596547401484877120972730610677266012187867016213452929876714365758561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2353591322747536766487821809419535502941954835612303218265462155936489 : Int) * (133017980924860523692729 : Int) * (128166964689106287894659121550596547401484877120972730610677266012187867016213452929876714365758561 : Int) = (313069965674149093968891365920165733642523135369730434565422090747570453534164105143475088481 : Int) * 38091850787407759802794066531850675010052893503646350682472273081943884521 * 3364681999948271660909241 := rfl
  have hBridge15 : (q11EdgeS001G001082P08LogP3 * (q11EdgeS001G001082P08LogY ^ 2)) = N3.frac (313069965674149093968891365920165733642523135369730434565422090747570453534164105143475088481) (128166964689106287894659121550596547401484877120972730610677266012187867016213452929876714365758561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128166964689106287894659121550596547401484877120972730610677266012187867016213452929876714365758561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128166964689106287894659121550596547401484877120972730610677266012187867016213452929876714365758561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (313069965674149093968891365920165733642523135369730434565422090747570453534164105143475088481 : Int) * 128166964689106287894659121550596547401484877120972730610677266012187867016213452929876714365758561 = (313069965674149093968891365920165733642523135369730434565422090747570453534164105143475088481 : Int) * 128166964689106287894659121550596547401484877120972730610677266012187867016213452929876714365758561 := rfl
  have hBridge19 : (q11EdgeS001G001082P08LogP3 * (q11EdgeS001G001082P08LogY ^ 2)) = q11EdgeS001G001082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P08LogY ^ 2) 3 q11EdgeS001G001082P08LogP3 q11EdgeS001G001082P08LogP4 q11EdgeS001G001082P08LogP3_exact hBridge19
theorem q11EdgeS001G001082P08LogP5_exact : (q11EdgeS001G001082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G001082P08LogP5 := by
  have hBridge1 : q11EdgeS001G001082P08LogP5 = N3.frac (41643934722190703104430335213673929285431473255961226068514721481350058407420120391120611807153215141943290131354649) (431241079077441658756306017201639171391880108252124598303896417379013142074481023128301676433567523859221190445317939762201) := rfl
  have hBridge2 : q11EdgeS001G001082P08LogP4 = N3.frac (313069965674149093968891365920165733642523135369730434565422090747570453534164105143475088481) (128166964689106287894659121550596547401484877120972730610677266012187867016213452929876714365758561) := rfl
  have hBridge3 : q11EdgeS001G001082P08LogY = N3.frac (-364716301973) (1834306953579) := rfl
  have hInt4 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364716301973 : Int) * (-364716301973 : Int) * (3364681999948271660909241 : Int) = (133017980924860523692729 : Int) * 1834306953579 * 1834306953579 := rfl
  have hBridge8 : (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogY) = N3.frac (133017980924860523692729) (3364681999948271660909241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P08LogY ^ 2) = (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogY) := pow_two q11EdgeS001G001082P08LogY
  have hBridge10 : (q11EdgeS001G001082P08LogY ^ 2) = N3.frac (133017980924860523692729) (3364681999948271660909241) := hBridge9.trans hBridge8
  have hInt11 : (128166964689106287894659121550596547401484877120972730610677266012187867016213452929876714365758561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (431241079077441658756306017201639171391880108252124598303896417379013142074481023128301676433567523859221190445317939762201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (313069965674149093968891365920165733642523135369730434565422090747570453534164105143475088481 : Int) * (133017980924860523692729 : Int) * (431241079077441658756306017201639171391880108252124598303896417379013142074481023128301676433567523859221190445317939762201 : Int) = (41643934722190703104430335213673929285431473255961226068514721481350058407420120391120611807153215141943290131354649 : Int) * 128166964689106287894659121550596547401484877120972730610677266012187867016213452929876714365758561 * 3364681999948271660909241 := rfl
  have hBridge15 : (q11EdgeS001G001082P08LogP4 * (q11EdgeS001G001082P08LogY ^ 2)) = N3.frac (41643934722190703104430335213673929285431473255961226068514721481350058407420120391120611807153215141943290131354649) (431241079077441658756306017201639171391880108252124598303896417379013142074481023128301676433567523859221190445317939762201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (431241079077441658756306017201639171391880108252124598303896417379013142074481023128301676433567523859221190445317939762201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (431241079077441658756306017201639171391880108252124598303896417379013142074481023128301676433567523859221190445317939762201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41643934722190703104430335213673929285431473255961226068514721481350058407420120391120611807153215141943290131354649 : Int) * 431241079077441658756306017201639171391880108252124598303896417379013142074481023128301676433567523859221190445317939762201 = (41643934722190703104430335213673929285431473255961226068514721481350058407420120391120611807153215141943290131354649 : Int) * 431241079077441658756306017201639171391880108252124598303896417379013142074481023128301676433567523859221190445317939762201 := rfl
  have hBridge19 : (q11EdgeS001G001082P08LogP4 * (q11EdgeS001G001082P08LogY ^ 2)) = q11EdgeS001G001082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P08LogY ^ 2) 4 q11EdgeS001G001082P08LogP4 q11EdgeS001G001082P08LogP5 q11EdgeS001G001082P08LogP4_exact hBridge19
theorem q11EdgeS001G001082P08LogP6_exact : (q11EdgeS001G001082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G001082P08LogP6 := by
  have hBridge1 : q11EdgeS001G001082P08LogP6 = N3.frac (5539392114512499777522166875915381465823646673554281246093641298288315757893925687604937955120176399150997721693360192877652802024601647121) (1450989096410137170499102524097187646924564146165333252026972559983495341584918539617794569890863390522766649804918719281683961707572676390983399441) := rfl
  have hBridge2 : q11EdgeS001G001082P08LogP5 = N3.frac (41643934722190703104430335213673929285431473255961226068514721481350058407420120391120611807153215141943290131354649) (431241079077441658756306017201639171391880108252124598303896417379013142074481023128301676433567523859221190445317939762201) := rfl
  have hBridge3 : q11EdgeS001G001082P08LogY = N3.frac (-364716301973) (1834306953579) := rfl
  have hInt4 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-364716301973 : Int) * (-364716301973 : Int) * (3364681999948271660909241 : Int) = (133017980924860523692729 : Int) * 1834306953579 * 1834306953579 := rfl
  have hBridge8 : (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogY) = N3.frac (133017980924860523692729) (3364681999948271660909241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P08LogY ^ 2) = (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogY) := pow_two q11EdgeS001G001082P08LogY
  have hBridge10 : (q11EdgeS001G001082P08LogY ^ 2) = N3.frac (133017980924860523692729) (3364681999948271660909241) := hBridge9.trans hBridge8
  have hInt11 : (431241079077441658756306017201639171391880108252124598303896417379013142074481023128301676433567523859221190445317939762201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1450989096410137170499102524097187646924564146165333252026972559983495341584918539617794569890863390522766649804918719281683961707572676390983399441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41643934722190703104430335213673929285431473255961226068514721481350058407420120391120611807153215141943290131354649 : Int) * (133017980924860523692729 : Int) * (1450989096410137170499102524097187646924564146165333252026972559983495341584918539617794569890863390522766649804918719281683961707572676390983399441 : Int) = (5539392114512499777522166875915381465823646673554281246093641298288315757893925687604937955120176399150997721693360192877652802024601647121 : Int) * 431241079077441658756306017201639171391880108252124598303896417379013142074481023128301676433567523859221190445317939762201 * 3364681999948271660909241 := rfl
  have hBridge15 : (q11EdgeS001G001082P08LogP5 * (q11EdgeS001G001082P08LogY ^ 2)) = N3.frac (5539392114512499777522166875915381465823646673554281246093641298288315757893925687604937955120176399150997721693360192877652802024601647121) (1450989096410137170499102524097187646924564146165333252026972559983495341584918539617794569890863390522766649804918719281683961707572676390983399441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1450989096410137170499102524097187646924564146165333252026972559983495341584918539617794569890863390522766649804918719281683961707572676390983399441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1450989096410137170499102524097187646924564146165333252026972559983495341584918539617794569890863390522766649804918719281683961707572676390983399441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5539392114512499777522166875915381465823646673554281246093641298288315757893925687604937955120176399150997721693360192877652802024601647121 : Int) * 1450989096410137170499102524097187646924564146165333252026972559983495341584918539617794569890863390522766649804918719281683961707572676390983399441 = (5539392114512499777522166875915381465823646673554281246093641298288315757893925687604937955120176399150997721693360192877652802024601647121 : Int) * 1450989096410137170499102524097187646924564146165333252026972559983495341584918539617794569890863390522766649804918719281683961707572676390983399441 := rfl
  have hBridge19 : (q11EdgeS001G001082P08LogP5 * (q11EdgeS001G001082P08LogY ^ 2)) = q11EdgeS001G001082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P08LogY ^ 2) 5 q11EdgeS001G001082P08LogP5 q11EdgeS001G001082P08LogP6 q11EdgeS001G001082P08LogP5_exact hBridge19
def q11EdgeS001G001082P08LogPositive : QI := ⟨((318987878897 : Rat) / 1099511627776), ((318987882375 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G001082P08LogPositive_exact : logPos q11EdgeS001G001082P08LogArgument q11EdgeS001G001082P08LogK = q11EdgeS001G001082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G001082P08LogArgument q11EdgeS001G001082P08LogK q11EdgeS001G001082P08LogDown q11EdgeS001G001082P08LogUp q11EdgeS001G001082P08LogY q11EdgeS001G001082P08LogH0 q11EdgeS001G001082P08LogP6 q11EdgeS001G001082P08LogPositive
    q11EdgeS001G001082P08LogDown_exact q11EdgeS001G001082P08LogUp_exact q11EdgeS001G001082P08LogY_exact q11EdgeS001G001082P08LogH0_exact q11EdgeS001G001082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P08LogDown = N3.frac (734795325803) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G001082P08LogUp = N3.frac (183698831451) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G001082P08LogY = N3.frac (-364716301973) (1834306953579) := rfl
  have hBridge7 : q11EdgeS001G001082P08LogH0 = N3.frac (168269116826880535369640256886551734958330145078864674622255292293336009484986131137142537067405454929659693295692124205357612) (166027815444815038621177816622631080985873841677067970347000120690920059698675193904396145426923496685800158321447406808447385) := rfl
  have hBridge8 : q11EdgeS001G001082P08LogP6 = N3.frac (5539392114512499777522166875915381465823646673554281246093641298288315757893925687604937955120176399150997721693360192877652802024601647121) (1450989096410137170499102524097187646924564146165333252026972559983495341584918539617794569890863390522766649804918719281683961707572676390983399441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (734795325803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734795325802 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G001082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1834306953579 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1834306953578 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-364716301973 : Int) * 1 < (0 : Int) * 1834306953579 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364716301972 rfl
  have hBridge16 : q11EdgeS001G001082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G001082P08LogY) = N3.frac (364716301973) (1834306953579) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-364716301973) (1834306953579))
  have hInt18 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (166027815444815038621177816622631080985873841677067970347000120690920059698675193904396145426923496685800158321447406808447385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (304545976357955118284337909441913124830797878459887912992122498906106899352497707632990004093650291572024391358610079000672625982258940915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-364716301973 : Int) * (168269116826880535369640256886551734958330145078864674622255292293336009484986131137142537067405454929659693295692124205357612 : Int) * (304545976357955118284337909441913124830797878459887912992122498906106899352497707632990004093650291572024391358610079000672625982258940915 : Int) = (-61370490025362576901469623107012895369749397764412108569532850890353715730880994013531055425419193755753206174158212351719029482646168476 : Int) * 1834306953579 * 166027815444815038621177816622631080985873841677067970347000120690920059698675193904396145426923496685800158321447406808447385 := rfl
  have hBridge22 : (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogH0) = N3.frac (-61370490025362576901469623107012895369749397764412108569532850890353715730880994013531055425419193755753206174158212351719029482646168476) (304545976357955118284337909441913124830797878459887912992122498906106899352497707632990004093650291572024391358610079000672625982258940915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (304545976357955118284337909441913124830797878459887912992122498906106899352497707632990004093650291572024391358610079000672625982258940915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (304545976357955118284337909441913124830797878459887912992122498906106899352497707632990004093650291572024391358610079000672625982258940915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-61370490025362576901469623107012895369749397764412108569532850890353715730880994013531055425419193755753206174158212351719029482646168476 : Int) * (304545976357955118284337909441913124830797878459887912992122498906106899352497707632990004093650291572024391358610079000672625982258940915 : Int) = (-122740980050725153802939246214025790739498795528824217139065701780707431461761988027062110850838387511506412348316424703438058965292336952 : Int) * 1 * 304545976357955118284337909441913124830797878459887912992122498906106899352497707632990004093650291572024391358610079000672625982258940915 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogH0)) = N3.frac (-122740980050725153802939246214025790739498795528824217139065701780707431461761988027062110850838387511506412348316424703438058965292336952) (304545976357955118284337909441913124830797878459887912992122498906106899352497707632990004093650291572024391358610079000672625982258940915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1450989096410137170499102524097187646924564146165333252026972559983495341584918539617794569890863390522766649804918719281683961707572676390983399441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2661559389112424638351719661930301709951708727374901712384905063241552182542769919937194376515158224375875073646360390615295994972881326885484375732582001549339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (364716301973 : Int) * (5539392114512499777522166875915381465823646673554281246093641298288315757893925687604937955120176399150997721693360192877652802024601647121 : Int) * (2661559389112424638351719661930301709951708727374901712384905063241552182542769919937194376515158224375875073646360390615295994972881326885484375732582001549339 : Int) = (2020306607183395864541869932017652287484824499356080192157259206381665137973615359582944214365539377097783065889350569014623543186654200106415822069733 : Int) * 1834306953579 * 1450989096410137170499102524097187646924564146165333252026972559983495341584918539617794569890863390522766649804918719281683961707572676390983399441 := rfl
  have hBridge32 : ((-q11EdgeS001G001082P08LogY) * q11EdgeS001G001082P08LogP6) = N3.frac (2020306607183395864541869932017652287484824499356080192157259206381665137973615359582944214365539377097783065889350569014623543186654200106415822069733) (2661559389112424638351719661930301709951708727374901712384905063241552182542769919937194376515158224375875073646360390615295994972881326885484375732582001549339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1834306953579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-364716301973 : Int) * (-364716301973 : Int) * (3364681999948271660909241 : Int) = (133017980924860523692729 : Int) * 1834306953579 * 1834306953579 := rfl
  have hBridge37 : (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogY) = N3.frac (133017980924860523692729) (3364681999948271660909241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G001082P08LogY ^ 2) = (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogY) := pow_two q11EdgeS001G001082P08LogY
  have hBridge39 : (q11EdgeS001G001082P08LogY ^ 2) = N3.frac (133017980924860523692729) (3364681999948271660909241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3364681999948271660909241 - (133017980924860523692729 : Int) * 1) * (3364681999948271660909241 : Int) = (3231664019023411137216512 : Int) * 1 * 3364681999948271660909241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G001082P08LogY ^ 2)) = N3.frac (3231664019023411137216512) (3364681999948271660909241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2661559389112424638351719661930301709951708727374901712384905063241552182542769919937194376515158224375875073646360390615295994972881326885484375732582001549339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3364681999948271660909241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2556338373855475293032822181632027102238342228667413788636219234680629707962454246176781833076109641617327563938705814232471127002627810544588292511446280962048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3231664019023411137216512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2020306607183395864541869932017652287484824499356080192157259206381665137973615359582944214365539377097783065889350569014623543186654200106415822069733 : Int) * 3364681999948271660909241 * (2556338373855475293032822181632027102238342228667413788636219234680629707962454246176781833076109641617327563938705814232471127002627810544588292511446280962048 : Int) = (2020306607183395864541869932017652287484824499356080192157259206381665137973615359582944214365539377097783065889350569014623543186654200106415822069733 : Int) * 2661559389112424638351719661930301709951708727374901712384905063241552182542769919937194376515158224375875073646360390615295994972881326885484375732582001549339 * (3231664019023411137216512 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G001082P08LogY) * q11EdgeS001G001082P08LogP6) / ((1 : Rat) - (q11EdgeS001G001082P08LogY ^ 2))) = N3.frac (2020306607183395864541869932017652287484824499356080192157259206381665137973615359582944214365539377097783065889350569014623543186654200106415822069733) (2556338373855475293032822181632027102238342228667413788636219234680629707962454246176781833076109641617327563938705814232471127002627810544588292511446280962048) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2556338373855475293032822181632027102238342228667413788636219234680629707962454246176781833076109641617327563938705814232471127002627810544588292511446280962048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1278169186927737646516411090816013551119171114333706894318109617340314853981227123088390916538054820808663781969352907116235563501313905272294146255723140481024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2020306607183395864541869932017652287484824499356080192157259206381665137973615359582944214365539377097783065889350569014623543186654200106415822069733 : Int) * (1278169186927737646516411090816013551119171114333706894318109617340314853981227123088390916538054820808663781969352907116235563501313905272294146255723140481024 : Int) = (2020306607183395864541869932017652287484824499356080192157259206381665137973615359582944214365539377097783065889350569014623543186654200106415822069733 : Int) * 1 * 2556338373855475293032822181632027102238342228667413788636219234680629707962454246176781833076109641617327563938705814232471127002627810544588292511446280962048 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G001082P08LogY) * q11EdgeS001G001082P08LogP6) / ((1 : Rat) - (q11EdgeS001G001082P08LogY ^ 2)))) = N3.frac (2020306607183395864541869932017652287484824499356080192157259206381665137973615359582944214365539377097783065889350569014623543186654200106415822069733) (1278169186927737646516411090816013551119171114333706894318109617340314853981227123088390916538054820808663781969352907116235563501313905272294146255723140481024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G001082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G001082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G001082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G001082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((183698831451 : Int) * 1099511627776 - (734795325803 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G001082P08LogUp - q11EdgeS001G001082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734795325803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (734795325803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (734795325803 : Int) = (1 : Int) * 1099511627776 * (734795325803 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G001082P08LogUp - q11EdgeS001G001082P08LogDown) / q11EdgeS001G001082P08LogDown) = N3.frac (1) (734795325803) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (304545976357955118284337909441913124830797878459887912992122498906106899352497707632990004093650291572024391358610079000672625982258940915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1278169186927737646516411090816013551119171114333706894318109617340314853981227123088390916538054820808663781969352907116235563501313905272294146255723140481024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6390845934638688232582055454080067755595855571668534471590548086701574269906135615441954582690274104043318909846764535581177817506569526361470731278615702405120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-122740980050725153802939246214025790739498795528824217139065701780707431461761988027062110850838387511506412348316424703438058965292336952 : Int) * 1278169186927737646516411090816013551119171114333706894318109617340314853981227123088390916538054820808663781969352907116235563501313905272294146255723140481024 - (2020306607183395864541869932017652287484824499356080192157259206381665137973615359582944214365539377097783065889350569014623543186654200106415822069733 : Int) * 304545976357955118284337909441913124830797878459887912992122498906106899352497707632990004093650291572024391358610079000672625982258940915) * (6390845934638688232582055454080067755595855571668534471590548086701574269906135615441954582690274104043318909846764535581177817506569526361470731278615702405120 : Int) = (-2575698769124901739353709628102975681301488260730396454716845130497943036573828741217293482840609482485279074276312547586880927162576635797192093104331116076921 : Int) * 304545976357955118284337909441913124830797878459887912992122498906106899352497707632990004093650291572024391358610079000672625982258940915 * 1278169186927737646516411090816013551119171114333706894318109617340314853981227123088390916538054820808663781969352907116235563501313905272294146255723140481024 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082P08LogY) * q11EdgeS001G001082P08LogP6) / ((1 : Rat) - (q11EdgeS001G001082P08LogY ^ 2))))) = N3.frac (-2575698769124901739353709628102975681301488260730396454716845130497943036573828741217293482840609482485279074276312547586880927162576635797192093104331116076921) (6390845934638688232582055454080067755595855571668534471590548086701574269906135615441954582690274104043318909846764535581177817506569526361470731278615702405120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G001082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6390845934638688232582055454080067755595855571668534471590548086701574269906135615441954582690274104043318909846764535581177817506569526361470731278615702405120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (609478562797421286829190774353033805427156026045659491690687950773389269819844781440921266812350664524394885048557714040868551016480400692126343849050112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2575698769124901739353709628102975681301488260730396454716845130497943036573828741217293482840609482485279074276312547586880927162576635797192093104331116076921 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 6390845934638688232582055454080067755595855571668534471590548086701574269906135615441954582690274104043318909846764535581177817506569526361470731278615702405120) * (609478562797421286829190774353033805427156026045659491690687950773389269819844781440921266812350664524394885048557714040868551016480400692126343849050112000000000000000000000 : Int) = (176820571123399117686020190142478816964666769309843272235843119059691306563653790743585469109977703873361651553127782833192428021717222387238487034099199215116584308649989079 : Int) * 6390845934638688232582055454080067755595855571668534471590548086701574269906135615441954582690274104043318909846764535581177817506569526361470731278615702405120 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082P08LogY) * q11EdgeS001G001082P08LogP6) / ((1 : Rat) - (q11EdgeS001G001082P08LogY ^ 2))))) + ((q11EdgeS001G001082P08LogK : Rat) * L2.lo)) = N3.frac (176820571123399117686020190142478816964666769309843272235843119059691306563653790743585469109977703873361651553127782833192428021717222387238487034099199215116584308649989079) (609478562797421286829190774353033805427156026045659491690687950773389269819844781440921266812350664524394885048557714040868551016480400692126343849050112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (304545976357955118284337909441913124830797878459887912992122498906106899352497707632990004093650291572024391358610079000672625982258940915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1278169186927737646516411090816013551119171114333706894318109617340314853981227123088390916538054820808663781969352907116235563501313905272294146255723140481024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (304325996887556582503907402575241321695040741508025451028121337461979727138387410259140694413822576383015186183179263599103705595550929826736701489457890590720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-122740980050725153802939246214025790739498795528824217139065701780707431461761988027062110850838387511506412348316424703438058965292336952 : Int) * 1278169186927737646516411090816013551119171114333706894318109617340314853981227123088390916538054820808663781969352907116235563501313905272294146255723140481024 + (2020306607183395864541869932017652287484824499356080192157259206381665137973615359582944214365539377097783065889350569014623543186654200106415822069733 : Int) * 304545976357955118284337909441913124830797878459887912992122498906106899352497707632990004093650291572024391358610079000672625982258940915) * (304325996887556582503907402575241321695040741508025451028121337461979727138387410259140694413822576383015186183179263599103705595550929826736701489457890590720 : Int) = (-122652321377230269881892903937346493386903113613435783864573486139302427274151302927673327952912730420470728728499137556827392238873390663364290097151090256171 : Int) * 304545976357955118284337909441913124830797878459887912992122498906106899352497707632990004093650291572024391358610079000672625982258940915 * 1278169186927737646516411090816013551119171114333706894318109617340314853981227123088390916538054820808663781969352907116235563501313905272294146255723140481024 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P08LogY) * q11EdgeS001G001082P08LogP6) / ((1 : Rat) - (q11EdgeS001G001082P08LogY ^ 2))))) = N3.frac (-122652321377230269881892903937346493386903113613435783864573486139302427274151302927673327952912730420470728728499137556827392238873390663364290097151090256171) (304325996887556582503907402575241321695040741508025451028121337461979727138387410259140694413822576383015186183179263599103705595550929826736701489457890590720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (304325996887556582503907402575241321695040741508025451028121337461979727138387410259140694413822576383015186183179263599103705595550929826736701489457890590720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734795325803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2130281978212896077527351818026689251865285190556178157196849362233858089968711871813984860896758034681106303282254845193725939168856508787156910426205234135040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-122652321377230269881892903937346493386903113613435783864573486139302427274151302927673327952912730420470728728499137556827392238873390663364290097151090256171 : Int) * 734795325803 + (1 : Int) * 304325996887556582503907402575241321695040741508025451028121337461979727138387410259140694413822576383015186183179263599103705595550929826736701489457890590720) * (2130281978212896077527351818026689251865285190556178157196849362233858089968711871813984860896758034681106303282254845193725939168856508787156910426205234135040 : Int) = (-858566249637712739024350185187818847689127831834290406879527140921987327997522788231426464891766971130317210747701291447694074363759539713743641424447402729517 : Int) * 304325996887556582503907402575241321695040741508025451028121337461979727138387410259140694413822576383015186183179263599103705595550929826736701489457890590720 * 734795325803 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P08LogY) * q11EdgeS001G001082P08LogP6) / ((1 : Rat) - (q11EdgeS001G001082P08LogY ^ 2))))) + ((q11EdgeS001G001082P08LogUp - q11EdgeS001G001082P08LogDown) / q11EdgeS001G001082P08LogDown)) = N3.frac (-858566249637712739024350185187818847689127831834290406879527140921987327997522788231426464891766971130317210747701291447694074363759539713743641424447402729517) (2130281978212896077527351818026689251865285190556178157196849362233858089968711871813984860896758034681106303282254845193725939168856508787156910426205234135040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G001082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2130281978212896077527351818026689251865285190556178157196849362233858089968711871813984860896758034681106303282254845193725939168856508787156910426205234135040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (203159520932473762276396924784344601809052008681886497230229316924463089939948260480307088937450221508131628349519238013622850338826800230708781283016704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-858566249637712739024350185187818847689127831834290406879527140921987327997522788231426464891766971130317210747701291447694074363759539713743641424447402729517 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2130281978212896077527351818026689251865285190556178157196849362233858089968711871813984860896758034681106303282254845193725939168856508787156910426205234135040) * (203159520932473762276396924784344601809052008681886497230229316924463089939948260480307088937450221508131628349519238013622850338826800230708781283016704000000000000000000000 : Int) = (58940191016981031244736130633753347595281952020008961108957096971352841115498520451773784351662143480838459905167392968140216097327752526942958337503162910990153815318690147 : Int) * 2130281978212896077527351818026689251865285190556178157196849362233858089968711871813984860896758034681106303282254845193725939168856508787156910426205234135040 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P08LogY) * q11EdgeS001G001082P08LogP6) / ((1 : Rat) - (q11EdgeS001G001082P08LogY ^ 2))))) + ((q11EdgeS001G001082P08LogUp - q11EdgeS001G001082P08LogDown) / q11EdgeS001G001082P08LogDown)) + ((q11EdgeS001G001082P08LogK : Rat) * L2.hi)) = N3.frac (58940191016981031244736130633753347595281952020008961108957096971352841115498520451773784351662143480838459905167392968140216097327752526942958337503162910990153815318690147) (203159520932473762276396924784344601809052008681886497230229316924463089939948260480307088937450221508131628349519238013622850338826800230708781283016704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (609478562797421286829190774353033805427156026045659491690687950773389269819844781440921266812350664524394885048557714040868551016480400692126343849050112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (318987878897 : Int) * 609478562797421286829190774353033805427156026045659491690687950773389269819844781440921266812350664524394885048557714040868551016480400692126343849050112000000000000000000000 ≤ (176820571123399117686020190142478816964666769309843272235843119059691306563653790743585469109977703873361651553127782833192428021717222387238487034099199215116584308649989079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229113862118441888922712354274815209904248627546428985171165096347308268978514353642212149661619970239682996069501756455102358611944335233702971730650734816889089295913058304 rfl
  have hInt115 : (176820571123399117686020190142478816964666769309843272235843119059691306563653790743585469109977703873361651553127782833192428021717222387238487034099199215116584308649989079 : Int) * 1099511627776 < ((318987878897 : Int)+1) * 609478562797421286829190774353033805427156026045659491690687950773389269819844781440921266812350664524394885048557714040868551016480400692126343849050112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 380364700678979397906478420078218595522907398499230506519522854426081000841330427798709117150730694284711888979055957585766192404536065458423372118399377183110910704086941695 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082P08LogY) * q11EdgeS001G001082P08LogP6) / ((1 : Rat) - (q11EdgeS001G001082P08LogY ^ 2))))) + ((q11EdgeS001G001082P08LogK : Rat) * L2.lo))) = N3.frac (318987878897) 1099511627776 := root129_rdn_cert (318987878897 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (203159520932473762276396924784344601809052008681886497230229316924463089939948260480307088937450221508131628349519238013622850338826800230708781283016704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((318987882375 : Int)-1) * 203159520932473762276396924784344601809052008681886497230229316924463089939948260480307088937450221508131628349519238013622850338826800230708781283016704000000000000000000000 < (58940191016981031244736130633753347595281952020008961108957096971352841115498520451773784351662143480838459905167392968140216097327752526942958337503162910990153815318690147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143055243350397705074080544429844569328747388120829640572642398875279405911310109641912287897824967169984381218469915100945827526620632213228260382119325389669887724142723071 rfl
  have hInt119 : (58940191016981031244736130633753347595281952020008961108957096971352841115498520451773784351662143480838459905167392968140216097327752526942958337503162910990153815318690147 : Int) * 1099511627776 ≤ (318987882375 : Int) * 203159520932473762276396924784344601809052008681886497230229316924463089939948260480307088937450221508131628349519238013622850338826800230708781283016704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60104277582076057202316380354500032480304620561056856657586918049183684028638150838394801039625254338147247131049322912677022812206168017480520900897378610330112275857276928 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P08LogY) * q11EdgeS001G001082P08LogP6) / ((1 : Rat) - (q11EdgeS001G001082P08LogY ^ 2))))) + ((q11EdgeS001G001082P08LogUp - q11EdgeS001G001082P08LogDown) / q11EdgeS001G001082P08LogDown)) + ((q11EdgeS001G001082P08LogK : Rat) * L2.hi))) = N3.frac (318987882375) 1099511627776 := root129_rup_cert (318987882375 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G001082P08LogPositive.lo = N3.frac (318987878897) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G001082P08LogPositive.hi = N3.frac (318987882375) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (318987878897 : Int) * 1099511627776 = (318987878897 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082P08LogY) * q11EdgeS001G001082P08LogP6) / ((1 : Rat) - (q11EdgeS001G001082P08LogY ^ 2))))) + ((q11EdgeS001G001082P08LogK : Rat) * L2.lo))) = q11EdgeS001G001082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (318987882375 : Int) * 1099511627776 = (318987882375 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G001082P08LogY * q11EdgeS001G001082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P08LogY) * q11EdgeS001G001082P08LogP6) / ((1 : Rat) - (q11EdgeS001G001082P08LogY ^ 2))))) + ((q11EdgeS001G001082P08LogUp - q11EdgeS001G001082P08LogDown) / q11EdgeS001G001082P08LogDown)) + ((q11EdgeS001G001082P08LogK : Rat) * L2.hi))) = q11EdgeS001G001082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G001082P08LogValue : QI := ⟨((318987878897 : Rat) / 1099511627776), ((318987882375 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G001082P08LogValue_exact : logI q11EdgeS001G001082P08LogArgument = q11EdgeS001G001082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G001082P08LogArgument q11EdgeS001G001082P08LogK q11EdgeS001G001082P08LogPositive q11EdgeS001G001082P08LogValue q11EdgeS001G001082P08LogK_exact q11EdgeS001G001082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P08LogArgument = N3.frac (53571858074718681573558697420836095762081) (40081148318636128665559733340702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40081148318636128665559733340702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40081148318636128665559733340702024999999 rfl
  have hInt7 : (0 : Int) * 40081148318636128665559733340702025000000 < (53571858074718681573558697420836095762081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53571858074718681573558697420836095762080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G001082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082P08LogPositive.lo = N3.frac (318987878897) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G001082P08LogPositive.hi = N3.frac (318987882375) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G001082P08LogValue.lo = N3.frac (318987878897) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G001082P08LogValue.hi = N3.frac (318987882375) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (318987878897 : Int) * 1099511627776 = (318987878897 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G001082P08LogPositive.lo = q11EdgeS001G001082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (318987882375 : Int) * 1099511627776 = (318987882375 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G001082P08LogPositive.hi = q11EdgeS001G001082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G001082P08AtanMagnitude : Rat := ((230996084233201427759 : Rat) / 14583111590000000000)
def q11EdgeS001G001082P08AtanReduced : Rat := ((14583111590000000000 : Rat) / 230996084233201427759)
def q11EdgeS001G001082P08AtanRatio : Rat := ((14583111590000000000 : Rat) / 230996084233201427759)
def q11EdgeS001G001082P08AtanDown : Rat := ((34706867035 : Rat) / 549755813888)
def q11EdgeS001G001082P08AtanUp : Rat := ((69413734071 : Rat) / 1099511627776)
def q11EdgeS001G001082P08AtanIndex : Nat := 0
theorem q11EdgeS001G001082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G001082P08AtanArgument = q11EdgeS001G001082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G001082P08AtanArgument = N3.frac (230996084233201427759) (14583111590000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt5 : (0 : Int) * 14583111590000000000 ≤ (230996084233201427759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230996084233201427759 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G001082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G001082P08AtanMagnitude = N3.frac (230996084233201427759) (14583111590000000000) := rfl
  have hInt8 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (230996084233201427759 : Int) * 14583111590000000000 = (230996084233201427759 : Int) * 14583111590000000000 := rfl
  have hBridge11 : q11EdgeS001G001082P08AtanArgument = q11EdgeS001G001082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G001082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G001082P08AtanMagnitude = q11EdgeS001G001082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G001082P08AtanMagnitude = N3.frac (230996084233201427759) (14583111590000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt5 : (1 : Int) * 14583111590000000000 < (230996084233201427759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216412972643201427758 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G001082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (230996084233201427759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (230996084233201427759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 14583111590000000000 * (230996084233201427759 : Int) = (14583111590000000000 : Int) * 1 * (230996084233201427759 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G001082P08AtanMagnitude) = N3.frac (14583111590000000000) (230996084233201427759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G001082P08AtanReduced = N3.frac (14583111590000000000) (230996084233201427759) := rfl
  have hInt14 : (230996084233201427759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (230996084233201427759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14583111590000000000 : Int) * 230996084233201427759 = (14583111590000000000 : Int) * 230996084233201427759 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G001082P08AtanMagnitude) = q11EdgeS001G001082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G001082P08AtanIndex_exact : atIdx q11EdgeS001G001082P08AtanReduced = q11EdgeS001G001082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G001082P08AtanReduced = N3.frac (14583111590000000000) (230996084233201427759) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (230996084233201427759 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230996084233201427758 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (14583111590000000000 : Int) * 8 < (1 : Int) * 230996084233201427759 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114331191513201427758 rfl
  have hBridge13 : q11EdgeS001G001082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G001082P08AtanIndex]
theorem q11EdgeS001G001082P08AtanRatio_exact : (q11EdgeS001G001082P08AtanReduced - (q11EdgeS001G001082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G001082P08AtanReduced * ((q11EdgeS001G001082P08AtanIndex : Rat) / 4)) = q11EdgeS001G001082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G001082P08AtanReduced = N3.frac (14583111590000000000) (230996084233201427759) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G001082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G001082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G001082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G001082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (230996084233201427759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (230996084233201427759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14583111590000000000 : Int) * 1 - (0 : Int) * 230996084233201427759) * (230996084233201427759 : Int) = (14583111590000000000 : Int) * 230996084233201427759 * 1 := rfl
  have hBridge16 : (q11EdgeS001G001082P08AtanReduced - ((q11EdgeS001G001082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (14583111590000000000) (230996084233201427759) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (230996084233201427759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14583111590000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 230996084233201427759 * 1 := rfl
  have hBridge22 : (q11EdgeS001G001082P08AtanReduced * ((q11EdgeS001G001082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G001082P08AtanReduced * ((q11EdgeS001G001082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (230996084233201427759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (230996084233201427759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (14583111590000000000 : Int) * 1 * (230996084233201427759 : Int) = (14583111590000000000 : Int) * 230996084233201427759 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082P08AtanReduced - ((q11EdgeS001G001082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082P08AtanReduced * ((q11EdgeS001G001082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14583111590000000000) (230996084233201427759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G001082P08AtanRatio = N3.frac (14583111590000000000) (230996084233201427759) := rfl
  have hInt35 : (230996084233201427759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (230996084233201427759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (14583111590000000000 : Int) * 230996084233201427759 = (14583111590000000000 : Int) * 230996084233201427759 := rfl
  have hBridge38 : ((q11EdgeS001G001082P08AtanReduced - ((q11EdgeS001G001082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082P08AtanReduced * ((q11EdgeS001G001082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G001082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G001082P08AtanDown_exact : rdn q11EdgeS001G001082P08AtanRatio = q11EdgeS001G001082P08AtanDown := by
  have hBridge1 : q11EdgeS001G001082P08AtanRatio = N3.frac (14583111590000000000) (230996084233201427759) := rfl
  have hInt2 : 0 < (230996084233201427759 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (69413734070 : Int) * 230996084233201427759 ≤ (14583111590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185187752632457950870 rfl
  have hInt4 : (14583111590000000000 : Int) * 1099511627776 < ((69413734070 : Int)+1) * 230996084233201427759 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45808331600743476888 rfl
  have hBridge5 : (rdn q11EdgeS001G001082P08AtanRatio) = N3.frac (69413734070) 1099511627776 := root129_rdn_cert (69413734070 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082P08AtanDown = N3.frac (34706867035) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (69413734070 : Int) * 549755813888 = (34706867035 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G001082P08AtanRatio) = q11EdgeS001G001082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G001082P08AtanUp_exact : rup q11EdgeS001G001082P08AtanRatio = q11EdgeS001G001082P08AtanUp := by
  have hBridge1 : q11EdgeS001G001082P08AtanRatio = N3.frac (14583111590000000000) (230996084233201427759) := rfl
  have hInt2 : 0 < (230996084233201427759 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((69413734071 : Int)-1) * 230996084233201427759 < (14583111590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185187752632457950869 rfl
  have hInt4 : (14583111590000000000 : Int) * 1099511627776 ≤ (69413734071 : Int) * 230996084233201427759 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45808331600743476889 rfl
  have hBridge5 : (rup q11EdgeS001G001082P08AtanRatio) = N3.frac (69413734071) 1099511627776 := root129_rup_cert (69413734071 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082P08AtanUp = N3.frac (69413734071) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (69413734071 : Int) * 1099511627776 = (69413734071 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G001082P08AtanRatio) = q11EdgeS001G001082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G001082P08AtanH0 : Rat := ((1745241639854700364071516743224962218671321621149345924581022757970016188483830323927569295835656168855607132009273227257 : Rat) / (693 * 2 ^ 390))
def q11EdgeS001G001082P08AtanH1 : Rat := ((1922798565487206334186704779655514901907495610005335693435111641133059088386823154745423377142111 : Rat) / (693 * 2 ^ 312))
def q11EdgeS001G001082P08AtanH2 : Rat := ((19077344428647038582069063802786852664018998408369687645694591782655134637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G001082P08AtanH3 : Rat := ((9015100332784918331258130066963811331909233916239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G001082P08AtanH4 : Rat := ((3313704904365763703220959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G001082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082P08AtanP1 : Rat := ((1204566619385169691225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G001082P08AtanP2 : Rat := ((1450980740537016266548700127588361842000625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G001082P08AtanP3 : Rat := ((1747802965421663732350634907603346772335632486723827967507015625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G001082P08AtanP4 : Rat := ((2105345109409348119946126784870415905431183038836599778534063400281118416302500390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G001082P08AtanP5 : Rat := ((2536028441080318677550774860884881157692303986193806260240075846335139043294989335386230628527473134765625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G001082P08AtanP6 : Rat := ((3054815205936761468448612525463128936764746460748861145559527310787623986380225976540621836259965679864524767419033593994140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G001082P08AtanH6_exact : hsum (-q11EdgeS001G001082P08AtanDown ^ 2) 6 0 = q11EdgeS001G001082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G001082P08AtanDown = N3.frac (34706867035) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34706867035 : Int) * (34706867035 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1204566619385169691225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanDown) = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P08AtanDown ^ 2) = (q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanDown) := pow_two q11EdgeS001G001082P08AtanDown
  have hBridge8 : (q11EdgeS001G001082P08AtanDown ^ 2) = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P08AtanDown ^ 2)) = N3.frac (-1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G001082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G001082P08AtanH5_exact : hsum (-q11EdgeS001G001082P08AtanDown ^ 2) 5 1 = q11EdgeS001G001082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G001082P08AtanDown = N3.frac (34706867035) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34706867035 : Int) * (34706867035 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1204566619385169691225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanDown) = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P08AtanDown ^ 2) = (q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanDown) := pow_two q11EdgeS001G001082P08AtanDown
  have hBridge8 : (q11EdgeS001G001082P08AtanDown ^ 2) = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P08AtanDown ^ 2)) = N3.frac (-1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1204566619385169691225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P08AtanDown ^ 2)) * q11EdgeS001G001082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082P08AtanDown ^ 2)) * q11EdgeS001G001082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082P08AtanDown ^ 2)) * q11EdgeS001G001082P08AtanH6)) = q11EdgeS001G001082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P08AtanDown ^ 2) 5 0 q11EdgeS001G001082P08AtanH6 q11EdgeS001G001082P08AtanH5 q11EdgeS001G001082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_65747fae0167a21b : q11EdgeS001G001082P08AtanH4 = N3.frac (3313704904365763703220959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G001082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P08AtanH4_exact : hsum (-q11EdgeS001G001082P08AtanDown ^ 2) 4 2 = q11EdgeS001G001082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G001082P08AtanDown = N3.frac (34706867035) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34706867035 : Int) * (34706867035 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1204566619385169691225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanDown) = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P08AtanDown ^ 2) = (q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanDown) := pow_two q11EdgeS001G001082P08AtanDown
  have hBridge8 : (q11EdgeS001G001082P08AtanDown ^ 2) = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P08AtanDown ^ 2)) = N3.frac (-1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P08AtanH4 = N3.frac (3313704904365763703220959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_65747fae0167a21b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1204566619385169691225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1204566619385169691225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P08AtanDown ^ 2)) * q11EdgeS001G001082P08AtanH5) = N3.frac (-1204566619385169691225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1204566619385169691225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3313704904365763703220959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082P08AtanDown ^ 2)) * q11EdgeS001G001082P08AtanH5)) = N3.frac (3313704904365763703220959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3313704904365763703220959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3313704904365763703220959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082P08AtanDown ^ 2)) * q11EdgeS001G001082P08AtanH5)) = q11EdgeS001G001082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P08AtanDown ^ 2) 4 1 q11EdgeS001G001082P08AtanH5 q11EdgeS001G001082P08AtanH4 q11EdgeS001G001082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9d431e673c1f1b7b : q11EdgeS001G001082P08AtanH3 = N3.frac (9015100332784918331258130066963811331909233916239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G001082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P08AtanH3_exact : hsum (-q11EdgeS001G001082P08AtanDown ^ 2) 3 3 = q11EdgeS001G001082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G001082P08AtanDown = N3.frac (34706867035) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34706867035 : Int) * (34706867035 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1204566619385169691225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanDown) = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P08AtanDown ^ 2) = (q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanDown) := pow_two q11EdgeS001G001082P08AtanDown
  have hBridge8 : (q11EdgeS001G001082P08AtanDown ^ 2) = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P08AtanDown ^ 2)) = N3.frac (-1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P08AtanH3 = N3.frac (9015100332784918331258130066963811331909233916239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9d431e673c1f1b7b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P08AtanH4 = N3.frac (3313704904365763703220959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_65747fae0167a21b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1204566619385169691225 : Int) * (3313704904365763703220959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3991578314291925018167119352598550315978384775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P08AtanDown ^ 2)) * q11EdgeS001G001082P08AtanH4) = N3.frac (-3991578314291925018167119352598550315978384775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3991578314291925018167119352598550315978384775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9015100332784918331258130066963811331909233916239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082P08AtanDown ^ 2)) * q11EdgeS001G001082P08AtanH4)) = N3.frac (9015100332784918331258130066963811331909233916239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9015100332784918331258130066963811331909233916239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9015100332784918331258130066963811331909233916239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082P08AtanDown ^ 2)) * q11EdgeS001G001082P08AtanH4)) = q11EdgeS001G001082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P08AtanDown ^ 2) 3 2 q11EdgeS001G001082P08AtanH4 q11EdgeS001G001082P08AtanH3 q11EdgeS001G001082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_55a899fb242dbcd5 : q11EdgeS001G001082P08AtanH2 = N3.frac (19077344428647038582069063802786852664018998408369687645694591782655134637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G001082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P08AtanH2_exact : hsum (-q11EdgeS001G001082P08AtanDown ^ 2) 2 4 = q11EdgeS001G001082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G001082P08AtanDown = N3.frac (34706867035) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34706867035 : Int) * (34706867035 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1204566619385169691225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanDown) = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P08AtanDown ^ 2) = (q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanDown) := pow_two q11EdgeS001G001082P08AtanDown
  have hBridge8 : (q11EdgeS001G001082P08AtanDown ^ 2) = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P08AtanDown ^ 2)) = N3.frac (-1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P08AtanH2 = N3.frac (19077344428647038582069063802786852664018998408369687645694591782655134637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_55a899fb242dbcd5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P08AtanH3 = N3.frac (9015100332784918331258130066963811331909233916239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9d431e673c1f1b7b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1204566619385169691225 : Int) * (9015100332784918331258130066963811331909233916239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-10859288931280847340015889489012378035095132497324777043185073143302775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P08AtanDown ^ 2)) * q11EdgeS001G001082P08AtanH3) = N3.frac (-10859288931280847340015889489012378035095132497324777043185073143302775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-10859288931280847340015889489012378035095132497324777043185073143302775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19077344428647038582069063802786852664018998408369687645694591782655134637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082P08AtanDown ^ 2)) * q11EdgeS001G001082P08AtanH3)) = N3.frac (19077344428647038582069063802786852664018998408369687645694591782655134637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19077344428647038582069063802786852664018998408369687645694591782655134637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19077344428647038582069063802786852664018998408369687645694591782655134637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082P08AtanDown ^ 2)) * q11EdgeS001G001082P08AtanH3)) = q11EdgeS001G001082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P08AtanDown ^ 2) 2 3 q11EdgeS001G001082P08AtanH3 q11EdgeS001G001082P08AtanH2 q11EdgeS001G001082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_758821cb95a76732 : q11EdgeS001G001082P08AtanH1 = N3.frac (1922798565487206334186704779655514901907495610005335693435111641133059088386823154745423377142111) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G001082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P08AtanH1_exact : hsum (-q11EdgeS001G001082P08AtanDown ^ 2) 1 5 = q11EdgeS001G001082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G001082P08AtanDown = N3.frac (34706867035) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34706867035 : Int) * (34706867035 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1204566619385169691225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanDown) = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P08AtanDown ^ 2) = (q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanDown) := pow_two q11EdgeS001G001082P08AtanDown
  have hBridge8 : (q11EdgeS001G001082P08AtanDown ^ 2) = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P08AtanDown ^ 2)) = N3.frac (-1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P08AtanH1 = N3.frac (1922798565487206334186704779655514901907495610005335693435111641133059088386823154745423377142111) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_758821cb95a76732
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P08AtanH2 = N3.frac (19077344428647038582069063802786852664018998408369687645694591782655134637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_55a899fb242dbcd5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1204566619385169691225 : Int) * (19077344428647038582069063802786852664018998408369687645694591782655134637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-4595986457052372974428088020916889003538548839925204446789184675271992298051716564358818492065 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P08AtanDown ^ 2)) * q11EdgeS001G001082P08AtanH2) = N3.frac (-4595986457052372974428088020916889003538548839925204446789184675271992298051716564358818492065) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-4595986457052372974428088020916889003538548839925204446789184675271992298051716564358818492065 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1922798565487206334186704779655514901907495610005335693435111641133059088386823154745423377142111 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082P08AtanDown ^ 2)) * q11EdgeS001G001082P08AtanH2)) = N3.frac (1922798565487206334186704779655514901907495610005335693435111641133059088386823154745423377142111) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1922798565487206334186704779655514901907495610005335693435111641133059088386823154745423377142111 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1922798565487206334186704779655514901907495610005335693435111641133059088386823154745423377142111 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082P08AtanDown ^ 2)) * q11EdgeS001G001082P08AtanH2)) = q11EdgeS001G001082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P08AtanDown ^ 2) 1 4 q11EdgeS001G001082P08AtanH2 q11EdgeS001G001082P08AtanH1 q11EdgeS001G001082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3ef18360b3e42a78 : q11EdgeS001G001082P08AtanH0 = N3.frac (1745241639854700364071516743224962218671321621149345924581022757970016188483830323927569295835656168855607132009273227257) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G001082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P08AtanH0_exact : hsum (-q11EdgeS001G001082P08AtanDown ^ 2) 0 6 = q11EdgeS001G001082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G001082P08AtanDown = N3.frac (34706867035) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34706867035 : Int) * (34706867035 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1204566619385169691225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanDown) = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P08AtanDown ^ 2) = (q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanDown) := pow_two q11EdgeS001G001082P08AtanDown
  have hBridge8 : (q11EdgeS001G001082P08AtanDown ^ 2) = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P08AtanDown ^ 2)) = N3.frac (-1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P08AtanH0 = N3.frac (1745241639854700364071516743224962218671321621149345924581022757970016188483830323927569295835656168855607132009273227257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3ef18360b3e42a78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P08AtanH1 = N3.frac (1922798565487206334186704779655514901907495610005335693435111641133059088386823154745423377142111) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_758821cb95a76732
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1204566619385169691225 : Int) * (1922798565487206334186704779655514901907495610005335693435111641133059088386823154745423377142111 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-2316138967787577951483243296607340811574974974337566035819951095090063525613961109876241100999609645448432616814675975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P08AtanDown ^ 2)) * q11EdgeS001G001082P08AtanH1) = N3.frac (-2316138967787577951483243296607340811574974974337566035819951095090063525613961109876241100999609645448432616814675975) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-2316138967787577951483243296607340811574974974337566035819951095090063525613961109876241100999609645448432616814675975 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1745241639854700364071516743224962218671321621149345924581022757970016188483830323927569295835656168855607132009273227257 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082P08AtanDown ^ 2)) * q11EdgeS001G001082P08AtanH1)) = N3.frac (1745241639854700364071516743224962218671321621149345924581022757970016188483830323927569295835656168855607132009273227257) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1745241639854700364071516743224962218671321621149345924581022757970016188483830323927569295835656168855607132009273227257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1745241639854700364071516743224962218671321621149345924581022757970016188483830323927569295835656168855607132009273227257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082P08AtanDown ^ 2)) * q11EdgeS001G001082P08AtanH1)) = q11EdgeS001G001082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P08AtanDown ^ 2) 0 5 q11EdgeS001G001082P08AtanH1 q11EdgeS001G001082P08AtanH0 q11EdgeS001G001082P08AtanH1_exact hBridge33
theorem q11EdgeS001G001082P08AtanP0_exact : (q11EdgeS001G001082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G001082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G001082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b0b72ee749cfc04b : q11EdgeS001G001082P08AtanP1 = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G001082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P08AtanP1_exact : (q11EdgeS001G001082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G001082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G001082P08AtanP1 = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b0b72ee749cfc04b
  have hBridge2 : q11EdgeS001G001082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082P08AtanDown = N3.frac (34706867035) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34706867035 : Int) * (34706867035 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1204566619385169691225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanDown) = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P08AtanDown ^ 2) = (q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanDown) := pow_two q11EdgeS001G001082P08AtanDown
  have hBridge10 : (q11EdgeS001G001082P08AtanDown ^ 2) = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1204566619385169691225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1204566619385169691225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P08AtanP0 * (q11EdgeS001G001082P08AtanDown ^ 2)) = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1204566619385169691225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1204566619385169691225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P08AtanP0 * (q11EdgeS001G001082P08AtanDown ^ 2)) = q11EdgeS001G001082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P08AtanDown ^ 2) 0 q11EdgeS001G001082P08AtanP0 q11EdgeS001G001082P08AtanP1 q11EdgeS001G001082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3ae3e29c34bcd1aa : q11EdgeS001G001082P08AtanP2 = N3.frac (1450980740537016266548700127588361842000625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G001082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P08AtanP2_exact : (q11EdgeS001G001082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G001082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G001082P08AtanP2 = N3.frac (1450980740537016266548700127588361842000625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3ae3e29c34bcd1aa
  have hBridge2 : q11EdgeS001G001082P08AtanP1 = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b0b72ee749cfc04b
  have hBridge3 : q11EdgeS001G001082P08AtanDown = N3.frac (34706867035) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34706867035 : Int) * (34706867035 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1204566619385169691225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanDown) = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P08AtanDown ^ 2) = (q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanDown) := pow_two q11EdgeS001G001082P08AtanDown
  have hBridge10 : (q11EdgeS001G001082P08AtanDown ^ 2) = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1204566619385169691225 : Int) * (1204566619385169691225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1450980740537016266548700127588361842000625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P08AtanP1 * (q11EdgeS001G001082P08AtanDown ^ 2)) = N3.frac (1450980740537016266548700127588361842000625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1450980740537016266548700127588361842000625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1450980740537016266548700127588361842000625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P08AtanP1 * (q11EdgeS001G001082P08AtanDown ^ 2)) = q11EdgeS001G001082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P08AtanDown ^ 2) 1 q11EdgeS001G001082P08AtanP1 q11EdgeS001G001082P08AtanP2 q11EdgeS001G001082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dd19c6c15ce04de2 : q11EdgeS001G001082P08AtanP3 = N3.frac (1747802965421663732350634907603346772335632486723827967507015625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G001082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P08AtanP3_exact : (q11EdgeS001G001082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G001082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G001082P08AtanP3 = N3.frac (1747802965421663732350634907603346772335632486723827967507015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dd19c6c15ce04de2
  have hBridge2 : q11EdgeS001G001082P08AtanP2 = N3.frac (1450980740537016266548700127588361842000625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3ae3e29c34bcd1aa
  have hBridge3 : q11EdgeS001G001082P08AtanDown = N3.frac (34706867035) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34706867035 : Int) * (34706867035 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1204566619385169691225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanDown) = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P08AtanDown ^ 2) = (q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanDown) := pow_two q11EdgeS001G001082P08AtanDown
  have hBridge10 : (q11EdgeS001G001082P08AtanDown ^ 2) = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1450980740537016266548700127588361842000625 : Int) * (1204566619385169691225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1747802965421663732350634907603346772335632486723827967507015625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P08AtanP2 * (q11EdgeS001G001082P08AtanDown ^ 2)) = N3.frac (1747802965421663732350634907603346772335632486723827967507015625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1747802965421663732350634907603346772335632486723827967507015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1747802965421663732350634907603346772335632486723827967507015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P08AtanP2 * (q11EdgeS001G001082P08AtanDown ^ 2)) = q11EdgeS001G001082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P08AtanDown ^ 2) 2 q11EdgeS001G001082P08AtanP2 q11EdgeS001G001082P08AtanP3 q11EdgeS001G001082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8668669b6f37b46d : q11EdgeS001G001082P08AtanP4 = N3.frac (2105345109409348119946126784870415905431183038836599778534063400281118416302500390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G001082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P08AtanP4_exact : (q11EdgeS001G001082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G001082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G001082P08AtanP4 = N3.frac (2105345109409348119946126784870415905431183038836599778534063400281118416302500390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8668669b6f37b46d
  have hBridge2 : q11EdgeS001G001082P08AtanP3 = N3.frac (1747802965421663732350634907603346772335632486723827967507015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dd19c6c15ce04de2
  have hBridge3 : q11EdgeS001G001082P08AtanDown = N3.frac (34706867035) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34706867035 : Int) * (34706867035 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1204566619385169691225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanDown) = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P08AtanDown ^ 2) = (q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanDown) := pow_two q11EdgeS001G001082P08AtanDown
  have hBridge10 : (q11EdgeS001G001082P08AtanDown ^ 2) = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1747802965421663732350634907603346772335632486723827967507015625 : Int) * (1204566619385169691225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2105345109409348119946126784870415905431183038836599778534063400281118416302500390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P08AtanP3 * (q11EdgeS001G001082P08AtanDown ^ 2)) = N3.frac (2105345109409348119946126784870415905431183038836599778534063400281118416302500390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2105345109409348119946126784870415905431183038836599778534063400281118416302500390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2105345109409348119946126784870415905431183038836599778534063400281118416302500390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P08AtanP3 * (q11EdgeS001G001082P08AtanDown ^ 2)) = q11EdgeS001G001082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P08AtanDown ^ 2) 3 q11EdgeS001G001082P08AtanP3 q11EdgeS001G001082P08AtanP4 q11EdgeS001G001082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b58e3b3ee4f97848 : q11EdgeS001G001082P08AtanP5 = N3.frac (2536028441080318677550774860884881157692303986193806260240075846335139043294989335386230628527473134765625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G001082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P08AtanP5_exact : (q11EdgeS001G001082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G001082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G001082P08AtanP5 = N3.frac (2536028441080318677550774860884881157692303986193806260240075846335139043294989335386230628527473134765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b58e3b3ee4f97848
  have hBridge2 : q11EdgeS001G001082P08AtanP4 = N3.frac (2105345109409348119946126784870415905431183038836599778534063400281118416302500390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8668669b6f37b46d
  have hBridge3 : q11EdgeS001G001082P08AtanDown = N3.frac (34706867035) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34706867035 : Int) * (34706867035 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1204566619385169691225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanDown) = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P08AtanDown ^ 2) = (q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanDown) := pow_two q11EdgeS001G001082P08AtanDown
  have hBridge10 : (q11EdgeS001G001082P08AtanDown ^ 2) = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2105345109409348119946126784870415905431183038836599778534063400281118416302500390625 : Int) * (1204566619385169691225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2536028441080318677550774860884881157692303986193806260240075846335139043294989335386230628527473134765625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P08AtanP4 * (q11EdgeS001G001082P08AtanDown ^ 2)) = N3.frac (2536028441080318677550774860884881157692303986193806260240075846335139043294989335386230628527473134765625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2536028441080318677550774860884881157692303986193806260240075846335139043294989335386230628527473134765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2536028441080318677550774860884881157692303986193806260240075846335139043294989335386230628527473134765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P08AtanP4 * (q11EdgeS001G001082P08AtanDown ^ 2)) = q11EdgeS001G001082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P08AtanDown ^ 2) 4 q11EdgeS001G001082P08AtanP4 q11EdgeS001G001082P08AtanP5 q11EdgeS001G001082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_720ca307eef794ff : q11EdgeS001G001082P08AtanP6 = N3.frac (3054815205936761468448612525463128936764746460748861145559527310787623986380225976540621836259965679864524767419033593994140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G001082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P08AtanP6_exact : (q11EdgeS001G001082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G001082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G001082P08AtanP6 = N3.frac (3054815205936761468448612525463128936764746460748861145559527310787623986380225976540621836259965679864524767419033593994140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_720ca307eef794ff
  have hBridge2 : q11EdgeS001G001082P08AtanP5 = N3.frac (2536028441080318677550774860884881157692303986193806260240075846335139043294989335386230628527473134765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b58e3b3ee4f97848
  have hBridge3 : q11EdgeS001G001082P08AtanDown = N3.frac (34706867035) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34706867035 : Int) * (34706867035 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1204566619385169691225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanDown) = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P08AtanDown ^ 2) = (q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanDown) := pow_two q11EdgeS001G001082P08AtanDown
  have hBridge10 : (q11EdgeS001G001082P08AtanDown ^ 2) = N3.frac (1204566619385169691225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2536028441080318677550774860884881157692303986193806260240075846335139043294989335386230628527473134765625 : Int) * (1204566619385169691225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3054815205936761468448612525463128936764746460748861145559527310787623986380225976540621836259965679864524767419033593994140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P08AtanP5 * (q11EdgeS001G001082P08AtanDown ^ 2)) = N3.frac (3054815205936761468448612525463128936764746460748861145559527310787623986380225976540621836259965679864524767419033593994140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3054815205936761468448612525463128936764746460748861145559527310787623986380225976540621836259965679864524767419033593994140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3054815205936761468448612525463128936764746460748861145559527310787623986380225976540621836259965679864524767419033593994140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P08AtanP5 * (q11EdgeS001G001082P08AtanDown ^ 2)) = q11EdgeS001G001082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P08AtanDown ^ 2) 5 q11EdgeS001G001082P08AtanP5 q11EdgeS001G001082P08AtanP6 q11EdgeS001G001082P08AtanP5_exact hBridge19
def q11EdgeS001G001082P08AtanSeries : QI := ⟨((237987415338657924928538196311055100590190782671787826507884368834402057627023249496482948010137912034852204994111213111556375323901474426140049432103446265 : Rat) / (9009 * 2 ^ 507)), ((237987415342091156921647728231700451315302882595978184070588255963434959750998296166021231079458648668774540950456424133368833175211212966610137467055151367 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS001G001082P08AtanShifted : QI := ⟨((237987415338657924928538196311055100590190782671787826507884368834402057627023249496482948010137912034852204994111213111556375323901474426140049432103446265 : Rat) / (9009 * 2 ^ 507)), ((237987415342091156921647728231700451315302882595978184070588255963434959750998296166021231079458648668774540950456424133368833175211212966610137467055151367 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS001G001082P08AtanPositive : QI := ⟨((542766958917979818072455619859871058812964622284945966219776536909556868717220814409425915864154101687604401255130192569317802999732990594635813537547137673733915276663721 : Rat) / (859165191650390625 * 2 ^ 507)), ((542766958918307236591664825158488289197177054054371459045340779575079078205573230324729360484980723028879244406592195912418041252295042300520002430298231468160943884149847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G001082P08AtanValue : QI := ⟨((1657787090127 : Rat) / 1099511627776), ((1657787090129 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_58d123a7bd841a40 : q11EdgeS001G001082P08AtanSeries.lo = N3.frac (237987415338657924928538196311055100590190782671787826507884368834402057627023249496482948010137912034852204994111213111556375323901474426140049432103446265) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G001082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34615f10661840f4 : q11EdgeS001G001082P08AtanSeries.hi = N3.frac (237987415342091156921647728231700451315302882595978184070588255963434959750998296166021231079458648668774540950456424133368833175211212966610137467055151367) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G001082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P08AtanSeries_exact : atser q11EdgeS001G001082P08AtanRatio = q11EdgeS001G001082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G001082P08AtanRatio q11EdgeS001G001082P08AtanDown q11EdgeS001G001082P08AtanUp q11EdgeS001G001082P08AtanH0 q11EdgeS001G001082P08AtanP6 q11EdgeS001G001082P08AtanSeries
    q11EdgeS001G001082P08AtanDown_exact q11EdgeS001G001082P08AtanUp_exact q11EdgeS001G001082P08AtanH0_exact q11EdgeS001G001082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P08AtanDown = N3.frac (34706867035) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G001082P08AtanUp = N3.frac (69413734071) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G001082P08AtanH0 = N3.frac (1745241639854700364071516743224962218671321621149345924581022757970016188483830323927569295835656168855607132009273227257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3ef18360b3e42a78
  have hBridge7 : q11EdgeS001G001082P08AtanP6 = N3.frac (3054815205936761468448612525463128936764746460748861145559527310787623986380225976540621836259965679864524767419033593994140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_720ca307eef794ff
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (34706867035 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34706867035 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G001082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (34706867035 : Int) * (1745241639854700364071516743224962218671321621149345924581022757970016188483830323927569295835656168855607132009273227257 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (60571869538382442255596222837885000816324153872950992881652694945174338370505797300055126521316697864449064844843538285394036772995 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanH0) = N3.frac (60571869538382442255596222837885000816324153872950992881652694945174338370505797300055126521316697864449064844843538285394036772995) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34706867035 : Int) * (3054815205936761468448612525463128936764746460748861145559527310787623986380225976540621836259965679864524767419033593994140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (106023065168943322903957342651484367803354978488697570306612295052957186818875153921048391347292170544721437916276699074952813240966796875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanP6) = N3.frac (106023065168943322903957342651484367803354978488697570306612295052957186818875153921048391347292170544721437916276699074952813240966796875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (106023065168943322903957342651484367803354978488697570306612295052957186818875153921048391347292170544721437916276699074952813240966796875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (106023065168943322903957342651484367803354978488697570306612295052957186818875153921048391347292170544721437916276699074952813240966796875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanP6) / (13 : Rat)) = N3.frac (106023065168943322903957342651484367803354978488697570306612295052957186818875153921048391347292170544721437916276699074952813240966796875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((60571869538382442255596222837885000816324153872950992881652694945174338370505797300055126521316697864449064844843538285394036772995 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (106023065168943322903957342651484367803354978488697570306612295052957186818875153921048391347292170544721437916276699074952813240966796875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (237987415338657924928538196311055100590190782671787826507884368834402057627023249496482948010137912034852204994111213111556375323901474426140049432103446265 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanH0) - ((q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanP6) / (13 : Rat))) = N3.frac (237987415338657924928538196311055100590190782671787826507884368834402057627023249496482948010137912034852204994111213111556375323901474426140049432103446265) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((60571869538382442255596222837885000816324153872950992881652694945174338370505797300055126521316697864449064844843538285394036772995 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (106023065168943322903957342651484367803354978488697570306612295052957186818875153921048391347292170544721437916276699074952813240966796875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (237987415338658071876506520466500645475067697629121601957884554169234502591664192895143878971101246607922612341059588095469327283406392310739201412083915015 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanH0) + ((q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanP6) / (13 : Rat))) = N3.frac (237987415338658071876506520466500645475067697629121601957884554169234502591664192895143878971101246607922612341059588095469327283406392310739201412083915015) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((69413734071 : Int) * 549755813888 - (34706867035 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G001082P08AtanUp - q11EdgeS001G001082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((237987415338658071876506520466500645475067697629121601957884554169234502591664192895143878971101246607922612341059588095469327283406392310739201412083915015 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (237987415342091156921647728231700451315302882595978184070588255963434959750998296166021231079458648668774540950456424133368833175211212966610137467055151367 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanH0) + ((q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G001082P08AtanUp - q11EdgeS001G001082P08AtanDown)) = N3.frac (237987415342091156921647728231700451315302882595978184070588255963434959750998296166021231079458648668774540950456424133368833175211212966610137467055151367) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G001082P08AtanSeries.lo = N3.frac (237987415338657924928538196311055100590190782671787826507884368834402057627023249496482948010137912034852204994111213111556375323901474426140049432103446265) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_58d123a7bd841a40
  have hBridge52 : q11EdgeS001G001082P08AtanSeries.hi = N3.frac (237987415342091156921647728231700451315302882595978184070588255963434959750998296166021231079458648668774540950456424133368833175211212966610137467055151367) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_34615f10661840f4
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (237987415338657924928538196311055100590190782671787826507884368834402057627023249496482948010137912034852204994111213111556375323901474426140049432103446265 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (237987415338657924928538196311055100590190782671787826507884368834402057627023249496482948010137912034852204994111213111556375323901474426140049432103446265 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanH0) - ((q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanP6) / (13 : Rat))) = q11EdgeS001G001082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (237987415342091156921647728231700451315302882595978184070588255963434959750998296166021231079458648668774540950456424133368833175211212966610137467055151367 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (237987415342091156921647728231700451315302882595978184070588255963434959750998296166021231079458648668774540950456424133368833175211212966610137467055151367 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanH0) + ((q11EdgeS001G001082P08AtanDown * q11EdgeS001G001082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G001082P08AtanUp - q11EdgeS001G001082P08AtanDown)) = q11EdgeS001G001082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_488b94f9f682837d : q11EdgeS001G001082P08AtanShifted.lo = N3.frac (237987415338657924928538196311055100590190782671787826507884368834402057627023249496482948010137912034852204994111213111556375323901474426140049432103446265) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G001082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4b71263dea60d29d : q11EdgeS001G001082P08AtanShifted.hi = N3.frac (237987415342091156921647728231700451315302882595978184070588255963434959750998296166021231079458648668774540950456424133368833175211212966610137467055151367) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G001082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P08AtanShifted_exact : atanS q11EdgeS001G001082P08AtanReduced = q11EdgeS001G001082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G001082P08AtanReduced q11EdgeS001G001082P08AtanRatio q11EdgeS001G001082P08AtanIndex q11EdgeS001G001082P08AtanSeries q11EdgeS001G001082P08AtanShifted
    q11EdgeS001G001082P08AtanIndex_exact q11EdgeS001G001082P08AtanRatio_exact q11EdgeS001G001082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P08AtanSeries.lo = N3.frac (237987415338657924928538196311055100590190782671787826507884368834402057627023249496482948010137912034852204994111213111556375323901474426140049432103446265) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_58d123a7bd841a40
  have hBridge5 : q11EdgeS001G001082P08AtanSeries.hi = N3.frac (237987415342091156921647728231700451315302882595978184070588255963434959750998296166021231079458648668774540950456424133368833175211212966610137467055151367) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_34615f10661840f4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (237987415338657924928538196311055100590190782671787826507884368834402057627023249496482948010137912034852204994111213111556375323901474426140049432103446265 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (237987415338657924928538196311055100590190782671787826507884368834402057627023249496482948010137912034852204994111213111556375323901474426140049432103446265 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G001082P08AtanSeries.lo) = N3.frac (237987415338657924928538196311055100590190782671787826507884368834402057627023249496482948010137912034852204994111213111556375323901474426140049432103446265) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (237987415342091156921647728231700451315302882595978184070588255963434959750998296166021231079458648668774540950456424133368833175211212966610137467055151367 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (237987415342091156921647728231700451315302882595978184070588255963434959750998296166021231079458648668774540950456424133368833175211212966610137467055151367 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G001082P08AtanSeries.hi) = N3.frac (237987415342091156921647728231700451315302882595978184070588255963434959750998296166021231079458648668774540950456424133368833175211212966610137467055151367) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G001082P08AtanShifted.lo = N3.frac (237987415338657924928538196311055100590190782671787826507884368834402057627023249496482948010137912034852204994111213111556375323901474426140049432103446265) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_488b94f9f682837d
  have hBridge17 : q11EdgeS001G001082P08AtanShifted.hi = N3.frac (237987415342091156921647728231700451315302882595978184070588255963434959750998296166021231079458648668774540950456424133368833175211212966610137467055151367) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4b71263dea60d29d
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (237987415338657924928538196311055100590190782671787826507884368834402057627023249496482948010137912034852204994111213111556375323901474426140049432103446265 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (237987415338657924928538196311055100590190782671787826507884368834402057627023249496482948010137912034852204994111213111556375323901474426140049432103446265 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G001082P08AtanSeries.lo) = q11EdgeS001G001082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (237987415342091156921647728231700451315302882595978184070588255963434959750998296166021231079458648668774540950456424133368833175211212966610137467055151367 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (237987415342091156921647728231700451315302882595978184070588255963434959750998296166021231079458648668774540950456424133368833175211212966610137467055151367 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G001082P08AtanSeries.hi) = q11EdgeS001G001082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G001082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_40825e67ac74999c : q11EdgeS001G001082P08AtanPositive.lo = N3.frac (542766958917979818072455619859871058812964622284945966219776536909556868717220814409425915864154101687604401255130192569317802999732990594635813537547137673733915276663721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G001082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e2851792d31cd32 : q11EdgeS001G001082P08AtanPositive.hi = N3.frac (542766958918307236591664825158488289197177054054371459045340779575079078205573230324729360484980723028879244406592195912418041252295042300520002430298231468160943884149847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G001082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P08AtanPositive_exact : atanP q11EdgeS001G001082P08AtanMagnitude = q11EdgeS001G001082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G001082P08AtanMagnitude q11EdgeS001G001082P08AtanReduced q11EdgeS001G001082P08AtanShifted q11EdgeS001G001082P08AtanPositive
    q11EdgeS001G001082P08AtanReduced_exact q11EdgeS001G001082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P08AtanMagnitude = N3.frac (230996084233201427759) (14583111590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt7 : (1 : Int) * 14583111590000000000 < (230996084233201427759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216412972643201427758 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G001082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G001082P08AtanShifted.lo = N3.frac (237987415338657924928538196311055100590190782671787826507884368834402057627023249496482948010137912034852204994111213111556375323901474426140049432103446265) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_488b94f9f682837d
  have hBridge24 : q11EdgeS001G001082P08AtanShifted.hi = N3.frac (237987415342091156921647728231700451315302882595978184070588255963434959750998296166021231079458648668774540950456424133368833175211212966610137467055151367) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4b71263dea60d29d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (237987415342091156921647728231700451315302882595978184070588255963434959750998296166021231079458648668774540950456424133368833175211212966610137467055151367 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (542766958917979818072455619859871058812964622284945966219776536909556868717220814409425915864154101687604401255130192569317802999732990594635813537547137673733915276663721 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082P08AtanShifted.hi) = N3.frac (542766958917979818072455619859871058812964622284945966219776536909556868717220814409425915864154101687604401255130192569317802999732990594635813537547137673733915276663721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (237987415338657924928538196311055100590190782671787826507884368834402057627023249496482948010137912034852204994111213111556375323901474426140049432103446265 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (542766958918307236591664825158488289197177054054371459045340779575079078205573230324729360484980723028879244406592195912418041252295042300520002430298231468160943884149847 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082P08AtanShifted.lo) = N3.frac (542766958918307236591664825158488289197177054054371459045340779575079078205573230324729360484980723028879244406592195912418041252295042300520002430298231468160943884149847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G001082P08AtanPositive.lo = N3.frac (542766958917979818072455619859871058812964622284945966219776536909556868717220814409425915864154101687604401255130192569317802999732990594635813537547137673733915276663721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_40825e67ac74999c
  have hBridge46 : q11EdgeS001G001082P08AtanPositive.hi = N3.frac (542766958918307236591664825158488289197177054054371459045340779575079078205573230324729360484980723028879244406592195912418041252295042300520002430298231468160943884149847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1e2851792d31cd32
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (542766958917979818072455619859871058812964622284945966219776536909556868717220814409425915864154101687604401255130192569317802999732990594635813537547137673733915276663721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (542766958917979818072455619859871058812964622284945966219776536909556868717220814409425915864154101687604401255130192569317802999732990594635813537547137673733915276663721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082P08AtanShifted.hi) = q11EdgeS001G001082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (542766958918307236591664825158488289197177054054371459045340779575079078205573230324729360484980723028879244406592195912418041252295042300520002430298231468160943884149847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (542766958918307236591664825158488289197177054054371459045340779575079078205573230324729360484980723028879244406592195912418041252295042300520002430298231468160943884149847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082P08AtanShifted.lo) = q11EdgeS001G001082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G001082P08AtanValue_exact : atanI q11EdgeS001G001082P08AtanArgument = q11EdgeS001G001082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G001082P08AtanArgument q11EdgeS001G001082P08AtanMagnitude q11EdgeS001G001082P08AtanPositive q11EdgeS001G001082P08AtanValue
    q11EdgeS001G001082P08AtanMagnitude_exact q11EdgeS001G001082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P08AtanArgument = N3.frac (230996084233201427759) (14583111590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt7 : (0 : Int) * 14583111590000000000 ≤ (230996084233201427759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230996084233201427759 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G001082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082P08AtanPositive.lo = N3.frac (542766958917979818072455619859871058812964622284945966219776536909556868717220814409425915864154101687604401255130192569317802999732990594635813537547137673733915276663721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_40825e67ac74999c
  have hBridge10 : q11EdgeS001G001082P08AtanPositive.hi = N3.frac (542766958918307236591664825158488289197177054054371459045340779575079078205573230324729360484980723028879244406592195912418041252295042300520002430298231468160943884149847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1e2851792d31cd32
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1657787090127 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (542766958917979818072455619859871058812964622284945966219776536909556868717220814409425915864154101687604401255130192569317802999732990594635813537547137673733915276663721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 66353497375712149291559564800815950954470498627395619037912581811146628129193339188758584900171609936411377998927196858349730152170493714374604067400785742201263275114496 rfl
  have hInt13 : (542766958917979818072455619859871058812964622284945966219776536909556868717220814409425915864154101687604401255130192569317802999732990594635813537547137673733915276663721 : Int) * 1099511627776 < ((1657787090127 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 293631561053686558068655596072228980226190245913644062217641274819445039007155697248538537435815579416278296528724032142163432252881770763377308836074414257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G001082P08AtanPositive.lo) = N3.frac (1657787090127) 1099511627776 := root129_rdn_cert (1657787090127 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1657787090129 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (542766958918307236591664825158488289197177054054371459045340779575079078205573230324729360484980723028879244406592195912418041252295042300520002430298231468160943884149847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 66368907966034284097339545633987766350169279073506016611352392798991896370303646776411004183667629046794713457372747265759841330120356046836915878840127210190240871350271 rfl
  have hInt17 : (542766958918307236591664825158488289197177054054371459045340779575079078205573230324729360484980723028879244406592195912418041252295042300520002430298231468160943884149847 : Int) * 1099511627776 ≤ (1657787090129 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 293616150463364423262875615239057164830491465467533664644201463831599770766045389660886118152319560305894961070278481734753321074931908430914997024635072789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G001082P08AtanPositive.hi) = N3.frac (1657787090129) 1099511627776 := root129_rup_cert (1657787090129 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G001082P08AtanValue.lo = N3.frac (1657787090127) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G001082P08AtanValue.hi = N3.frac (1657787090129) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1657787090127 : Int) * 1099511627776 = (1657787090127 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G001082P08AtanPositive.lo) = q11EdgeS001G001082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1657787090129 : Int) * 1099511627776 = (1657787090129 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G001082P08AtanPositive.hi) = q11EdgeS001G001082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G001082P08 : EV := ⟨⟨((-481923184441 : Rat) / 549755813888), ((-481923183437 : Rat) / 549755813888)⟩, ⟨((318987878897 : Rat) / 2199023255552), ((318987882375 : Rat) / 2199023255552)⟩, ⟨((1657787090127 : Rat) / 1099511627776), ((1657787090129 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G001082P08AtU_exact : edge q11EdgeS001G001082P08U q11EdgeS001G001082Y = q11EdgeS001G001082P08 := by
  refine q11Edge082_exact q11EdgeS001G001082P08U q11EdgeS001G001082Y q11EdgeS001G001082P08LogArgument q11EdgeS001G001082P08AtanArgument q11EdgeS001G001082P08LogValue q11EdgeS001G001082P08AtanValue q11EdgeS001G001082P08
    q11EdgeS001G001082P08LogArgument_exact q11EdgeS001G001082P08AtanArgument_exact q11EdgeS001G001082P08LogValue_exact q11EdgeS001G001082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P08U = N3.frac (230996084233201427759) (200202768009426205000) := rfl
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
  have hInt18 : (0 : Int) * 200202768009426205000 ≤ (230996084233201427759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230996084233201427759 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G001082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40040553601885241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40040553601885240 rfl
  have hInt22 : (0 : Int) * 40040553601885241 ≤ (2916622318000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2916622318000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G001082P08LogValue.lo = N3.frac (318987878897) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G001082P08LogValue.hi = N3.frac (318987882375) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (318987878897 : Int) * (2199023255552 : Int) = (318987878897 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P08LogValue.lo) = N3.frac (318987878897) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (318987882375 : Int) * (2199023255552 : Int) = (318987882375 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P08LogValue.hi) = N3.frac (318987882375) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G001082P08AtanValue.lo = N3.frac (1657787090127) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G001082P08AtanValue.hi = N3.frac (1657787090129) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((318987878897 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880035376655 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1880035376655) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (88050108535722042388520108032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (230996084233201427759 : Int) * (-1880035376655 : Int) * (88050108535722042388520108032000 : Int) = (-86856162045439390618675067513229 : Int) * 200202768009426205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P08LogValue.lo) - (1 : Rat))) = N3.frac (-86856162045439390618675067513229) (88050108535722042388520108032000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2916622318000000 : Int) * (1657787090127 : Int) * (343945736467664228080156672 : Int) = (37774522074661606674890625 : Int) * 40040553601885241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G001082Y * q11EdgeS001G001082P08AtanValue.lo) = N3.frac (37774522074661606674890625) (343945736467664228080156672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (88050108535722042388520108032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (88050108535722042388520108032000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-86856162045439390618675067513229 : Int) * 343945736467664228080156672 + (37774522074661606674890625 : Int) * 88050108535722042388520108032000) * (88050108535722042388520108032000 : Int) = (-77185884394326019309903067513229 : Int) * 88050108535722042388520108032000 * 343945736467664228080156672 := rfl
  have hBridge57 : ((q11EdgeS001G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P08AtanValue.lo)) = N3.frac (-77185884394326019309903067513229) (88050108535722042388520108032000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((318987882375 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880035373177 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1880035373177) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (230996084233201427759 : Int) * (-1880035373177 : Int) * (440250542678610211942600540160000 : Int) = (-434280809423792572130300771820343 : Int) * 200202768009426205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P08LogValue.hi) - (1 : Rat))) = N3.frac (-434280809423792572130300771820343) (440250542678610211942600540160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2916622318000000 : Int) * (1657787090129 : Int) * (343945736467664228080156672 : Int) = (37774522074707178898609375 : Int) * 40040553601885241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G001082Y * q11EdgeS001G001082P08AtanValue.hi) = N3.frac (37774522074707178898609375) (343945736467664228080156672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-434280809423792572130300771820343 : Int) * 343945736467664228080156672 + (37774522074707178898609375 : Int) * 440250542678610211942600540160000) * (440250542678610211942600540160000 : Int) = (-385929421168167383140080771820343 : Int) * 440250542678610211942600540160000 * 343945736467664228080156672 := rfl
  have hBridge77 : ((q11EdgeS001G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P08AtanValue.hi)) = N3.frac (-385929421168167383140080771820343) (440250542678610211942600540160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (88050108535722042388520108032000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-963846368882 : Int) * 88050108535722042388520108032000 ≤ (-77185884394326019309903067513229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86127192362062450039520856375296 rfl
  have hInt80 : (-77185884394326019309903067513229 : Int) * 1099511627776 < ((-963846368882 : Int)+1) * 88050108535722042388520108032000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1922916173659592348999251656703 rfl
  have hBridge81 : (rdn ((q11EdgeS001G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P08AtanValue.lo))) = N3.frac (-963846368882) 1099511627776 := root129_rdn_cert (-963846368882 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (440250542678610211942600540160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-963846366874 : Int)-1) * 440250542678610211942600540160000 < (-385929421168167383140080771820343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264392683968799020324768639352831 rfl
  have hInt84 : (-385929421168167383140080771820343 : Int) * 1099511627776 ≤ (-963846366874 : Int) * 440250542678610211942600540160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175857858709811191617831900807168 rfl
  have hBridge85 : (rup ((q11EdgeS001G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P08AtanValue.hi))) = N3.frac (-963846366874) 1099511627776 := root129_rup_cert (-963846366874 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G001082P08.g.lo = N3.frac (-481923184441) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-963846368882 : Int) * 549755813888 = (-481923184441 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P08AtanValue.lo))) = q11EdgeS001G001082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G001082P08.g.hi = N3.frac (-481923183437) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-963846366874 : Int) * 549755813888 = (-481923183437 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P08AtanValue.hi))) = q11EdgeS001G001082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G001082P08.l.lo = N3.frac (318987878897) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (318987878897 : Int) * 2199023255552 = (318987878897 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P08LogValue.lo) = q11EdgeS001G001082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G001082P08.l.hi = N3.frac (318987882375) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (318987882375 : Int) * 2199023255552 = (318987882375 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P08LogValue.hi) = q11EdgeS001G001082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G001082P08.a.lo = N3.frac (1657787090127) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1657787090127 : Int) * 1099511627776 = (1657787090127 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G001082P08AtanValue.lo = q11EdgeS001G001082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G001082P08.a.hi = N3.frac (1657787090129) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1657787090129 : Int) * 1099511627776 = (1657787090129 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G001082P08AtanValue.hi = q11EdgeS001G001082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G001082P08_exact : edge (q11EdgeS001G001082X - pinnedEdge 8) q11EdgeS001G001082Y = q11EdgeS001G001082P08 := by
  rw [q11EdgeS001G001082P08U_exact]
  exact q11EdgeS001G001082P08AtU_exact

end Li2Lean.P0.Q11Data
end
