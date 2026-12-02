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
def q11EdgeS001G001082P06U : Rat := ((281046776235557979009 : Rat) / 200202768009426205000)
def q11EdgeS001G001082P06LogArgument : Rat := ((79199957576046189506697811442804484622081 : Rat) / 40081148318636128665559733340702025000000)
def q11EdgeS001G001082P06AtanArgument : Rat := ((281046776235557979009 : Rat) / 14583111590000000000)
theorem q11EdgeS001G001082P06U_exact : q11EdgeS001G001082X - pinnedEdge 6 = q11EdgeS001G001082P06U := by
  have hBridge1 : q11EdgeS001G001082X = N3.frac (481249544244984184009) (200202768009426205000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481249544244984184009 : Int) * 32 - (32 : Int) * 200202768009426205000) * (200202768009426205000 : Int) = (281046776235557979009 : Int) * 200202768009426205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G001082X - pinnedEdge 6) = N3.frac (281046776235557979009) (200202768009426205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G001082P06U = N3.frac (281046776235557979009) (200202768009426205000) := rfl
  have hInt9 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (281046776235557979009 : Int) * 200202768009426205000 = (281046776235557979009 : Int) * 200202768009426205000 := rfl
  have hBridge12 : (q11EdgeS001G001082X - pinnedEdge 6) = q11EdgeS001G001082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G001082P06LogArgument_exact : q11EdgeS001G001082P06U ^ 2 + q11EdgeS001G001082Y ^ 2 = q11EdgeS001G001082P06LogArgument := by
  have hBridge1 : q11EdgeS001G001082P06U = N3.frac (281046776235557979009) (200202768009426205000) := rfl
  have hInt2 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (281046776235557979009 : Int) * (281046776235557979009 : Int) * (40081148318636128665559733340702025000000 : Int) = (78987290432399797178597811442804484622081 : Int) * 200202768009426205000 * 200202768009426205000 := rfl
  have hBridge6 : (q11EdgeS001G001082P06U * q11EdgeS001G001082P06U) = N3.frac (78987290432399797178597811442804484622081) (40081148318636128665559733340702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P06U ^ 2) = (q11EdgeS001G001082P06U * q11EdgeS001G001082P06U) := pow_two q11EdgeS001G001082P06U
  have hBridge8 : (q11EdgeS001G001082P06U ^ 2) = N3.frac (78987290432399797178597811442804484622081) (40081148318636128665559733340702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((78987290432399797178597811442804484622081 : Int) * 1603245932745445146622389333628081 + (8506685745855693124000000000000 : Int) * 40081148318636128665559733340702025000000) * (40081148318636128665559733340702025000000 : Int) = (79199957576046189506697811442804484622081 : Int) * 40081148318636128665559733340702025000000 * 1603245932745445146622389333628081 := rfl
  have hBridge21 : ((q11EdgeS001G001082P06U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = N3.frac (79199957576046189506697811442804484622081) (40081148318636128665559733340702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G001082P06LogArgument = N3.frac (79199957576046189506697811442804484622081) (40081148318636128665559733340702025000000) := rfl
  have hInt23 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79199957576046189506697811442804484622081 : Int) * 40081148318636128665559733340702025000000 = (79199957576046189506697811442804484622081 : Int) * 40081148318636128665559733340702025000000 := rfl
  have hBridge26 : ((q11EdgeS001G001082P06U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = q11EdgeS001G001082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G001082P06AtanArgument_exact : q11EdgeS001G001082P06U / q11EdgeS001G001082Y = q11EdgeS001G001082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G001082P06U = N3.frac (281046776235557979009) (200202768009426205000) := rfl
  have hBridge2 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2916622318000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (281046776235557979009 : Int) * 40040553601885241 * (14583111590000000000 : Int) = (281046776235557979009 : Int) * 200202768009426205000 * (2916622318000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G001082P06U / q11EdgeS001G001082Y) = N3.frac (281046776235557979009) (14583111590000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G001082P06AtanArgument = N3.frac (281046776235557979009) (14583111590000000000) := rfl
  have hInt10 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (281046776235557979009 : Int) * 14583111590000000000 = (281046776235557979009 : Int) * 14583111590000000000 := rfl
  have hBridge13 : (q11EdgeS001G001082P06U / q11EdgeS001G001082Y) = q11EdgeS001G001082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G001082P06LogK : Int := 1
def q11EdgeS001G001082P06LogDown : Rat := ((1086312118379 : Rat) / 1099511627776)
def q11EdgeS001G001082P06LogUp : Rat := ((271578029595 : Rat) / 274877906944)
def q11EdgeS001G001082P06LogY : Rat := ((-13199509397 : Rat) / 2185823746155)
theorem q11EdgeS001G001082P06LogK_exact : logRed q11EdgeS001G001082P06LogArgument = q11EdgeS001G001082P06LogK := by
  have hBridge1 : q11EdgeS001G001082P06LogArgument = N3.frac (79199957576046189506697811442804484622081) (40081148318636128665559733340702025000000) := rfl
  have hInt2 : (40081148318636128665559733340702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7512148400866102619042979429641619847679 : Int) * 79199957576046189506697811442804484622081 + (14843931863522111900225754707189573528844 : Int) * 40081148318636128665559733340702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G001082P06LogArgument.num = (79199957576046189506697811442804484622081 : Int) ∧ q11EdgeS001G001082P06LogArgument.den = (40081148318636128665559733340702025000000 : Nat) := N3.canonical hInt2 (-7512148400866102619042979429641619847679) (14843931863522111900225754707189573528844) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 79199957576046189506697811442804484622081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (79199957576046189506697811442804484622081 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 79199957576046189506697811442804484622081 = 135 := N3.log2 hInt5 hInt6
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
  have hInt21 : (79199957576046189506697811442804484622081 : Int) * 1 * (80162296637272257331119466681404050000000 : Int) = (79199957576046189506697811442804484622081 : Int) * 40081148318636128665559733340702025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G001082P06LogArgument / pow2z (1 : Int)) = N3.frac (79199957576046189506697811442804484622081) (80162296637272257331119466681404050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (79199957576046189506697811442804484622081 : Int) * 3 ≤ (4 : Int) * 80162296637272257331119466681404050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83049313820950460804384432397202746133757 rfl
  have hBridge42 : (q11EdgeS001G001082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (80162296637272257331119466681404050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80162296637272257331119466681404049999999 rfl
  have hInt45 : (2 : Int) * 80162296637272257331119466681404050000000 ≤ (79199957576046189506697811442804484622081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77275279453594053857854500965605353866243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G001082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G001082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G001082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 79199957576046189506697811442804484622081 : Int) - (Nat.log2 40081148318636128665559733340702025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G001082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G001082P06LogDown_exact : rdn (q11EdgeS001G001082P06LogArgument / pow2z q11EdgeS001G001082P06LogK) = q11EdgeS001G001082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G001082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G001082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P06LogArgument = N3.frac (79199957576046189506697811442804484622081) (40081148318636128665559733340702025000000) := rfl
  have hInt10 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80162296637272257331119466681404050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79199957576046189506697811442804484622081 : Int) * 1 * (80162296637272257331119466681404050000000 : Int) = (79199957576046189506697811442804484622081 : Int) * 40081148318636128665559733340702025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P06LogArgument / pow2z q11EdgeS001G001082P06LogK) = N3.frac (79199957576046189506697811442804484622081) (80162296637272257331119466681404050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80162296637272257331119466681404050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1086312118379 : Int) * 80162296637272257331119466681404050000000 ≤ (79199957576046189506697811442804484622081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67675101135880423813935367807005552521856 rfl
  have hInt18 : (79199957576046189506697811442804484622081 : Int) * 1099511627776 < ((1086312118379 : Int)+1) * 80162296637272257331119466681404050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12487195501391833517184098874398497478143 rfl
  have hBridge19 : (rdn (q11EdgeS001G001082P06LogArgument / pow2z q11EdgeS001G001082P06LogK)) = N3.frac (1086312118379) 1099511627776 := root129_rdn_cert (1086312118379 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082P06LogDown = N3.frac (1086312118379) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086312118379 : Int) * 1099511627776 = (1086312118379 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G001082P06LogArgument / pow2z q11EdgeS001G001082P06LogK)) = q11EdgeS001G001082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082P06LogUp_exact : rup (q11EdgeS001G001082P06LogArgument / pow2z q11EdgeS001G001082P06LogK) = q11EdgeS001G001082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G001082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G001082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P06LogArgument = N3.frac (79199957576046189506697811442804484622081) (40081148318636128665559733340702025000000) := rfl
  have hInt10 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80162296637272257331119466681404050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79199957576046189506697811442804484622081 : Int) * 1 * (80162296637272257331119466681404050000000 : Int) = (79199957576046189506697811442804484622081 : Int) * 40081148318636128665559733340702025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P06LogArgument / pow2z q11EdgeS001G001082P06LogK) = N3.frac (79199957576046189506697811442804484622081) (80162296637272257331119466681404050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80162296637272257331119466681404050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1086312118380 : Int)-1) * 80162296637272257331119466681404050000000 < (79199957576046189506697811442804484622081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67675101135880423813935367807005552521855 rfl
  have hInt18 : (79199957576046189506697811442804484622081 : Int) * 1099511627776 ≤ (1086312118380 : Int) * 80162296637272257331119466681404050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12487195501391833517184098874398497478144 rfl
  have hBridge19 : (rup (q11EdgeS001G001082P06LogArgument / pow2z q11EdgeS001G001082P06LogK)) = N3.frac (1086312118380) 1099511627776 := root129_rup_cert (1086312118380 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082P06LogUp = N3.frac (271578029595) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086312118380 : Int) * 274877906944 = (271578029595 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G001082P06LogArgument / pow2z q11EdgeS001G001082P06LogK)) = q11EdgeS001G001082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082P06LogY_exact : logCoordinate q11EdgeS001G001082P06LogDown = q11EdgeS001G001082P06LogY := by
  have hBridge1 : q11EdgeS001G001082P06LogDown = N3.frac (1086312118379) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1086312118379 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-13199509397 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G001082P06LogDown - (1 : Rat)) = N3.frac (-13199509397) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1086312118379 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2185823746155 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G001082P06LogDown + (1 : Rat)) = N3.frac (2185823746155) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-13199509397 : Int) * 1099511627776 * (2185823746155 : Int) = (-13199509397 : Int) * 1099511627776 * (2185823746155 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G001082P06LogDown - (1 : Rat)) / (q11EdgeS001G001082P06LogDown + (1 : Rat))) = N3.frac (-13199509397) (2185823746155) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G001082P06LogDown = ((q11EdgeS001G001082P06LogDown - (1 : Rat)) / (q11EdgeS001G001082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G001082P06LogDown = N3.frac (-13199509397) (2185823746155) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G001082P06LogY = N3.frac (-13199509397) (2185823746155) := rfl
  have hInt23 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-13199509397 : Int) * 2185823746155 = (-13199509397 : Int) * 2185823746155 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G001082P06LogDown = q11EdgeS001G001082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G001082P06LogH0 : Rat := ((9129102987610463173019693908859240471040788785178009896182990747293393326394638326383848376365562908500914000720603038194508 : Rat) / 9128992019964111303467546688741989062988999868804837543769248149827663432186622166261851411514161906644876125599091181640625)
def q11EdgeS001G001082P06LogH1 : Rat := ((636914000558094973984606629663299611891480203469995570885250976234979918360532340175452638690131187 : Rat) / 1910700195501582032255785653082258698673164795532448808797628888015343977853857116923652697584765625)
def q11EdgeS001G001082P06LogH2 : Rat := ((79984084189092414538041819268137855915843095133701686341176317087761667168 : Rat) / 399910004204838383428889883282302861902928999352811942630053966768060890625)
def q11EdgeS001G001082P06LogH3 : Rat := ((11957661825812304271760598799808976523451367072427 : Rat) / 83701258753014784743378337391208638429405240735625)
def q11EdgeS001G001082P06LogH4 : Rat := ((1946579555008916669328028 : Rat) / 17518693313935285550041425)
def q11EdgeS001G001082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082P06LogP1 : Rat := ((174227048321491303609 : Rat) / 4777825449255077877284025)
def q11EdgeS001G001082P06LogP2 : Rat := ((30355064366819265674292290760214216424881 : Rat) / 22827616023549486748194092015784174117110520200625)
def q11EdgeS001G001082P06LogP3 : Rat := ((5288673266239799022383505194834133730340264451817452112695529 : Rat) / 109066364783137740935151786349718962337162454368948711626378354573107515625)
def q11EdgeS001G001082P06LogP4 : Rat := ((921429932713740706508664951292852824900461496476822610232899789475808797115864161 : Rat) / 521100053318613281524305178113343281456317671508849675126626060367821084869233759160996190250390625)
def q11EdgeS001G001082P06LogP5 : Rat := ((160538017411785382584932735647096897426216044970646785968577384418212690552767355694436096534453057049 : Rat) / 2489725096353848537309330915111451562633363600583137511937067677225726390596351499889595839503862338175875306981570322265625)
def q11EdgeS001G001082P06LogP6 : Rat := ((27970064917039544113842662617718893553292185055364589359678461807670347538952866541044087108544836567229541844498256589841 : Rat) / 11895471927008468443246651527550273200206881063485766591482227009883988279042147667242058734932805589014161676384476886225819682885786965859619140625)
theorem q11EdgeS001G001082P06LogH6_exact : hsum (q11EdgeS001G001082P06LogY ^ 2) 6 0 = q11EdgeS001G001082P06LogH6 := by
  have hBridge1 : q11EdgeS001G001082P06LogY = N3.frac (-13199509397) (2185823746155) := rfl
  have hInt2 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13199509397 : Int) * (-13199509397 : Int) * (4777825449255077877284025 : Int) = (174227048321491303609 : Int) * 2185823746155 * 2185823746155 := rfl
  have hBridge6 : (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogY) = N3.frac (174227048321491303609) (4777825449255077877284025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P06LogY ^ 2) = (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogY) := pow_two q11EdgeS001G001082P06LogY
  have hBridge8 : (q11EdgeS001G001082P06LogY ^ 2) = N3.frac (174227048321491303609) (4777825449255077877284025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G001082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G001082P06LogH5_exact : hsum (q11EdgeS001G001082P06LogY ^ 2) 5 1 = q11EdgeS001G001082P06LogH5 := by
  have hBridge1 : q11EdgeS001G001082P06LogY = N3.frac (-13199509397) (2185823746155) := rfl
  have hInt2 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13199509397 : Int) * (-13199509397 : Int) * (4777825449255077877284025 : Int) = (174227048321491303609 : Int) * 2185823746155 * 2185823746155 := rfl
  have hBridge6 : (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogY) = N3.frac (174227048321491303609) (4777825449255077877284025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P06LogY ^ 2) = (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogY) := pow_two q11EdgeS001G001082P06LogY
  have hBridge8 : (q11EdgeS001G001082P06LogY ^ 2) = N3.frac (174227048321491303609) (4777825449255077877284025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (174227048321491303609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4777825449255077877284025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G001082P06LogY ^ 2) * q11EdgeS001G001082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082P06LogY ^ 2) * q11EdgeS001G001082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082P06LogY ^ 2) * q11EdgeS001G001082P06LogH6)) = q11EdgeS001G001082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P06LogY ^ 2) 5 0 q11EdgeS001G001082P06LogH6 q11EdgeS001G001082P06LogH5 q11EdgeS001G001082P06LogH6_exact hBridge32
theorem q11EdgeS001G001082P06LogH4_exact : hsum (q11EdgeS001G001082P06LogY ^ 2) 4 2 = q11EdgeS001G001082P06LogH4 := by
  have hBridge1 : q11EdgeS001G001082P06LogY = N3.frac (-13199509397) (2185823746155) := rfl
  have hInt2 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13199509397 : Int) * (-13199509397 : Int) * (4777825449255077877284025 : Int) = (174227048321491303609 : Int) * 2185823746155 * 2185823746155 := rfl
  have hBridge6 : (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogY) = N3.frac (174227048321491303609) (4777825449255077877284025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P06LogY ^ 2) = (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogY) := pow_two q11EdgeS001G001082P06LogY
  have hBridge8 : (q11EdgeS001G001082P06LogY ^ 2) = N3.frac (174227048321491303609) (4777825449255077877284025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P06LogH4 = N3.frac (1946579555008916669328028) (17518693313935285550041425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52556079941805856650124275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (174227048321491303609 : Int) * (1 : Int) * (52556079941805856650124275 : Int) = (174227048321491303609 : Int) * 4777825449255077877284025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G001082P06LogY ^ 2) * q11EdgeS001G001082P06LogH5) = N3.frac (174227048321491303609) (52556079941805856650124275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52556079941805856650124275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17518693313935285550041425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52556079941805856650124275 + (174227048321491303609 : Int) * 9) * (17518693313935285550041425 : Int) = (1946579555008916669328028 : Int) * 9 * 52556079941805856650124275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082P06LogY ^ 2) * q11EdgeS001G001082P06LogH5)) = N3.frac (1946579555008916669328028) (17518693313935285550041425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17518693313935285550041425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17518693313935285550041425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1946579555008916669328028 : Int) * 17518693313935285550041425 = (1946579555008916669328028 : Int) * 17518693313935285550041425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082P06LogY ^ 2) * q11EdgeS001G001082P06LogH5)) = q11EdgeS001G001082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P06LogY ^ 2) 4 1 q11EdgeS001G001082P06LogH5 q11EdgeS001G001082P06LogH4 q11EdgeS001G001082P06LogH5_exact hBridge32
theorem q11EdgeS001G001082P06LogH3_exact : hsum (q11EdgeS001G001082P06LogY ^ 2) 3 3 = q11EdgeS001G001082P06LogH3 := by
  have hBridge1 : q11EdgeS001G001082P06LogY = N3.frac (-13199509397) (2185823746155) := rfl
  have hInt2 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13199509397 : Int) * (-13199509397 : Int) * (4777825449255077877284025 : Int) = (174227048321491303609 : Int) * 2185823746155 * 2185823746155 := rfl
  have hBridge6 : (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogY) = N3.frac (174227048321491303609) (4777825449255077877284025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P06LogY ^ 2) = (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogY) := pow_two q11EdgeS001G001082P06LogY
  have hBridge8 : (q11EdgeS001G001082P06LogY ^ 2) = N3.frac (174227048321491303609) (4777825449255077877284025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P06LogH3 = N3.frac (11957661825812304271760598799808976523451367072427) (83701258753014784743378337391208638429405240735625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P06LogH4 = N3.frac (1946579555008916669328028) (17518693313935285550041425) := rfl
  have hInt19 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17518693313935285550041425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83701258753014784743378337391208638429405240735625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (174227048321491303609 : Int) * (1946579555008916669328028 : Int) * (83701258753014784743378337391208638429405240735625 : Int) = (339146810192165563693458207742462107761253052 : Int) * 4777825449255077877284025 * 17518693313935285550041425 := rfl
  have hBridge23 : ((q11EdgeS001G001082P06LogY ^ 2) * q11EdgeS001G001082P06LogH4) = N3.frac (339146810192165563693458207742462107761253052) (83701258753014784743378337391208638429405240735625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83701258753014784743378337391208638429405240735625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83701258753014784743378337391208638429405240735625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83701258753014784743378337391208638429405240735625 + (339146810192165563693458207742462107761253052 : Int) * 7) * (83701258753014784743378337391208638429405240735625 : Int) = (11957661825812304271760598799808976523451367072427 : Int) * 7 * 83701258753014784743378337391208638429405240735625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082P06LogY ^ 2) * q11EdgeS001G001082P06LogH4)) = N3.frac (11957661825812304271760598799808976523451367072427) (83701258753014784743378337391208638429405240735625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83701258753014784743378337391208638429405240735625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83701258753014784743378337391208638429405240735625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11957661825812304271760598799808976523451367072427 : Int) * 83701258753014784743378337391208638429405240735625 = (11957661825812304271760598799808976523451367072427 : Int) * 83701258753014784743378337391208638429405240735625 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082P06LogY ^ 2) * q11EdgeS001G001082P06LogH4)) = q11EdgeS001G001082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P06LogY ^ 2) 3 2 q11EdgeS001G001082P06LogH4 q11EdgeS001G001082P06LogH3 q11EdgeS001G001082P06LogH4_exact hBridge32
theorem q11EdgeS001G001082P06LogH2_exact : hsum (q11EdgeS001G001082P06LogY ^ 2) 2 4 = q11EdgeS001G001082P06LogH2 := by
  have hBridge1 : q11EdgeS001G001082P06LogY = N3.frac (-13199509397) (2185823746155) := rfl
  have hInt2 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13199509397 : Int) * (-13199509397 : Int) * (4777825449255077877284025 : Int) = (174227048321491303609 : Int) * 2185823746155 * 2185823746155 := rfl
  have hBridge6 : (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogY) = N3.frac (174227048321491303609) (4777825449255077877284025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P06LogY ^ 2) = (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogY) := pow_two q11EdgeS001G001082P06LogY
  have hBridge8 : (q11EdgeS001G001082P06LogY ^ 2) = N3.frac (174227048321491303609) (4777825449255077877284025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P06LogH2 = N3.frac (79984084189092414538041819268137855915843095133701686341176317087761667168) (399910004204838383428889883282302861902928999352811942630053966768060890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P06LogH3 = N3.frac (11957661825812304271760598799808976523451367072427) (83701258753014784743378337391208638429405240735625) := rfl
  have hInt19 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83701258753014784743378337391208638429405240735625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (399910004204838383428889883282302861902928999352811942630053966768060890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (174227048321491303609 : Int) * (11957661825812304271760598799808976523451367072427 : Int) * (399910004204838383428889883282302861902928999352811942630053966768060890625 : Int) = (2083348124737852263842611677283535257295263139297815165523734149489043 : Int) * 4777825449255077877284025 * 83701258753014784743378337391208638429405240735625 := rfl
  have hBridge23 : ((q11EdgeS001G001082P06LogY ^ 2) * q11EdgeS001G001082P06LogH3) = N3.frac (2083348124737852263842611677283535257295263139297815165523734149489043) (399910004204838383428889883282302861902928999352811942630053966768060890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (399910004204838383428889883282302861902928999352811942630053966768060890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (399910004204838383428889883282302861902928999352811942630053966768060890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 399910004204838383428889883282302861902928999352811942630053966768060890625 + (2083348124737852263842611677283535257295263139297815165523734149489043 : Int) * 5) * (399910004204838383428889883282302861902928999352811942630053966768060890625 : Int) = (79984084189092414538041819268137855915843095133701686341176317087761667168 : Int) * 5 * 399910004204838383428889883282302861902928999352811942630053966768060890625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082P06LogY ^ 2) * q11EdgeS001G001082P06LogH3)) = N3.frac (79984084189092414538041819268137855915843095133701686341176317087761667168) (399910004204838383428889883282302861902928999352811942630053966768060890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (399910004204838383428889883282302861902928999352811942630053966768060890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (399910004204838383428889883282302861902928999352811942630053966768060890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (79984084189092414538041819268137855915843095133701686341176317087761667168 : Int) * 399910004204838383428889883282302861902928999352811942630053966768060890625 = (79984084189092414538041819268137855915843095133701686341176317087761667168 : Int) * 399910004204838383428889883282302861902928999352811942630053966768060890625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082P06LogY ^ 2) * q11EdgeS001G001082P06LogH3)) = q11EdgeS001G001082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P06LogY ^ 2) 2 3 q11EdgeS001G001082P06LogH3 q11EdgeS001G001082P06LogH2 q11EdgeS001G001082P06LogH3_exact hBridge32
theorem q11EdgeS001G001082P06LogH1_exact : hsum (q11EdgeS001G001082P06LogY ^ 2) 1 5 = q11EdgeS001G001082P06LogH1 := by
  have hBridge1 : q11EdgeS001G001082P06LogY = N3.frac (-13199509397) (2185823746155) := rfl
  have hInt2 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13199509397 : Int) * (-13199509397 : Int) * (4777825449255077877284025 : Int) = (174227048321491303609 : Int) * 2185823746155 * 2185823746155 := rfl
  have hBridge6 : (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogY) = N3.frac (174227048321491303609) (4777825449255077877284025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P06LogY ^ 2) = (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogY) := pow_two q11EdgeS001G001082P06LogY
  have hBridge8 : (q11EdgeS001G001082P06LogY ^ 2) = N3.frac (174227048321491303609) (4777825449255077877284025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P06LogH1 = N3.frac (636914000558094973984606629663299611891480203469995570885250976234979918360532340175452638690131187) (1910700195501582032255785653082258698673164795532448808797628888015343977853857116923652697584765625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P06LogH2 = N3.frac (79984084189092414538041819268137855915843095133701686341176317087761667168) (399910004204838383428889883282302861902928999352811942630053966768060890625) := rfl
  have hInt19 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (399910004204838383428889883282302861902928999352811942630053966768060890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1910700195501582032255785653082258698673164795532448808797628888015343977853857116923652697584765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (174227048321491303609 : Int) * (79984084189092414538041819268137855915843095133701686341176317087761667168 : Int) * (1910700195501582032255785653082258698673164795532448808797628888015343977853857116923652697584765625 : Int) = (13935390900963232678078635880045667091938292512634619374680229865259075913301200901739495209312 : Int) * 4777825449255077877284025 * 399910004204838383428889883282302861902928999352811942630053966768060890625 := rfl
  have hBridge23 : ((q11EdgeS001G001082P06LogY ^ 2) * q11EdgeS001G001082P06LogH2) = N3.frac (13935390900963232678078635880045667091938292512634619374680229865259075913301200901739495209312) (1910700195501582032255785653082258698673164795532448808797628888015343977853857116923652697584765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1910700195501582032255785653082258698673164795532448808797628888015343977853857116923652697584765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1910700195501582032255785653082258698673164795532448808797628888015343977853857116923652697584765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1910700195501582032255785653082258698673164795532448808797628888015343977853857116923652697584765625 + (13935390900963232678078635880045667091938292512634619374680229865259075913301200901739495209312 : Int) * 3) * (1910700195501582032255785653082258698673164795532448808797628888015343977853857116923652697584765625 : Int) = (636914000558094973984606629663299611891480203469995570885250976234979918360532340175452638690131187 : Int) * 3 * 1910700195501582032255785653082258698673164795532448808797628888015343977853857116923652697584765625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082P06LogY ^ 2) * q11EdgeS001G001082P06LogH2)) = N3.frac (636914000558094973984606629663299611891480203469995570885250976234979918360532340175452638690131187) (1910700195501582032255785653082258698673164795532448808797628888015343977853857116923652697584765625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1910700195501582032255785653082258698673164795532448808797628888015343977853857116923652697584765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1910700195501582032255785653082258698673164795532448808797628888015343977853857116923652697584765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (636914000558094973984606629663299611891480203469995570885250976234979918360532340175452638690131187 : Int) * 1910700195501582032255785653082258698673164795532448808797628888015343977853857116923652697584765625 = (636914000558094973984606629663299611891480203469995570885250976234979918360532340175452638690131187 : Int) * 1910700195501582032255785653082258698673164795532448808797628888015343977853857116923652697584765625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082P06LogY ^ 2) * q11EdgeS001G001082P06LogH2)) = q11EdgeS001G001082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P06LogY ^ 2) 1 4 q11EdgeS001G001082P06LogH2 q11EdgeS001G001082P06LogH1 q11EdgeS001G001082P06LogH2_exact hBridge32
theorem q11EdgeS001G001082P06LogH0_exact : hsum (q11EdgeS001G001082P06LogY ^ 2) 0 6 = q11EdgeS001G001082P06LogH0 := by
  have hBridge1 : q11EdgeS001G001082P06LogY = N3.frac (-13199509397) (2185823746155) := rfl
  have hInt2 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13199509397 : Int) * (-13199509397 : Int) * (4777825449255077877284025 : Int) = (174227048321491303609 : Int) * 2185823746155 * 2185823746155 := rfl
  have hBridge6 : (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogY) = N3.frac (174227048321491303609) (4777825449255077877284025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P06LogY ^ 2) = (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogY) := pow_two q11EdgeS001G001082P06LogY
  have hBridge8 : (q11EdgeS001G001082P06LogY ^ 2) = N3.frac (174227048321491303609) (4777825449255077877284025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P06LogH0 = N3.frac (9129102987610463173019693908859240471040788785178009896182990747293393326394638326383848376365562908500914000720603038194508) (9128992019964111303467546688741989062988999868804837543769248149827663432186622166261851411514161906644876125599091181640625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P06LogH1 = N3.frac (636914000558094973984606629663299611891480203469995570885250976234979918360532340175452638690131187) (1910700195501582032255785653082258698673164795532448808797628888015343977853857116923652697584765625) := rfl
  have hInt19 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1910700195501582032255785653082258698673164795532448808797628888015343977853857116923652697584765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9128992019964111303467546688741989062988999868804837543769248149827663432186622166261851411514161906644876125599091181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (174227048321491303609 : Int) * (636914000558094973984606629663299611891480203469995570885250976234979918360532340175452638690131187 : Int) * (9128992019964111303467546688741989062988999868804837543769248149827663432186622166261851411514161906644876125599091181640625 : Int) = (110967646351869552147220117251408051788916373172352413742597465729894208016160121996964851401001856037875121511856553883 : Int) * 4777825449255077877284025 * 1910700195501582032255785653082258698673164795532448808797628888015343977853857116923652697584765625 := rfl
  have hBridge23 : ((q11EdgeS001G001082P06LogY ^ 2) * q11EdgeS001G001082P06LogH1) = N3.frac (110967646351869552147220117251408051788916373172352413742597465729894208016160121996964851401001856037875121511856553883) (9128992019964111303467546688741989062988999868804837543769248149827663432186622166261851411514161906644876125599091181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9128992019964111303467546688741989062988999868804837543769248149827663432186622166261851411514161906644876125599091181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9128992019964111303467546688741989062988999868804837543769248149827663432186622166261851411514161906644876125599091181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9128992019964111303467546688741989062988999868804837543769248149827663432186622166261851411514161906644876125599091181640625 + (110967646351869552147220117251408051788916373172352413742597465729894208016160121996964851401001856037875121511856553883 : Int) * 1) * (9128992019964111303467546688741989062988999868804837543769248149827663432186622166261851411514161906644876125599091181640625 : Int) = (9129102987610463173019693908859240471040788785178009896182990747293393326394638326383848376365562908500914000720603038194508 : Int) * 1 * 9128992019964111303467546688741989062988999868804837543769248149827663432186622166261851411514161906644876125599091181640625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082P06LogY ^ 2) * q11EdgeS001G001082P06LogH1)) = N3.frac (9129102987610463173019693908859240471040788785178009896182990747293393326394638326383848376365562908500914000720603038194508) (9128992019964111303467546688741989062988999868804837543769248149827663432186622166261851411514161906644876125599091181640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9128992019964111303467546688741989062988999868804837543769248149827663432186622166261851411514161906644876125599091181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9128992019964111303467546688741989062988999868804837543769248149827663432186622166261851411514161906644876125599091181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9129102987610463173019693908859240471040788785178009896182990747293393326394638326383848376365562908500914000720603038194508 : Int) * 9128992019964111303467546688741989062988999868804837543769248149827663432186622166261851411514161906644876125599091181640625 = (9129102987610463173019693908859240471040788785178009896182990747293393326394638326383848376365562908500914000720603038194508 : Int) * 9128992019964111303467546688741989062988999868804837543769248149827663432186622166261851411514161906644876125599091181640625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082P06LogY ^ 2) * q11EdgeS001G001082P06LogH1)) = q11EdgeS001G001082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P06LogY ^ 2) 0 5 q11EdgeS001G001082P06LogH1 q11EdgeS001G001082P06LogH0 q11EdgeS001G001082P06LogH1_exact hBridge32
theorem q11EdgeS001G001082P06LogP0_exact : (q11EdgeS001G001082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G001082P06LogP0 := by
  have hBridge1 : q11EdgeS001G001082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G001082P06LogP1_exact : (q11EdgeS001G001082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G001082P06LogP1 := by
  have hBridge1 : q11EdgeS001G001082P06LogP1 = N3.frac (174227048321491303609) (4777825449255077877284025) := rfl
  have hBridge2 : q11EdgeS001G001082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082P06LogY = N3.frac (-13199509397) (2185823746155) := rfl
  have hInt4 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13199509397 : Int) * (-13199509397 : Int) * (4777825449255077877284025 : Int) = (174227048321491303609 : Int) * 2185823746155 * 2185823746155 := rfl
  have hBridge8 : (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogY) = N3.frac (174227048321491303609) (4777825449255077877284025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P06LogY ^ 2) = (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogY) := pow_two q11EdgeS001G001082P06LogY
  have hBridge10 : (q11EdgeS001G001082P06LogY ^ 2) = N3.frac (174227048321491303609) (4777825449255077877284025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (174227048321491303609 : Int) * (4777825449255077877284025 : Int) = (174227048321491303609 : Int) * 1 * 4777825449255077877284025 := rfl
  have hBridge15 : (q11EdgeS001G001082P06LogP0 * (q11EdgeS001G001082P06LogY ^ 2)) = N3.frac (174227048321491303609) (4777825449255077877284025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (174227048321491303609 : Int) * 4777825449255077877284025 = (174227048321491303609 : Int) * 4777825449255077877284025 := rfl
  have hBridge19 : (q11EdgeS001G001082P06LogP0 * (q11EdgeS001G001082P06LogY ^ 2)) = q11EdgeS001G001082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P06LogY ^ 2) 0 q11EdgeS001G001082P06LogP0 q11EdgeS001G001082P06LogP1 q11EdgeS001G001082P06LogP0_exact hBridge19
theorem q11EdgeS001G001082P06LogP2_exact : (q11EdgeS001G001082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G001082P06LogP2 := by
  have hBridge1 : q11EdgeS001G001082P06LogP2 = N3.frac (30355064366819265674292290760214216424881) (22827616023549486748194092015784174117110520200625) := rfl
  have hBridge2 : q11EdgeS001G001082P06LogP1 = N3.frac (174227048321491303609) (4777825449255077877284025) := rfl
  have hBridge3 : q11EdgeS001G001082P06LogY = N3.frac (-13199509397) (2185823746155) := rfl
  have hInt4 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13199509397 : Int) * (-13199509397 : Int) * (4777825449255077877284025 : Int) = (174227048321491303609 : Int) * 2185823746155 * 2185823746155 := rfl
  have hBridge8 : (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogY) = N3.frac (174227048321491303609) (4777825449255077877284025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P06LogY ^ 2) = (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogY) := pow_two q11EdgeS001G001082P06LogY
  have hBridge10 : (q11EdgeS001G001082P06LogY ^ 2) = N3.frac (174227048321491303609) (4777825449255077877284025) := hBridge9.trans hBridge8
  have hInt11 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22827616023549486748194092015784174117110520200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (174227048321491303609 : Int) * (174227048321491303609 : Int) * (22827616023549486748194092015784174117110520200625 : Int) = (30355064366819265674292290760214216424881 : Int) * 4777825449255077877284025 * 4777825449255077877284025 := rfl
  have hBridge15 : (q11EdgeS001G001082P06LogP1 * (q11EdgeS001G001082P06LogY ^ 2)) = N3.frac (30355064366819265674292290760214216424881) (22827616023549486748194092015784174117110520200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22827616023549486748194092015784174117110520200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22827616023549486748194092015784174117110520200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30355064366819265674292290760214216424881 : Int) * 22827616023549486748194092015784174117110520200625 = (30355064366819265674292290760214216424881 : Int) * 22827616023549486748194092015784174117110520200625 := rfl
  have hBridge19 : (q11EdgeS001G001082P06LogP1 * (q11EdgeS001G001082P06LogY ^ 2)) = q11EdgeS001G001082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P06LogY ^ 2) 1 q11EdgeS001G001082P06LogP1 q11EdgeS001G001082P06LogP2 q11EdgeS001G001082P06LogP1_exact hBridge19
theorem q11EdgeS001G001082P06LogP3_exact : (q11EdgeS001G001082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G001082P06LogP3 := by
  have hBridge1 : q11EdgeS001G001082P06LogP3 = N3.frac (5288673266239799022383505194834133730340264451817452112695529) (109066364783137740935151786349718962337162454368948711626378354573107515625) := rfl
  have hBridge2 : q11EdgeS001G001082P06LogP2 = N3.frac (30355064366819265674292290760214216424881) (22827616023549486748194092015784174117110520200625) := rfl
  have hBridge3 : q11EdgeS001G001082P06LogY = N3.frac (-13199509397) (2185823746155) := rfl
  have hInt4 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13199509397 : Int) * (-13199509397 : Int) * (4777825449255077877284025 : Int) = (174227048321491303609 : Int) * 2185823746155 * 2185823746155 := rfl
  have hBridge8 : (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogY) = N3.frac (174227048321491303609) (4777825449255077877284025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P06LogY ^ 2) = (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogY) := pow_two q11EdgeS001G001082P06LogY
  have hBridge10 : (q11EdgeS001G001082P06LogY ^ 2) = N3.frac (174227048321491303609) (4777825449255077877284025) := hBridge9.trans hBridge8
  have hInt11 : (22827616023549486748194092015784174117110520200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109066364783137740935151786349718962337162454368948711626378354573107515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30355064366819265674292290760214216424881 : Int) * (174227048321491303609 : Int) * (109066364783137740935151786349718962337162454368948711626378354573107515625 : Int) = (5288673266239799022383505194834133730340264451817452112695529 : Int) * 22827616023549486748194092015784174117110520200625 * 4777825449255077877284025 := rfl
  have hBridge15 : (q11EdgeS001G001082P06LogP2 * (q11EdgeS001G001082P06LogY ^ 2)) = N3.frac (5288673266239799022383505194834133730340264451817452112695529) (109066364783137740935151786349718962337162454368948711626378354573107515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109066364783137740935151786349718962337162454368948711626378354573107515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109066364783137740935151786349718962337162454368948711626378354573107515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5288673266239799022383505194834133730340264451817452112695529 : Int) * 109066364783137740935151786349718962337162454368948711626378354573107515625 = (5288673266239799022383505194834133730340264451817452112695529 : Int) * 109066364783137740935151786349718962337162454368948711626378354573107515625 := rfl
  have hBridge19 : (q11EdgeS001G001082P06LogP2 * (q11EdgeS001G001082P06LogY ^ 2)) = q11EdgeS001G001082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P06LogY ^ 2) 2 q11EdgeS001G001082P06LogP2 q11EdgeS001G001082P06LogP3 q11EdgeS001G001082P06LogP2_exact hBridge19
theorem q11EdgeS001G001082P06LogP4_exact : (q11EdgeS001G001082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G001082P06LogP4 := by
  have hBridge1 : q11EdgeS001G001082P06LogP4 = N3.frac (921429932713740706508664951292852824900461496476822610232899789475808797115864161) (521100053318613281524305178113343281456317671508849675126626060367821084869233759160996190250390625) := rfl
  have hBridge2 : q11EdgeS001G001082P06LogP3 = N3.frac (5288673266239799022383505194834133730340264451817452112695529) (109066364783137740935151786349718962337162454368948711626378354573107515625) := rfl
  have hBridge3 : q11EdgeS001G001082P06LogY = N3.frac (-13199509397) (2185823746155) := rfl
  have hInt4 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13199509397 : Int) * (-13199509397 : Int) * (4777825449255077877284025 : Int) = (174227048321491303609 : Int) * 2185823746155 * 2185823746155 := rfl
  have hBridge8 : (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogY) = N3.frac (174227048321491303609) (4777825449255077877284025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P06LogY ^ 2) = (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogY) := pow_two q11EdgeS001G001082P06LogY
  have hBridge10 : (q11EdgeS001G001082P06LogY ^ 2) = N3.frac (174227048321491303609) (4777825449255077877284025) := hBridge9.trans hBridge8
  have hInt11 : (109066364783137740935151786349718962337162454368948711626378354573107515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (521100053318613281524305178113343281456317671508849675126626060367821084869233759160996190250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5288673266239799022383505194834133730340264451817452112695529 : Int) * (174227048321491303609 : Int) * (521100053318613281524305178113343281456317671508849675126626060367821084869233759160996190250390625 : Int) = (921429932713740706508664951292852824900461496476822610232899789475808797115864161 : Int) * 109066364783137740935151786349718962337162454368948711626378354573107515625 * 4777825449255077877284025 := rfl
  have hBridge15 : (q11EdgeS001G001082P06LogP3 * (q11EdgeS001G001082P06LogY ^ 2)) = N3.frac (921429932713740706508664951292852824900461496476822610232899789475808797115864161) (521100053318613281524305178113343281456317671508849675126626060367821084869233759160996190250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (521100053318613281524305178113343281456317671508849675126626060367821084869233759160996190250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (521100053318613281524305178113343281456317671508849675126626060367821084869233759160996190250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (921429932713740706508664951292852824900461496476822610232899789475808797115864161 : Int) * 521100053318613281524305178113343281456317671508849675126626060367821084869233759160996190250390625 = (921429932713740706508664951292852824900461496476822610232899789475808797115864161 : Int) * 521100053318613281524305178113343281456317671508849675126626060367821084869233759160996190250390625 := rfl
  have hBridge19 : (q11EdgeS001G001082P06LogP3 * (q11EdgeS001G001082P06LogY ^ 2)) = q11EdgeS001G001082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P06LogY ^ 2) 3 q11EdgeS001G001082P06LogP3 q11EdgeS001G001082P06LogP4 q11EdgeS001G001082P06LogP3_exact hBridge19
theorem q11EdgeS001G001082P06LogP5_exact : (q11EdgeS001G001082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G001082P06LogP5 := by
  have hBridge1 : q11EdgeS001G001082P06LogP5 = N3.frac (160538017411785382584932735647096897426216044970646785968577384418212690552767355694436096534453057049) (2489725096353848537309330915111451562633363600583137511937067677225726390596351499889595839503862338175875306981570322265625) := rfl
  have hBridge2 : q11EdgeS001G001082P06LogP4 = N3.frac (921429932713740706508664951292852824900461496476822610232899789475808797115864161) (521100053318613281524305178113343281456317671508849675126626060367821084869233759160996190250390625) := rfl
  have hBridge3 : q11EdgeS001G001082P06LogY = N3.frac (-13199509397) (2185823746155) := rfl
  have hInt4 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13199509397 : Int) * (-13199509397 : Int) * (4777825449255077877284025 : Int) = (174227048321491303609 : Int) * 2185823746155 * 2185823746155 := rfl
  have hBridge8 : (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogY) = N3.frac (174227048321491303609) (4777825449255077877284025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P06LogY ^ 2) = (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogY) := pow_two q11EdgeS001G001082P06LogY
  have hBridge10 : (q11EdgeS001G001082P06LogY ^ 2) = N3.frac (174227048321491303609) (4777825449255077877284025) := hBridge9.trans hBridge8
  have hInt11 : (521100053318613281524305178113343281456317671508849675126626060367821084869233759160996190250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2489725096353848537309330915111451562633363600583137511937067677225726390596351499889595839503862338175875306981570322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (921429932713740706508664951292852824900461496476822610232899789475808797115864161 : Int) * (174227048321491303609 : Int) * (2489725096353848537309330915111451562633363600583137511937067677225726390596351499889595839503862338175875306981570322265625 : Int) = (160538017411785382584932735647096897426216044970646785968577384418212690552767355694436096534453057049 : Int) * 521100053318613281524305178113343281456317671508849675126626060367821084869233759160996190250390625 * 4777825449255077877284025 := rfl
  have hBridge15 : (q11EdgeS001G001082P06LogP4 * (q11EdgeS001G001082P06LogY ^ 2)) = N3.frac (160538017411785382584932735647096897426216044970646785968577384418212690552767355694436096534453057049) (2489725096353848537309330915111451562633363600583137511937067677225726390596351499889595839503862338175875306981570322265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2489725096353848537309330915111451562633363600583137511937067677225726390596351499889595839503862338175875306981570322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2489725096353848537309330915111451562633363600583137511937067677225726390596351499889595839503862338175875306981570322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (160538017411785382584932735647096897426216044970646785968577384418212690552767355694436096534453057049 : Int) * 2489725096353848537309330915111451562633363600583137511937067677225726390596351499889595839503862338175875306981570322265625 = (160538017411785382584932735647096897426216044970646785968577384418212690552767355694436096534453057049 : Int) * 2489725096353848537309330915111451562633363600583137511937067677225726390596351499889595839503862338175875306981570322265625 := rfl
  have hBridge19 : (q11EdgeS001G001082P06LogP4 * (q11EdgeS001G001082P06LogY ^ 2)) = q11EdgeS001G001082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P06LogY ^ 2) 4 q11EdgeS001G001082P06LogP4 q11EdgeS001G001082P06LogP5 q11EdgeS001G001082P06LogP4_exact hBridge19
theorem q11EdgeS001G001082P06LogP6_exact : (q11EdgeS001G001082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G001082P06LogP6 := by
  have hBridge1 : q11EdgeS001G001082P06LogP6 = N3.frac (27970064917039544113842662617718893553292185055364589359678461807670347538952866541044087108544836567229541844498256589841) (11895471927008468443246651527550273200206881063485766591482227009883988279042147667242058734932805589014161676384476886225819682885786965859619140625) := rfl
  have hBridge2 : q11EdgeS001G001082P06LogP5 = N3.frac (160538017411785382584932735647096897426216044970646785968577384418212690552767355694436096534453057049) (2489725096353848537309330915111451562633363600583137511937067677225726390596351499889595839503862338175875306981570322265625) := rfl
  have hBridge3 : q11EdgeS001G001082P06LogY = N3.frac (-13199509397) (2185823746155) := rfl
  have hInt4 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13199509397 : Int) * (-13199509397 : Int) * (4777825449255077877284025 : Int) = (174227048321491303609 : Int) * 2185823746155 * 2185823746155 := rfl
  have hBridge8 : (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogY) = N3.frac (174227048321491303609) (4777825449255077877284025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P06LogY ^ 2) = (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogY) := pow_two q11EdgeS001G001082P06LogY
  have hBridge10 : (q11EdgeS001G001082P06LogY ^ 2) = N3.frac (174227048321491303609) (4777825449255077877284025) := hBridge9.trans hBridge8
  have hInt11 : (2489725096353848537309330915111451562633363600583137511937067677225726390596351499889595839503862338175875306981570322265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11895471927008468443246651527550273200206881063485766591482227009883988279042147667242058734932805589014161676384476886225819682885786965859619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (160538017411785382584932735647096897426216044970646785968577384418212690552767355694436096534453057049 : Int) * (174227048321491303609 : Int) * (11895471927008468443246651527550273200206881063485766591482227009883988279042147667242058734932805589014161676384476886225819682885786965859619140625 : Int) = (27970064917039544113842662617718893553292185055364589359678461807670347538952866541044087108544836567229541844498256589841 : Int) * 2489725096353848537309330915111451562633363600583137511937067677225726390596351499889595839503862338175875306981570322265625 * 4777825449255077877284025 := rfl
  have hBridge15 : (q11EdgeS001G001082P06LogP5 * (q11EdgeS001G001082P06LogY ^ 2)) = N3.frac (27970064917039544113842662617718893553292185055364589359678461807670347538952866541044087108544836567229541844498256589841) (11895471927008468443246651527550273200206881063485766591482227009883988279042147667242058734932805589014161676384476886225819682885786965859619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11895471927008468443246651527550273200206881063485766591482227009883988279042147667242058734932805589014161676384476886225819682885786965859619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11895471927008468443246651527550273200206881063485766591482227009883988279042147667242058734932805589014161676384476886225819682885786965859619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27970064917039544113842662617718893553292185055364589359678461807670347538952866541044087108544836567229541844498256589841 : Int) * 11895471927008468443246651527550273200206881063485766591482227009883988279042147667242058734932805589014161676384476886225819682885786965859619140625 = (27970064917039544113842662617718893553292185055364589359678461807670347538952866541044087108544836567229541844498256589841 : Int) * 11895471927008468443246651527550273200206881063485766591482227009883988279042147667242058734932805589014161676384476886225819682885786965859619140625 := rfl
  have hBridge19 : (q11EdgeS001G001082P06LogP5 * (q11EdgeS001G001082P06LogY ^ 2)) = q11EdgeS001G001082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P06LogY ^ 2) 5 q11EdgeS001G001082P06LogP5 q11EdgeS001G001082P06LogP6 q11EdgeS001G001082P06LogP5_exact hBridge19
def q11EdgeS001G001082P06LogPositive : QI := ⟨((748844006243 : Rat) / 1099511627776), ((748844006245 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G001082P06LogPositive_exact : logPos q11EdgeS001G001082P06LogArgument q11EdgeS001G001082P06LogK = q11EdgeS001G001082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G001082P06LogArgument q11EdgeS001G001082P06LogK q11EdgeS001G001082P06LogDown q11EdgeS001G001082P06LogUp q11EdgeS001G001082P06LogY q11EdgeS001G001082P06LogH0 q11EdgeS001G001082P06LogP6 q11EdgeS001G001082P06LogPositive
    q11EdgeS001G001082P06LogDown_exact q11EdgeS001G001082P06LogUp_exact q11EdgeS001G001082P06LogY_exact q11EdgeS001G001082P06LogH0_exact q11EdgeS001G001082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P06LogDown = N3.frac (1086312118379) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G001082P06LogUp = N3.frac (271578029595) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G001082P06LogY = N3.frac (-13199509397) (2185823746155) := rfl
  have hBridge7 : q11EdgeS001G001082P06LogH0 = N3.frac (9129102987610463173019693908859240471040788785178009896182990747293393326394638326383848376365562908500914000720603038194508) (9128992019964111303467546688741989062988999868804837543769248149827663432186622166261851411514161906644876125599091181640625) := rfl
  have hBridge8 : q11EdgeS001G001082P06LogP6 = N3.frac (27970064917039544113842662617718893553292185055364589359678461807670347538952866541044087108544836567229541844498256589841) (11895471927008468443246651527550273200206881063485766591482227009883988279042147667242058734932805589014161676384476886225819682885786965859619140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1086312118379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1086312118378 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G001082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2185823746155 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2185823746154 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-13199509397 : Int) * 1 < (0 : Int) * 2185823746155 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13199509396 rfl
  have hBridge16 : q11EdgeS001G001082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G001082P06LogY) = N3.frac (13199509397) (2185823746155) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-13199509397) (2185823746155))
  have hInt18 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9128992019964111303467546688741989062988999868804837543769248149827663432186622166261851411514161906644876125599091181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19954367535697054318000812944653380297908653954787793522507886769744106000992667266534041304981859879617700520092927780317136496435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-13199509397 : Int) * (9129102987610463173019693908859240471040788785178009896182990747293393326394638326383848376365562908500914000720603038194508 : Int) * (19954367535697054318000812944653380297908653954787793522507886769744106000992667266534041304981859879617700520092927780317136496435546875 : Int) = (-120499680671145083227795886616051206147785597940249355942426380800463197527763116719519959672860440317952465535600464574155158259791676 : Int) * 2185823746155 * 9128992019964111303467546688741989062988999868804837543769248149827663432186622166261851411514161906644876125599091181640625 := rfl
  have hBridge22 : (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogH0) = N3.frac (-120499680671145083227795886616051206147785597940249355942426380800463197527763116719519959672860440317952465535600464574155158259791676) (19954367535697054318000812944653380297908653954787793522507886769744106000992667266534041304981859879617700520092927780317136496435546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19954367535697054318000812944653380297908653954787793522507886769744106000992667266534041304981859879617700520092927780317136496435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19954367535697054318000812944653380297908653954787793522507886769744106000992667266534041304981859879617700520092927780317136496435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-120499680671145083227795886616051206147785597940249355942426380800463197527763116719519959672860440317952465535600464574155158259791676 : Int) * (19954367535697054318000812944653380297908653954787793522507886769744106000992667266534041304981859879617700520092927780317136496435546875 : Int) = (-240999361342290166455591773232102412295571195880498711884852761600926395055526233439039919345720880635904931071200929148310316519583352 : Int) * 1 * 19954367535697054318000812944653380297908653954787793522507886769744106000992667266534041304981859879617700520092927780317136496435546875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogH0)) = N3.frac (-240999361342290166455591773232102412295571195880498711884852761600926395055526233439039919345720880635904931071200929148310316519583352) (19954367535697054318000812944653380297908653954787793522507886769744106000992667266534041304981859879617700520092927780317136496435546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11895471927008468443246651527550273200206881063485766591482227009883988279042147667242058734932805589014161676384476886225819682885786965859619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26001405009775287215026496852609791356569905087196988713515626956846743472048018689147731201165365274783256188821552063540130898530945006720543799802479248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13199509397 : Int) * (27970064917039544113842662617718893553292185055364589359678461807670347538952866541044087108544836567229541844498256589841 : Int) * (26001405009775287215026496852609791356569905087196988713515626956846743472048018689147731201165365274783256188821552063540130898530945006720543799802479248046875 : Int) = (369191134707163487951262263002081154161122916924947862514122069528850359018664185448598313980524129264975559832459450607723454235877 : Int) * 2185823746155 * 11895471927008468443246651527550273200206881063485766591482227009883988279042147667242058734932805589014161676384476886225819682885786965859619140625 := rfl
  have hBridge32 : ((-q11EdgeS001G001082P06LogY) * q11EdgeS001G001082P06LogP6) = N3.frac (369191134707163487951262263002081154161122916924947862514122069528850359018664185448598313980524129264975559832459450607723454235877) (26001405009775287215026496852609791356569905087196988713515626956846743472048018689147731201165365274783256188821552063540130898530945006720543799802479248046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2185823746155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-13199509397 : Int) * (-13199509397 : Int) * (4777825449255077877284025 : Int) = (174227048321491303609 : Int) * 2185823746155 * 2185823746155 := rfl
  have hBridge37 : (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogY) = N3.frac (174227048321491303609) (4777825449255077877284025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G001082P06LogY ^ 2) = (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogY) := pow_two q11EdgeS001G001082P06LogY
  have hBridge39 : (q11EdgeS001G001082P06LogY ^ 2) = N3.frac (174227048321491303609) (4777825449255077877284025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4777825449255077877284025 - (174227048321491303609 : Int) * 1) * (4777825449255077877284025 : Int) = (4777651222206756385980416 : Int) * 1 * 4777825449255077877284025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G001082P06LogY ^ 2)) = N3.frac (4777651222206756385980416) (4777825449255077877284025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26001405009775287215026496852609791356569905087196988713515626956846743472048018689147731201165365274783256188821552063540130898530945006720543799802479248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4777825449255077877284025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26000456848714323572837079046318116126673316624683128906424303155458982774437689370744522691804734801490886435091835829219695222209444277219277091635200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4777651222206756385980416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (369191134707163487951262263002081154161122916924947862514122069528850359018664185448598313980524129264975559832459450607723454235877 : Int) * 4777825449255077877284025 * (26000456848714323572837079046318116126673316624683128906424303155458982774437689370744522691804734801490886435091835829219695222209444277219277091635200000000000 : Int) = (369191134707163487951262263002081154161122916924947862514122069528850359018664185448598313980524129264975559832459450607723454235877 : Int) * 26001405009775287215026496852609791356569905087196988713515626956846743472048018689147731201165365274783256188821552063540130898530945006720543799802479248046875 * (4777651222206756385980416 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G001082P06LogY) * q11EdgeS001G001082P06LogP6) / ((1 : Rat) - (q11EdgeS001G001082P06LogY ^ 2))) = N3.frac (369191134707163487951262263002081154161122916924947862514122069528850359018664185448598313980524129264975559832459450607723454235877) (26000456848714323572837079046318116126673316624683128906424303155458982774437689370744522691804734801490886435091835829219695222209444277219277091635200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26000456848714323572837079046318116126673316624683128906424303155458982774437689370744522691804734801490886435091835829219695222209444277219277091635200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13000228424357161786418539523159058063336658312341564453212151577729491387218844685372261345902367400745443217545917914609847611104722138609638545817600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (369191134707163487951262263002081154161122916924947862514122069528850359018664185448598313980524129264975559832459450607723454235877 : Int) * (13000228424357161786418539523159058063336658312341564453212151577729491387218844685372261345902367400745443217545917914609847611104722138609638545817600000000000 : Int) = (369191134707163487951262263002081154161122916924947862514122069528850359018664185448598313980524129264975559832459450607723454235877 : Int) * 1 * 26000456848714323572837079046318116126673316624683128906424303155458982774437689370744522691804734801490886435091835829219695222209444277219277091635200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G001082P06LogY) * q11EdgeS001G001082P06LogP6) / ((1 : Rat) - (q11EdgeS001G001082P06LogY ^ 2)))) = N3.frac (369191134707163487951262263002081154161122916924947862514122069528850359018664185448598313980524129264975559832459450607723454235877) (13000228424357161786418539523159058063336658312341564453212151577729491387218844685372261345902367400745443217545917914609847611104722138609638545817600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G001082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G001082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G001082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G001082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((271578029595 : Int) * 1099511627776 - (1086312118379 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G001082P06LogUp - q11EdgeS001G001082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1086312118379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1086312118379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1086312118379 : Int) = (1 : Int) * 1099511627776 * (1086312118379 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G001082P06LogUp - q11EdgeS001G001082P06LogDown) / q11EdgeS001G001082P06LogDown) = N3.frac (1) (1086312118379) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (19954367535697054318000812944653380297908653954787793522507886769744106000992667266534041304981859879617700520092927780317136496435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13000228424357161786418539523159058063336658312341564453212151577729491387218844685372261345902367400745443217545917914609847611104722138609638545817600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (28600502533585755930120786950949927739340648287151441797066733471004881051881458307818974960985208281639975078601019412141664744430388704941204800798720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-240999361342290166455591773232102412295571195880498711884852761600926395055526233439039919345720880635904931071200929148310316519583352 : Int) * 13000228424357161786418539523159058063336658312341564453212151577729491387218844685372261345902367400745443217545917914609847611104722138609638545817600000000000 - (369191134707163487951262263002081154161122916924947862514122069528850359018664185448598313980524129264975559832459450607723454235877 : Int) * 19954367535697054318000812944653380297908653954787793522507886769744106000992667266534041304981859879617700520092927780317136496435546875) * (28600502533585755930120786950949927739340648287151441797066733471004881051881458307818974960985208281639975078601019412141664744430388704941204800798720000000000 : Int) = (-345423267980412099305958521733021542447165155647057820833472415654345733042764445407143352164114477376770180108726103501487260455578978231607027390961504809259 : Int) * 19954367535697054318000812944653380297908653954787793522507886769744106000992667266534041304981859879617700520092927780317136496435546875 * 13000228424357161786418539523159058063336658312341564453212151577729491387218844685372261345902367400745443217545917914609847611104722138609638545817600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082P06LogY) * q11EdgeS001G001082P06LogP6) / ((1 : Rat) - (q11EdgeS001G001082P06LogY ^ 2))))) = N3.frac (-345423267980412099305958521733021542447165155647057820833472415654345733042764445407143352164114477376770180108726103501487260455578978231607027390961504809259) (28600502533585755930120786950949927739340648287151441797066733471004881051881458307818974960985208281639975078601019412141664744430388704941204800798720000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G001082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (28600502533585755930120786950949927739340648287151441797066733471004881051881458307818974960985208281639975078601019412141664744430388704941204800798720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1396508912772741988775429050339351940397492592146066493997399095263910207611399331436473386766855873126951908134815400983479723849140073483457265664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-345423267980412099305958521733021542447165155647057820833472415654345733042764445407143352164114477376770180108726103501487260455578978231607027390961504809259 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 28600502533585755930120786950949927739340648287151441797066733471004881051881458307818974960985208281639975078601019412141664744430388704941204800798720000000000) * (1396508912772741988775429050339351940397492592146066493997399095263910207611399331436473386766855873126951908134815400983479723849140073483457265664000000000000000000000 : Int) = (951119845008404646116987819897170208530945974318490474729094301961938375523613310227450912827650089341174915786959744762362408587649100139638446137256730946110650348513 : Int) * 28600502533585755930120786950949927739340648287151441797066733471004881051881458307818974960985208281639975078601019412141664744430388704941204800798720000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082P06LogY) * q11EdgeS001G001082P06LogP6) / ((1 : Rat) - (q11EdgeS001G001082P06LogY ^ 2))))) + ((q11EdgeS001G001082P06LogK : Rat) * L2.lo)) = N3.frac (951119845008404646116987819897170208530945974318490474729094301961938375523613310227450912827650089341174915786959744762362408587649100139638446137256730946110650348513) (1396508912772741988775429050339351940397492592146066493997399095263910207611399331436473386766855873126951908134815400983479723849140073483457265664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (19954367535697054318000812944653380297908653954787793522507886769744106000992667266534041304981859879617700520092927780317136496435546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13000228424357161786418539523159058063336658312341564453212151577729491387218844685372261345902367400745443217545917914609847611104722138609638545817600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (143002512667928779650603934754749638696703241435757208985333667355024405259407291539094874804926041408199875393005097060708323722151943524706024003993600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-240999361342290166455591773232102412295571195880498711884852761600926395055526233439039919345720880635904931071200929148310316519583352 : Int) * 13000228424357161786418539523159058063336658312341564453212151577729491387218844685372261345902367400745443217545917914609847611104722138609638545817600000000000 + (369191134707163487951262263002081154161122916924947862514122069528850359018664185448598313980524129264975559832459450607723454235877 : Int) * 19954367535697054318000812944653380297908653954787793522507886769744106000992667266534041304981859879617700520092927780317136496435546875) * (143002512667928779650603934754749638696703241435757208985333667355024405259407291539094874804926041408199875393005097060708323722151943524706024003993600000000000 : Int) = (-1727116339902060496529792600542902748678229043307519318121576686727024492864969251725031231185864488473238820674467609935905458448432574843927223584891530857001 : Int) * 19954367535697054318000812944653380297908653954787793522507886769744106000992667266534041304981859879617700520092927780317136496435546875 * 13000228424357161786418539523159058063336658312341564453212151577729491387218844685372261345902367400745443217545917914609847611104722138609638545817600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P06LogY) * q11EdgeS001G001082P06LogP6) / ((1 : Rat) - (q11EdgeS001G001082P06LogY ^ 2))))) = N3.frac (-1727116339902060496529792600542902748678229043307519318121576686727024492864969251725031231185864488473238820674467609935905458448432574843927223584891530857001) (143002512667928779650603934754749638696703241435757208985333667355024405259407291539094874804926041408199875393005097060708323722151943524706024003993600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (143002512667928779650603934754749638696703241435757208985333667355024405259407291539094874804926041408199875393005097060708323722151943524706024003993600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1086312118379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (143002512667928779650603934754749638696703241435757208985333667355024405259407291539094874804926041408199875393005097060708323722151943524706024003993600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1727116339902060496529792600542902748678229043307519318121576686727024492864969251725031231185864488473238820674467609935905458448432574843927223584891530857001 : Int) * 1086312118379 + (1 : Int) * 143002512667928779650603934754749638696703241435757208985333667355024405259407291539094874804926041408199875393005097060708323722151943524706024003993600000000000) * (143002512667928779650603934754749638696703241435757208985333667355024405259407291539094874804926041408199875393005097060708323722151943524706024003993600000000000 : Int) = (-1727116339770420141747303572662942568405026263502793446611261726139496280008973832748231206437463711243501476588125178115328717537299943147709068986491530857001 : Int) * 143002512667928779650603934754749638696703241435757208985333667355024405259407291539094874804926041408199875393005097060708323722151943524706024003993600000000000 * 1086312118379 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P06LogY) * q11EdgeS001G001082P06LogP6) / ((1 : Rat) - (q11EdgeS001G001082P06LogY ^ 2))))) + ((q11EdgeS001G001082P06LogUp - q11EdgeS001G001082P06LogDown) / q11EdgeS001G001082P06LogDown)) = N3.frac (-1727116339770420141747303572662942568405026263502793446611261726139496280008973832748231206437463711243501476588125178115328717537299943147709068986491530857001) (143002512667928779650603934754749638696703241435757208985333667355024405259407291539094874804926041408199875393005097060708323722151943524706024003993600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G001082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (143002512667928779650603934754749638696703241435757208985333667355024405259407291539094874804926041408199875393005097060708323722151943524706024003993600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1396508912772741988775429050339351940397492592146066493997399095263910207611399331436473386766855873126951908134815400983479723849140073483457265664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1727116339770420141747303572662942568405026263502793446611261726139496280008973832748231206437463711243501476588125178115328717537299943147709068986491530857001 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 143002512667928779650603934754749638696703241435757208985333667355024405259407291539094874804926041408199875393005097060708323722151943524706024003993600000000000) * (1396508912772741988775429050339351940397492592146066493997399095263910207611399331436473386766855873126951908134815400983479723849140073483457265664000000000000000000000 : Int) = (951119845009690196458057073302151594502444054879889354575313087055375773904376806923178549152284034333161676517042082465490411128016288079785266368608956890583306832927 : Int) * 143002512667928779650603934754749638696703241435757208985333667355024405259407291539094874804926041408199875393005097060708323722151943524706024003993600000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P06LogY) * q11EdgeS001G001082P06LogP6) / ((1 : Rat) - (q11EdgeS001G001082P06LogY ^ 2))))) + ((q11EdgeS001G001082P06LogUp - q11EdgeS001G001082P06LogDown) / q11EdgeS001G001082P06LogDown)) + ((q11EdgeS001G001082P06LogK : Rat) * L2.hi)) = N3.frac (951119845009690196458057073302151594502444054879889354575313087055375773904376806923178549152284034333161676517042082465490411128016288079785266368608956890583306832927) (1396508912772741988775429050339351940397492592146066493997399095263910207611399331436473386766855873126951908134815400983479723849140073483457265664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1396508912772741988775429050339351940397492592146066493997399095263910207611399331436473386766855873126951908134815400983479723849140073483457265664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (748844006243 : Int) * 1396508912772741988775429050339351940397492592146066493997399095263910207611399331436473386766855873126951908134815400983479723849140073483457265664000000000000000000000 ≤ (951119845008404646116987819897170208530945974318490474729094301961938375523613310227450912827650089341174915786959744762362408587649100139638446137256730946110650348513 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 451476570194887883777911194399663317462483725656018456807206427027079985183718964323855631106668450391362378125143499488698085807945406370322221418593700903510331097088 rfl
  have hInt115 : (951119845008404646116987819897170208530945974318490474729094301961938375523613310227450912827650089341174915786959744762362408587649100139638446137256730946110650348513 : Int) * 1099511627776 < ((748844006243 : Int)+1) * 1396508912772741988775429050339351940397492592146066493997399095263910207611399331436473386766855873126951908134815400983479723849140073483457265664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 945032342577854104997517855939688622935008866490048037190192668236830222427680367112617755660187422735589530009671901494781638041194667113135044245406299096489668902911 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082P06LogY) * q11EdgeS001G001082P06LogP6) / ((1 : Rat) - (q11EdgeS001G001082P06LogY ^ 2))))) + ((q11EdgeS001G001082P06LogK : Rat) * L2.lo))) = N3.frac (748844006243) 1099511627776 := root129_rdn_cert (748844006243 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1396508912772741988775429050339351940397492592146066493997399095263910207611399331436473386766855873126951908134815400983479723849140073483457265664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((748844006245 : Int)-1) * 1396508912772741988775429050339351940397492592146066493997399095263910207611399331436473386766855873126951908134815400983479723849140073483457265664000000000000000000000 < (951119845009690196458057073302151594502444054879889354575313087055375773904376806923178549152284034333161676517042082465490411128016288079785266368608956890583306832927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468445205519192690658596380562697076388257424849008919524285480551028675173410432934597069823619143838675768463935218551808322769352105891399813562663222004429044580351 rfl
  have hInt119 : (951119845009690196458057073302151594502444054879889354575313087055375773904376806923178549152284034333161676517042082465490411128016288079785266368608956890583306832927 : Int) * 1099511627776 ≤ (748844006245 : Int) * 1396508912772741988775429050339351940397492592146066493997399095263910207611399331436473386766855873126951908134815400983479723849140073483457265664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 928063707253549298116832669776654864009235167297057574473113614712881532437988898501876316943236729288276139670880182431671401079787967592057452101336777995570955419648 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P06LogY) * q11EdgeS001G001082P06LogP6) / ((1 : Rat) - (q11EdgeS001G001082P06LogY ^ 2))))) + ((q11EdgeS001G001082P06LogUp - q11EdgeS001G001082P06LogDown) / q11EdgeS001G001082P06LogDown)) + ((q11EdgeS001G001082P06LogK : Rat) * L2.hi))) = N3.frac (748844006245) 1099511627776 := root129_rup_cert (748844006245 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G001082P06LogPositive.lo = N3.frac (748844006243) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G001082P06LogPositive.hi = N3.frac (748844006245) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (748844006243 : Int) * 1099511627776 = (748844006243 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082P06LogY) * q11EdgeS001G001082P06LogP6) / ((1 : Rat) - (q11EdgeS001G001082P06LogY ^ 2))))) + ((q11EdgeS001G001082P06LogK : Rat) * L2.lo))) = q11EdgeS001G001082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (748844006245 : Int) * 1099511627776 = (748844006245 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G001082P06LogY * q11EdgeS001G001082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P06LogY) * q11EdgeS001G001082P06LogP6) / ((1 : Rat) - (q11EdgeS001G001082P06LogY ^ 2))))) + ((q11EdgeS001G001082P06LogUp - q11EdgeS001G001082P06LogDown) / q11EdgeS001G001082P06LogDown)) + ((q11EdgeS001G001082P06LogK : Rat) * L2.hi))) = q11EdgeS001G001082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G001082P06LogValue : QI := ⟨((748844006243 : Rat) / 1099511627776), ((748844006245 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G001082P06LogValue_exact : logI q11EdgeS001G001082P06LogArgument = q11EdgeS001G001082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G001082P06LogArgument q11EdgeS001G001082P06LogK q11EdgeS001G001082P06LogPositive q11EdgeS001G001082P06LogValue q11EdgeS001G001082P06LogK_exact q11EdgeS001G001082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P06LogArgument = N3.frac (79199957576046189506697811442804484622081) (40081148318636128665559733340702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40081148318636128665559733340702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40081148318636128665559733340702024999999 rfl
  have hInt7 : (0 : Int) * 40081148318636128665559733340702025000000 < (79199957576046189506697811442804484622081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79199957576046189506697811442804484622080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G001082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082P06LogPositive.lo = N3.frac (748844006243) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G001082P06LogPositive.hi = N3.frac (748844006245) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G001082P06LogValue.lo = N3.frac (748844006243) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G001082P06LogValue.hi = N3.frac (748844006245) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (748844006243 : Int) * 1099511627776 = (748844006243 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G001082P06LogPositive.lo = q11EdgeS001G001082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (748844006245 : Int) * 1099511627776 = (748844006245 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G001082P06LogPositive.hi = q11EdgeS001G001082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G001082P06AtanMagnitude : Rat := ((281046776235557979009 : Rat) / 14583111590000000000)
def q11EdgeS001G001082P06AtanReduced : Rat := ((14583111590000000000 : Rat) / 281046776235557979009)
def q11EdgeS001G001082P06AtanRatio : Rat := ((14583111590000000000 : Rat) / 281046776235557979009)
def q11EdgeS001G001082P06AtanDown : Rat := ((57052071463 : Rat) / 1099511627776)
def q11EdgeS001G001082P06AtanUp : Rat := ((7131508933 : Rat) / 137438953472)
def q11EdgeS001G001082P06AtanIndex : Nat := 0
theorem q11EdgeS001G001082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G001082P06AtanArgument = q11EdgeS001G001082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G001082P06AtanArgument = N3.frac (281046776235557979009) (14583111590000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt5 : (0 : Int) * 14583111590000000000 ≤ (281046776235557979009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 281046776235557979009 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G001082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G001082P06AtanMagnitude = N3.frac (281046776235557979009) (14583111590000000000) := rfl
  have hInt8 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (281046776235557979009 : Int) * 14583111590000000000 = (281046776235557979009 : Int) * 14583111590000000000 := rfl
  have hBridge11 : q11EdgeS001G001082P06AtanArgument = q11EdgeS001G001082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G001082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G001082P06AtanMagnitude = q11EdgeS001G001082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G001082P06AtanMagnitude = N3.frac (281046776235557979009) (14583111590000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt5 : (1 : Int) * 14583111590000000000 < (281046776235557979009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 266463664645557979008 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G001082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (281046776235557979009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (281046776235557979009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 14583111590000000000 * (281046776235557979009 : Int) = (14583111590000000000 : Int) * 1 * (281046776235557979009 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G001082P06AtanMagnitude) = N3.frac (14583111590000000000) (281046776235557979009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G001082P06AtanReduced = N3.frac (14583111590000000000) (281046776235557979009) := rfl
  have hInt14 : (281046776235557979009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (281046776235557979009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14583111590000000000 : Int) * 281046776235557979009 = (14583111590000000000 : Int) * 281046776235557979009 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G001082P06AtanMagnitude) = q11EdgeS001G001082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G001082P06AtanIndex_exact : atIdx q11EdgeS001G001082P06AtanReduced = q11EdgeS001G001082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G001082P06AtanReduced = N3.frac (14583111590000000000) (281046776235557979009) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (281046776235557979009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281046776235557979008 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (14583111590000000000 : Int) * 8 < (1 : Int) * 281046776235557979009 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164381883515557979008 rfl
  have hBridge13 : q11EdgeS001G001082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G001082P06AtanIndex]
theorem q11EdgeS001G001082P06AtanRatio_exact : (q11EdgeS001G001082P06AtanReduced - (q11EdgeS001G001082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G001082P06AtanReduced * ((q11EdgeS001G001082P06AtanIndex : Rat) / 4)) = q11EdgeS001G001082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G001082P06AtanReduced = N3.frac (14583111590000000000) (281046776235557979009) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G001082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G001082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G001082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G001082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (281046776235557979009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (281046776235557979009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14583111590000000000 : Int) * 1 - (0 : Int) * 281046776235557979009) * (281046776235557979009 : Int) = (14583111590000000000 : Int) * 281046776235557979009 * 1 := rfl
  have hBridge16 : (q11EdgeS001G001082P06AtanReduced - ((q11EdgeS001G001082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (14583111590000000000) (281046776235557979009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (281046776235557979009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14583111590000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 281046776235557979009 * 1 := rfl
  have hBridge22 : (q11EdgeS001G001082P06AtanReduced * ((q11EdgeS001G001082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G001082P06AtanReduced * ((q11EdgeS001G001082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (281046776235557979009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (281046776235557979009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (14583111590000000000 : Int) * 1 * (281046776235557979009 : Int) = (14583111590000000000 : Int) * 281046776235557979009 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082P06AtanReduced - ((q11EdgeS001G001082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082P06AtanReduced * ((q11EdgeS001G001082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14583111590000000000) (281046776235557979009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G001082P06AtanRatio = N3.frac (14583111590000000000) (281046776235557979009) := rfl
  have hInt35 : (281046776235557979009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (281046776235557979009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (14583111590000000000 : Int) * 281046776235557979009 = (14583111590000000000 : Int) * 281046776235557979009 := rfl
  have hBridge38 : ((q11EdgeS001G001082P06AtanReduced - ((q11EdgeS001G001082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082P06AtanReduced * ((q11EdgeS001G001082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G001082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G001082P06AtanDown_exact : rdn q11EdgeS001G001082P06AtanRatio = q11EdgeS001G001082P06AtanDown := by
  have hBridge1 : q11EdgeS001G001082P06AtanRatio = N3.frac (14583111590000000000) (281046776235557979009) := rfl
  have hInt2 : 0 < (281046776235557979009 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (57052071463 : Int) * 281046776235557979009 ≤ (14583111590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123127583738678079833 rfl
  have hInt4 : (14583111590000000000 : Int) * 1099511627776 < ((57052071463 : Int)+1) * 281046776235557979009 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157919192496879899175 rfl
  have hBridge5 : (rdn q11EdgeS001G001082P06AtanRatio) = N3.frac (57052071463) 1099511627776 := root129_rdn_cert (57052071463 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082P06AtanDown = N3.frac (57052071463) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57052071463 : Int) * 1099511627776 = (57052071463 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G001082P06AtanRatio) = q11EdgeS001G001082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G001082P06AtanUp_exact : rup q11EdgeS001G001082P06AtanRatio = q11EdgeS001G001082P06AtanUp := by
  have hBridge1 : q11EdgeS001G001082P06AtanRatio = N3.frac (14583111590000000000) (281046776235557979009) := rfl
  have hInt2 : 0 < (281046776235557979009 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((57052071464 : Int)-1) * 281046776235557979009 < (14583111590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123127583738678079832 rfl
  have hInt4 : (14583111590000000000 : Int) * 1099511627776 ≤ (57052071464 : Int) * 281046776235557979009 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157919192496879899176 rfl
  have hBridge5 : (rup q11EdgeS001G001082P06AtanRatio) = N3.frac (57052071464) 1099511627776 := root129_rup_cert (57052071464 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082P06AtanUp = N3.frac (7131508933) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57052071464 : Int) * 137438953472 = (7131508933 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G001082P06AtanRatio) = q11EdgeS001G001082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G001082P06AtanH0 : Rat := ((8939478629181248533089492975466067241937916979689946342806606474366713278531249102203425432098200904301334235834386370018613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G001082P06AtanH1 : Rat := ((2463087246522305064845654961019050016918526196106987284273616238718360588408992265220945745222159483 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G001082P06AtanH2 : Rat := ((1222075172411158510553955407276577688242793657225216205114176085048479629013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G001082P06AtanH3 : Rat := ((144386336125981992717197869073023586402102344074079 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G001082P06AtanH4 : Rat := ((13268889566036947591124615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G001082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082P06AtanP1 : Rat := ((3254938858219258960369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G001082P06AtanP2 : Rat := ((10594626970745693184187554728906094712616161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G001082P06AtanP3 : Rat := ((34484863015417952876460891511367315992890925237000205289007923409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G001082P06AtanP4 : Rat := ((112246120649252063141633348063382873701294819159771998811448180117749379392060918377921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G001082P06AtanP5 : Rat := ((365354259785617696675380292862006834439008840202170322449849967285120702116538284861059622370076324303612849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G001082P06AtanP6 : Rat := ((1189205777192140985608132808155498347967736875077626542117934731464187743506327534387687618126989788814225922640177483182410181281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G001082P06AtanH6_exact : hsum (-q11EdgeS001G001082P06AtanDown ^ 2) 6 0 = q11EdgeS001G001082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G001082P06AtanDown = N3.frac (57052071463) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57052071463 : Int) * (57052071463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3254938858219258960369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanDown) = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P06AtanDown ^ 2) = (q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanDown) := pow_two q11EdgeS001G001082P06AtanDown
  have hBridge8 : (q11EdgeS001G001082P06AtanDown ^ 2) = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P06AtanDown ^ 2)) = N3.frac (-3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G001082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G001082P06AtanH5_exact : hsum (-q11EdgeS001G001082P06AtanDown ^ 2) 5 1 = q11EdgeS001G001082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G001082P06AtanDown = N3.frac (57052071463) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57052071463 : Int) * (57052071463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3254938858219258960369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanDown) = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P06AtanDown ^ 2) = (q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanDown) := pow_two q11EdgeS001G001082P06AtanDown
  have hBridge8 : (q11EdgeS001G001082P06AtanDown ^ 2) = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P06AtanDown ^ 2)) = N3.frac (-3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3254938858219258960369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P06AtanDown ^ 2)) * q11EdgeS001G001082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082P06AtanDown ^ 2)) * q11EdgeS001G001082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082P06AtanDown ^ 2)) * q11EdgeS001G001082P06AtanH6)) = q11EdgeS001G001082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P06AtanDown ^ 2) 5 0 q11EdgeS001G001082P06AtanH6 q11EdgeS001G001082P06AtanH5 q11EdgeS001G001082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5cadaa6fec0c520f : q11EdgeS001G001082P06AtanH4 = N3.frac (13268889566036947591124615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G001082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P06AtanH4_exact : hsum (-q11EdgeS001G001082P06AtanDown ^ 2) 4 2 = q11EdgeS001G001082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G001082P06AtanDown = N3.frac (57052071463) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57052071463 : Int) * (57052071463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3254938858219258960369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanDown) = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P06AtanDown ^ 2) = (q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanDown) := pow_two q11EdgeS001G001082P06AtanDown
  have hBridge8 : (q11EdgeS001G001082P06AtanDown ^ 2) = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P06AtanDown ^ 2)) = N3.frac (-3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P06AtanH4 = N3.frac (13268889566036947591124615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5cadaa6fec0c520f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3254938858219258960369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3254938858219258960369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P06AtanDown ^ 2)) * q11EdgeS001G001082P06AtanH5) = N3.frac (-3254938858219258960369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3254938858219258960369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13268889566036947591124615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082P06AtanDown ^ 2)) * q11EdgeS001G001082P06AtanH5)) = N3.frac (13268889566036947591124615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13268889566036947591124615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13268889566036947591124615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082P06AtanDown ^ 2)) * q11EdgeS001G001082P06AtanH5)) = q11EdgeS001G001082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P06AtanDown ^ 2) 4 1 q11EdgeS001G001082P06AtanH5 q11EdgeS001G001082P06AtanH4 q11EdgeS001G001082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_56b172e27596170a : q11EdgeS001G001082P06AtanH3 = N3.frac (144386336125981992717197869073023586402102344074079) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G001082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P06AtanH3_exact : hsum (-q11EdgeS001G001082P06AtanDown ^ 2) 3 3 = q11EdgeS001G001082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G001082P06AtanDown = N3.frac (57052071463) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57052071463 : Int) * (57052071463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3254938858219258960369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanDown) = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P06AtanDown ^ 2) = (q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanDown) := pow_two q11EdgeS001G001082P06AtanDown
  have hBridge8 : (q11EdgeS001G001082P06AtanDown ^ 2) = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P06AtanDown ^ 2)) = N3.frac (-3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P06AtanH3 = N3.frac (144386336125981992717197869073023586402102344074079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_56b172e27596170a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P06AtanH4 = N3.frac (13268889566036947591124615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5cadaa6fec0c520f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3254938858219258960369 : Int) * (13268889566036947591124615 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-43189424253913740709561337984061791976425382935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P06AtanDown ^ 2)) * q11EdgeS001G001082P06AtanH4) = N3.frac (-43189424253913740709561337984061791976425382935) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-43189424253913740709561337984061791976425382935 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144386336125981992717197869073023586402102344074079 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082P06AtanDown ^ 2)) * q11EdgeS001G001082P06AtanH4)) = N3.frac (144386336125981992717197869073023586402102344074079) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144386336125981992717197869073023586402102344074079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144386336125981992717197869073023586402102344074079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082P06AtanDown ^ 2)) * q11EdgeS001G001082P06AtanH4)) = q11EdgeS001G001082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P06AtanDown ^ 2) 3 2 q11EdgeS001G001082P06AtanH4 q11EdgeS001G001082P06AtanH3 q11EdgeS001G001082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7aace9bfe3dabe41 : q11EdgeS001G001082P06AtanH2 = N3.frac (1222075172411158510553955407276577688242793657225216205114176085048479629013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G001082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P06AtanH2_exact : hsum (-q11EdgeS001G001082P06AtanDown ^ 2) 2 4 = q11EdgeS001G001082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G001082P06AtanDown = N3.frac (57052071463) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57052071463 : Int) * (57052071463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3254938858219258960369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanDown) = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P06AtanDown ^ 2) = (q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanDown) := pow_two q11EdgeS001G001082P06AtanDown
  have hBridge8 : (q11EdgeS001G001082P06AtanDown ^ 2) = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P06AtanDown ^ 2)) = N3.frac (-3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P06AtanH2 = N3.frac (1222075172411158510553955407276577688242793657225216205114176085048479629013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7aace9bfe3dabe41
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P06AtanH3 = N3.frac (144386336125981992717197869073023586402102344074079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_56b172e27596170a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3254938858219258960369 : Int) * (144386336125981992717197869073023586402102344074079 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-469968696052365969453952147652968645130536661917546572819402489461175151 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P06AtanDown ^ 2)) * q11EdgeS001G001082P06AtanH3) = N3.frac (-469968696052365969453952147652968645130536661917546572819402489461175151) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-469968696052365969453952147652968645130536661917546572819402489461175151 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222075172411158510553955407276577688242793657225216205114176085048479629013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082P06AtanDown ^ 2)) * q11EdgeS001G001082P06AtanH3)) = N3.frac (1222075172411158510553955407276577688242793657225216205114176085048479629013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222075172411158510553955407276577688242793657225216205114176085048479629013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222075172411158510553955407276577688242793657225216205114176085048479629013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082P06AtanDown ^ 2)) * q11EdgeS001G001082P06AtanH3)) = q11EdgeS001G001082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P06AtanDown ^ 2) 2 3 q11EdgeS001G001082P06AtanH3 q11EdgeS001G001082P06AtanH2 q11EdgeS001G001082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_826a29d0ad4d24d9 : q11EdgeS001G001082P06AtanH1 = N3.frac (2463087246522305064845654961019050016918526196106987284273616238718360588408992265220945745222159483) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G001082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P06AtanH1_exact : hsum (-q11EdgeS001G001082P06AtanDown ^ 2) 1 5 = q11EdgeS001G001082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G001082P06AtanDown = N3.frac (57052071463) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57052071463 : Int) * (57052071463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3254938858219258960369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanDown) = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P06AtanDown ^ 2) = (q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanDown) := pow_two q11EdgeS001G001082P06AtanDown
  have hBridge8 : (q11EdgeS001G001082P06AtanDown ^ 2) = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P06AtanDown ^ 2)) = N3.frac (-3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P06AtanH1 = N3.frac (2463087246522305064845654961019050016918526196106987284273616238718360588408992265220945745222159483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_826a29d0ad4d24d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P06AtanH2 = N3.frac (1222075172411158510553955407276577688242793657225216205114176085048479629013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7aace9bfe3dabe41
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3254938858219258960369 : Int) * (1222075172411158510553955407276577688242793657225216205114176085048479629013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3977779966346080320595109606782675447597527214946665015216818316303194867647570055575465189585797 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P06AtanDown ^ 2)) * q11EdgeS001G001082P06AtanH2) = N3.frac (-3977779966346080320595109606782675447597527214946665015216818316303194867647570055575465189585797) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3977779966346080320595109606782675447597527214946665015216818316303194867647570055575465189585797 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463087246522305064845654961019050016918526196106987284273616238718360588408992265220945745222159483 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082P06AtanDown ^ 2)) * q11EdgeS001G001082P06AtanH2)) = N3.frac (2463087246522305064845654961019050016918526196106987284273616238718360588408992265220945745222159483) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463087246522305064845654961019050016918526196106987284273616238718360588408992265220945745222159483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463087246522305064845654961019050016918526196106987284273616238718360588408992265220945745222159483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082P06AtanDown ^ 2)) * q11EdgeS001G001082P06AtanH2)) = q11EdgeS001G001082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P06AtanDown ^ 2) 1 4 q11EdgeS001G001082P06AtanH2 q11EdgeS001G001082P06AtanH1 q11EdgeS001G001082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_01827ff32585cbf9 : q11EdgeS001G001082P06AtanH0 = N3.frac (8939478629181248533089492975466067241937916979689946342806606474366713278531249102203425432098200904301334235834386370018613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G001082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P06AtanH0_exact : hsum (-q11EdgeS001G001082P06AtanDown ^ 2) 0 6 = q11EdgeS001G001082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G001082P06AtanDown = N3.frac (57052071463) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57052071463 : Int) * (57052071463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3254938858219258960369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanDown) = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P06AtanDown ^ 2) = (q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanDown) := pow_two q11EdgeS001G001082P06AtanDown
  have hBridge8 : (q11EdgeS001G001082P06AtanDown ^ 2) = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P06AtanDown ^ 2)) = N3.frac (-3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P06AtanH0 = N3.frac (8939478629181248533089492975466067241937916979689946342806606474366713278531249102203425432098200904301334235834386370018613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_01827ff32585cbf9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P06AtanH1 = N3.frac (2463087246522305064845654961019050016918526196106987284273616238718360588408992265220945745222159483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_826a29d0ad4d24d9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3254938858219258960369 : Int) * (2463087246522305064845654961019050016918526196106987284273616238718360588408992265220945745222159483 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-8017198389889730068266955524368902614513592463313129151628196046630731757105637188295717017476681624070255051183694529227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P06AtanDown ^ 2)) * q11EdgeS001G001082P06AtanH1) = N3.frac (-8017198389889730068266955524368902614513592463313129151628196046630731757105637188295717017476681624070255051183694529227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-8017198389889730068266955524368902614513592463313129151628196046630731757105637188295717017476681624070255051183694529227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8939478629181248533089492975466067241937916979689946342806606474366713278531249102203425432098200904301334235834386370018613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082P06AtanDown ^ 2)) * q11EdgeS001G001082P06AtanH1)) = N3.frac (8939478629181248533089492975466067241937916979689946342806606474366713278531249102203425432098200904301334235834386370018613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8939478629181248533089492975466067241937916979689946342806606474366713278531249102203425432098200904301334235834386370018613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8939478629181248533089492975466067241937916979689946342806606474366713278531249102203425432098200904301334235834386370018613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082P06AtanDown ^ 2)) * q11EdgeS001G001082P06AtanH1)) = q11EdgeS001G001082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P06AtanDown ^ 2) 0 5 q11EdgeS001G001082P06AtanH1 q11EdgeS001G001082P06AtanH0 q11EdgeS001G001082P06AtanH1_exact hBridge33
theorem q11EdgeS001G001082P06AtanP0_exact : (q11EdgeS001G001082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G001082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G001082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ea461f5235e88608 : q11EdgeS001G001082P06AtanP1 = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G001082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P06AtanP1_exact : (q11EdgeS001G001082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G001082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G001082P06AtanP1 = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ea461f5235e88608
  have hBridge2 : q11EdgeS001G001082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082P06AtanDown = N3.frac (57052071463) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57052071463 : Int) * (57052071463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3254938858219258960369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanDown) = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P06AtanDown ^ 2) = (q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanDown) := pow_two q11EdgeS001G001082P06AtanDown
  have hBridge10 : (q11EdgeS001G001082P06AtanDown ^ 2) = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3254938858219258960369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3254938858219258960369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P06AtanP0 * (q11EdgeS001G001082P06AtanDown ^ 2)) = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3254938858219258960369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3254938858219258960369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P06AtanP0 * (q11EdgeS001G001082P06AtanDown ^ 2)) = q11EdgeS001G001082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P06AtanDown ^ 2) 0 q11EdgeS001G001082P06AtanP0 q11EdgeS001G001082P06AtanP1 q11EdgeS001G001082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f6b3af03b81d62de : q11EdgeS001G001082P06AtanP2 = N3.frac (10594626970745693184187554728906094712616161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G001082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P06AtanP2_exact : (q11EdgeS001G001082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G001082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G001082P06AtanP2 = N3.frac (10594626970745693184187554728906094712616161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f6b3af03b81d62de
  have hBridge2 : q11EdgeS001G001082P06AtanP1 = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ea461f5235e88608
  have hBridge3 : q11EdgeS001G001082P06AtanDown = N3.frac (57052071463) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57052071463 : Int) * (57052071463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3254938858219258960369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanDown) = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P06AtanDown ^ 2) = (q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanDown) := pow_two q11EdgeS001G001082P06AtanDown
  have hBridge10 : (q11EdgeS001G001082P06AtanDown ^ 2) = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3254938858219258960369 : Int) * (3254938858219258960369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (10594626970745693184187554728906094712616161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P06AtanP1 * (q11EdgeS001G001082P06AtanDown ^ 2)) = N3.frac (10594626970745693184187554728906094712616161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10594626970745693184187554728906094712616161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (10594626970745693184187554728906094712616161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P06AtanP1 * (q11EdgeS001G001082P06AtanDown ^ 2)) = q11EdgeS001G001082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P06AtanDown ^ 2) 1 q11EdgeS001G001082P06AtanP1 q11EdgeS001G001082P06AtanP2 q11EdgeS001G001082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a7b72c79a41ff716 : q11EdgeS001G001082P06AtanP3 = N3.frac (34484863015417952876460891511367315992890925237000205289007923409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G001082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P06AtanP3_exact : (q11EdgeS001G001082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G001082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G001082P06AtanP3 = N3.frac (34484863015417952876460891511367315992890925237000205289007923409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a7b72c79a41ff716
  have hBridge2 : q11EdgeS001G001082P06AtanP2 = N3.frac (10594626970745693184187554728906094712616161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f6b3af03b81d62de
  have hBridge3 : q11EdgeS001G001082P06AtanDown = N3.frac (57052071463) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57052071463 : Int) * (57052071463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3254938858219258960369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanDown) = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P06AtanDown ^ 2) = (q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanDown) := pow_two q11EdgeS001G001082P06AtanDown
  have hBridge10 : (q11EdgeS001G001082P06AtanDown ^ 2) = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10594626970745693184187554728906094712616161 : Int) * (3254938858219258960369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (34484863015417952876460891511367315992890925237000205289007923409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P06AtanP2 * (q11EdgeS001G001082P06AtanDown ^ 2)) = N3.frac (34484863015417952876460891511367315992890925237000205289007923409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34484863015417952876460891511367315992890925237000205289007923409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (34484863015417952876460891511367315992890925237000205289007923409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P06AtanP2 * (q11EdgeS001G001082P06AtanDown ^ 2)) = q11EdgeS001G001082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P06AtanDown ^ 2) 2 q11EdgeS001G001082P06AtanP2 q11EdgeS001G001082P06AtanP3 q11EdgeS001G001082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_694b55fc4abd65be : q11EdgeS001G001082P06AtanP4 = N3.frac (112246120649252063141633348063382873701294819159771998811448180117749379392060918377921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G001082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P06AtanP4_exact : (q11EdgeS001G001082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G001082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G001082P06AtanP4 = N3.frac (112246120649252063141633348063382873701294819159771998811448180117749379392060918377921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_694b55fc4abd65be
  have hBridge2 : q11EdgeS001G001082P06AtanP3 = N3.frac (34484863015417952876460891511367315992890925237000205289007923409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a7b72c79a41ff716
  have hBridge3 : q11EdgeS001G001082P06AtanDown = N3.frac (57052071463) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57052071463 : Int) * (57052071463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3254938858219258960369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanDown) = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P06AtanDown ^ 2) = (q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanDown) := pow_two q11EdgeS001G001082P06AtanDown
  have hBridge10 : (q11EdgeS001G001082P06AtanDown ^ 2) = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34484863015417952876460891511367315992890925237000205289007923409 : Int) * (3254938858219258960369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (112246120649252063141633348063382873701294819159771998811448180117749379392060918377921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P06AtanP3 * (q11EdgeS001G001082P06AtanDown ^ 2)) = N3.frac (112246120649252063141633348063382873701294819159771998811448180117749379392060918377921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112246120649252063141633348063382873701294819159771998811448180117749379392060918377921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (112246120649252063141633348063382873701294819159771998811448180117749379392060918377921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P06AtanP3 * (q11EdgeS001G001082P06AtanDown ^ 2)) = q11EdgeS001G001082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P06AtanDown ^ 2) 3 q11EdgeS001G001082P06AtanP3 q11EdgeS001G001082P06AtanP4 q11EdgeS001G001082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4a4c9ab26a9fdabd : q11EdgeS001G001082P06AtanP5 = N3.frac (365354259785617696675380292862006834439008840202170322449849967285120702116538284861059622370076324303612849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G001082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P06AtanP5_exact : (q11EdgeS001G001082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G001082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G001082P06AtanP5 = N3.frac (365354259785617696675380292862006834439008840202170322449849967285120702116538284861059622370076324303612849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4a4c9ab26a9fdabd
  have hBridge2 : q11EdgeS001G001082P06AtanP4 = N3.frac (112246120649252063141633348063382873701294819159771998811448180117749379392060918377921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_694b55fc4abd65be
  have hBridge3 : q11EdgeS001G001082P06AtanDown = N3.frac (57052071463) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57052071463 : Int) * (57052071463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3254938858219258960369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanDown) = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P06AtanDown ^ 2) = (q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanDown) := pow_two q11EdgeS001G001082P06AtanDown
  have hBridge10 : (q11EdgeS001G001082P06AtanDown ^ 2) = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (112246120649252063141633348063382873701294819159771998811448180117749379392060918377921 : Int) * (3254938858219258960369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (365354259785617696675380292862006834439008840202170322449849967285120702116538284861059622370076324303612849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P06AtanP4 * (q11EdgeS001G001082P06AtanDown ^ 2)) = N3.frac (365354259785617696675380292862006834439008840202170322449849967285120702116538284861059622370076324303612849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (365354259785617696675380292862006834439008840202170322449849967285120702116538284861059622370076324303612849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (365354259785617696675380292862006834439008840202170322449849967285120702116538284861059622370076324303612849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P06AtanP4 * (q11EdgeS001G001082P06AtanDown ^ 2)) = q11EdgeS001G001082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P06AtanDown ^ 2) 4 q11EdgeS001G001082P06AtanP4 q11EdgeS001G001082P06AtanP5 q11EdgeS001G001082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d0ec62096694db59 : q11EdgeS001G001082P06AtanP6 = N3.frac (1189205777192140985608132808155498347967736875077626542117934731464187743506327534387687618126989788814225922640177483182410181281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G001082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P06AtanP6_exact : (q11EdgeS001G001082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G001082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G001082P06AtanP6 = N3.frac (1189205777192140985608132808155498347967736875077626542117934731464187743506327534387687618126989788814225922640177483182410181281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d0ec62096694db59
  have hBridge2 : q11EdgeS001G001082P06AtanP5 = N3.frac (365354259785617696675380292862006834439008840202170322449849967285120702116538284861059622370076324303612849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4a4c9ab26a9fdabd
  have hBridge3 : q11EdgeS001G001082P06AtanDown = N3.frac (57052071463) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57052071463 : Int) * (57052071463 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3254938858219258960369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanDown) = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P06AtanDown ^ 2) = (q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanDown) := pow_two q11EdgeS001G001082P06AtanDown
  have hBridge10 : (q11EdgeS001G001082P06AtanDown ^ 2) = N3.frac (3254938858219258960369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (365354259785617696675380292862006834439008840202170322449849967285120702116538284861059622370076324303612849 : Int) * (3254938858219258960369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1189205777192140985608132808155498347967736875077626542117934731464187743506327534387687618126989788814225922640177483182410181281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P06AtanP5 * (q11EdgeS001G001082P06AtanDown ^ 2)) = N3.frac (1189205777192140985608132808155498347967736875077626542117934731464187743506327534387687618126989788814225922640177483182410181281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1189205777192140985608132808155498347967736875077626542117934731464187743506327534387687618126989788814225922640177483182410181281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1189205777192140985608132808155498347967736875077626542117934731464187743506327534387687618126989788814225922640177483182410181281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P06AtanP5 * (q11EdgeS001G001082P06AtanDown ^ 2)) = q11EdgeS001G001082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P06AtanDown ^ 2) 5 q11EdgeS001G001082P06AtanP5 q11EdgeS001G001082P06AtanP6 q11EdgeS001G001082P06AtanP5_exact hBridge19
def q11EdgeS001G001082P06AtanSeries : QI := ⟨((8015426082410857625906151237652677681476022893883591759153405195208501321886168397304348956296475086615906250563078444333884490365063821998132290131083741558977 : Rat) / (45045 * 2 ^ 520)), ((8015426082551477259532440290844148869395137140360798847401740376790690399764775564388842909312763179105042727743813037114681162290381036360185877207915989370687 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G001082P06AtanShifted : QI := ⟨((8015426082410857625906151237652677681476022893883591759153405195208501321886168397304348956296475086615906250563078444333884490365063821998132290131083741558977 : Rat) / (45045 * 2 ^ 520)), ((8015426082551477259532440290844148869395137140360798847401740376790690399764775564388842909312763179105042727743813037114681162290381036360185877207915989370687 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G001082P06AtanPositive : QI := ⟨((4479392475892457256868379883355745919310326238301354205631936112078475411432247193078391513687912132561109422058705044291082838745282352073207980553714093157411602629290530557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4479392475895139363542561842120640966964430729539257046855234937615576719459400993725784281303357396131108892287181046867017772460947985322257338672733607972991083616094218499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G001082P06AtanValue : QI := ⟨((835053937457 : Rat) / 549755813888), ((417526968729 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_35ba70cec2f01919 : q11EdgeS001G001082P06AtanSeries.lo = N3.frac (8015426082410857625906151237652677681476022893883591759153405195208501321886168397304348956296475086615906250563078444333884490365063821998132290131083741558977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_237efe83a2786677 : q11EdgeS001G001082P06AtanSeries.hi = N3.frac (8015426082551477259532440290844148869395137140360798847401740376790690399764775564388842909312763179105042727743813037114681162290381036360185877207915989370687) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P06AtanSeries_exact : atser q11EdgeS001G001082P06AtanRatio = q11EdgeS001G001082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G001082P06AtanRatio q11EdgeS001G001082P06AtanDown q11EdgeS001G001082P06AtanUp q11EdgeS001G001082P06AtanH0 q11EdgeS001G001082P06AtanP6 q11EdgeS001G001082P06AtanSeries
    q11EdgeS001G001082P06AtanDown_exact q11EdgeS001G001082P06AtanUp_exact q11EdgeS001G001082P06AtanH0_exact q11EdgeS001G001082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P06AtanDown = N3.frac (57052071463) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G001082P06AtanUp = N3.frac (7131508933) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G001082P06AtanH0 = N3.frac (8939478629181248533089492975466067241937916979689946342806606474366713278531249102203425432098200904301334235834386370018613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_01827ff32585cbf9
  have hBridge7 : q11EdgeS001G001082P06AtanP6 = N3.frac (1189205777192140985608132808155498347967736875077626542117934731464187743506327534387687618126989788814225922640177483182410181281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d0ec62096694db59
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (57052071463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57052071463 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G001082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (57052071463 : Int) * (8939478629181248533089492975466067241937916979689946342806606474366713278531249102203425432098200904301334235834386370018613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (510015773594009868489385673410726574018605350134631938332438008564088203635195847457564418515458212025930944909071906615055069516140819 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanH0) = N3.frac (510015773594009868489385673410726574018605350134631938332438008564088203635195847457564418515458212025930944909071906615055069516140819) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (57052071463 : Int) * (1189205777192140985608132808155498347967736875077626542117934731464187743506327534387687618126989788814225922640177483182410181281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (67846652984578482992886447484882360964633765015309053153337991673464553767771712684570943936701275640500495369494515405526346327022396884103 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanP6) = N3.frac (67846652984578482992886447484882360964633765015309053153337991673464553767771712684570943936701275640500495369494515405526346327022396884103) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (67846652984578482992886447484882360964633765015309053153337991673464553767771712684570943936701275640500495369494515405526346327022396884103 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (67846652984578482992886447484882360964633765015309053153337991673464553767771712684570943936701275640500495369494515405526346327022396884103 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanP6) / (13 : Rat)) = N3.frac (67846652984578482992886447484882360964633765015309053153337991673464553767771712684570943936701275640500495369494515405526346327022396884103) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((510015773594009868489385673410726574018605350134631938332438008564088203635195847457564418515458212025930944909071906615055069516140819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (67846652984578482992886447484882360964633765015309053153337991673464553767771712684570943936701275640500495369494515405526346327022396884103 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8015426082410857625906151237652677681476022893883591759153405195208501321886168397304348956296475086615906250563078444333884490365063821998132290131083741558977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanH0) - ((q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanP6) / (13 : Rat))) = N3.frac (8015426082410857625906151237652677681476022893883591759153405195208501321886168397304348956296475086615906250563078444333884490365063821998132290131083741558977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((510015773594009868489385673410726574018605350134631938332438008564088203635195847457564418515458212025930944909071906615055069516140819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (67846652984578482992886447484882360964633765015309053153337991673464553767771712684570943936701275640500495369494515405526346327022396884103 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8015426082410858096083456420781564822179103964118353244065396751300239674518450694413706566954443990692547731902918633002317400962055582295712336396294148392767 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanH0) + ((q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanP6) / (13 : Rat))) = N3.frac (8015426082410858096083456420781564822179103964118353244065396751300239674518450694413706566954443990692547731902918633002317400962055582295712336396294148392767) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7131508933 : Int) * 1099511627776 - (57052071463 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G001082P06AtanUp - q11EdgeS001G001082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8015426082410858096083456420781564822179103964118353244065396751300239674518450694413706566954443990692547731902918633002317400962055582295712336396294148392767 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8015426082551477259532440290844148869395137140360798847401740376790690399764775564388842909312763179105042727743813037114681162290381036360185877207915989370687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanH0) + ((q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G001082P06AtanUp - q11EdgeS001G001082P06AtanDown)) = N3.frac (8015426082551477259532440290844148869395137140360798847401740376790690399764775564388842909312763179105042727743813037114681162290381036360185877207915989370687) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G001082P06AtanSeries.lo = N3.frac (8015426082410857625906151237652677681476022893883591759153405195208501321886168397304348956296475086615906250563078444333884490365063821998132290131083741558977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35ba70cec2f01919
  have hBridge52 : q11EdgeS001G001082P06AtanSeries.hi = N3.frac (8015426082551477259532440290844148869395137140360798847401740376790690399764775564388842909312763179105042727743813037114681162290381036360185877207915989370687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_237efe83a2786677
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8015426082410857625906151237652677681476022893883591759153405195208501321886168397304348956296475086615906250563078444333884490365063821998132290131083741558977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8015426082410857625906151237652677681476022893883591759153405195208501321886168397304348956296475086615906250563078444333884490365063821998132290131083741558977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanH0) - ((q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanP6) / (13 : Rat))) = q11EdgeS001G001082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8015426082551477259532440290844148869395137140360798847401740376790690399764775564388842909312763179105042727743813037114681162290381036360185877207915989370687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8015426082551477259532440290844148869395137140360798847401740376790690399764775564388842909312763179105042727743813037114681162290381036360185877207915989370687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanH0) + ((q11EdgeS001G001082P06AtanDown * q11EdgeS001G001082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G001082P06AtanUp - q11EdgeS001G001082P06AtanDown)) = q11EdgeS001G001082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_01d67aa3495e41f6 : q11EdgeS001G001082P06AtanShifted.lo = N3.frac (8015426082410857625906151237652677681476022893883591759153405195208501321886168397304348956296475086615906250563078444333884490365063821998132290131083741558977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_78fd503986d6ff00 : q11EdgeS001G001082P06AtanShifted.hi = N3.frac (8015426082551477259532440290844148869395137140360798847401740376790690399764775564388842909312763179105042727743813037114681162290381036360185877207915989370687) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P06AtanShifted_exact : atanS q11EdgeS001G001082P06AtanReduced = q11EdgeS001G001082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G001082P06AtanReduced q11EdgeS001G001082P06AtanRatio q11EdgeS001G001082P06AtanIndex q11EdgeS001G001082P06AtanSeries q11EdgeS001G001082P06AtanShifted
    q11EdgeS001G001082P06AtanIndex_exact q11EdgeS001G001082P06AtanRatio_exact q11EdgeS001G001082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P06AtanSeries.lo = N3.frac (8015426082410857625906151237652677681476022893883591759153405195208501321886168397304348956296475086615906250563078444333884490365063821998132290131083741558977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35ba70cec2f01919
  have hBridge5 : q11EdgeS001G001082P06AtanSeries.hi = N3.frac (8015426082551477259532440290844148869395137140360798847401740376790690399764775564388842909312763179105042727743813037114681162290381036360185877207915989370687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_237efe83a2786677
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8015426082410857625906151237652677681476022893883591759153405195208501321886168397304348956296475086615906250563078444333884490365063821998132290131083741558977 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8015426082410857625906151237652677681476022893883591759153405195208501321886168397304348956296475086615906250563078444333884490365063821998132290131083741558977 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G001082P06AtanSeries.lo) = N3.frac (8015426082410857625906151237652677681476022893883591759153405195208501321886168397304348956296475086615906250563078444333884490365063821998132290131083741558977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8015426082551477259532440290844148869395137140360798847401740376790690399764775564388842909312763179105042727743813037114681162290381036360185877207915989370687 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8015426082551477259532440290844148869395137140360798847401740376790690399764775564388842909312763179105042727743813037114681162290381036360185877207915989370687 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G001082P06AtanSeries.hi) = N3.frac (8015426082551477259532440290844148869395137140360798847401740376790690399764775564388842909312763179105042727743813037114681162290381036360185877207915989370687) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G001082P06AtanShifted.lo = N3.frac (8015426082410857625906151237652677681476022893883591759153405195208501321886168397304348956296475086615906250563078444333884490365063821998132290131083741558977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01d67aa3495e41f6
  have hBridge17 : q11EdgeS001G001082P06AtanShifted.hi = N3.frac (8015426082551477259532440290844148869395137140360798847401740376790690399764775564388842909312763179105042727743813037114681162290381036360185877207915989370687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78fd503986d6ff00
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (8015426082410857625906151237652677681476022893883591759153405195208501321886168397304348956296475086615906250563078444333884490365063821998132290131083741558977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8015426082410857625906151237652677681476022893883591759153405195208501321886168397304348956296475086615906250563078444333884490365063821998132290131083741558977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G001082P06AtanSeries.lo) = q11EdgeS001G001082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (8015426082551477259532440290844148869395137140360798847401740376790690399764775564388842909312763179105042727743813037114681162290381036360185877207915989370687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8015426082551477259532440290844148869395137140360798847401740376790690399764775564388842909312763179105042727743813037114681162290381036360185877207915989370687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G001082P06AtanSeries.hi) = q11EdgeS001G001082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G001082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_89f5826280bf53bc : q11EdgeS001G001082P06AtanPositive.lo = N3.frac (4479392475892457256868379883355745919310326238301354205631936112078475411432247193078391513687912132561109422058705044291082838745282352073207980553714093157411602629290530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4ea6193a31ca3a3b : q11EdgeS001G001082P06AtanPositive.hi = N3.frac (4479392475895139363542561842120640966964430729539257046855234937615576719459400993725784281303357396131108892287181046867017772460947985322257338672733607972991083616094218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P06AtanPositive_exact : atanP q11EdgeS001G001082P06AtanMagnitude = q11EdgeS001G001082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G001082P06AtanMagnitude q11EdgeS001G001082P06AtanReduced q11EdgeS001G001082P06AtanShifted q11EdgeS001G001082P06AtanPositive
    q11EdgeS001G001082P06AtanReduced_exact q11EdgeS001G001082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P06AtanMagnitude = N3.frac (281046776235557979009) (14583111590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt7 : (1 : Int) * 14583111590000000000 < (281046776235557979009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 266463664645557979008 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G001082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G001082P06AtanShifted.lo = N3.frac (8015426082410857625906151237652677681476022893883591759153405195208501321886168397304348956296475086615906250563078444333884490365063821998132290131083741558977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01d67aa3495e41f6
  have hBridge24 : q11EdgeS001G001082P06AtanShifted.hi = N3.frac (8015426082551477259532440290844148869395137140360798847401740376790690399764775564388842909312763179105042727743813037114681162290381036360185877207915989370687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78fd503986d6ff00
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8015426082551477259532440290844148869395137140360798847401740376790690399764775564388842909312763179105042727743813037114681162290381036360185877207915989370687 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4479392475892457256868379883355745919310326238301354205631936112078475411432247193078391513687912132561109422058705044291082838745282352073207980553714093157411602629290530557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082P06AtanShifted.hi) = N3.frac (4479392475892457256868379883355745919310326238301354205631936112078475411432247193078391513687912132561109422058705044291082838745282352073207980553714093157411602629290530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8015426082410857625906151237652677681476022893883591759153405195208501321886168397304348956296475086615906250563078444333884490365063821998132290131083741558977 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4479392475895139363542561842120640966964430729539257046855234937615576719459400993725784281303357396131108892287181046867017772460947985322257338672733607972991083616094218499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082P06AtanShifted.lo) = N3.frac (4479392475895139363542561842120640966964430729539257046855234937615576719459400993725784281303357396131108892287181046867017772460947985322257338672733607972991083616094218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G001082P06AtanPositive.lo = N3.frac (4479392475892457256868379883355745919310326238301354205631936112078475411432247193078391513687912132561109422058705044291082838745282352073207980553714093157411602629290530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89f5826280bf53bc
  have hBridge46 : q11EdgeS001G001082P06AtanPositive.hi = N3.frac (4479392475895139363542561842120640966964430729539257046855234937615576719459400993725784281303357396131108892287181046867017772460947985322257338672733607972991083616094218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ea6193a31ca3a3b
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4479392475892457256868379883355745919310326238301354205631936112078475411432247193078391513687912132561109422058705044291082838745282352073207980553714093157411602629290530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4479392475892457256868379883355745919310326238301354205631936112078475411432247193078391513687912132561109422058705044291082838745282352073207980553714093157411602629290530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082P06AtanShifted.hi) = q11EdgeS001G001082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4479392475895139363542561842120640966964430729539257046855234937615576719459400993725784281303357396131108892287181046867017772460947985322257338672733607972991083616094218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4479392475895139363542561842120640966964430729539257046855234937615576719459400993725784281303357396131108892287181046867017772460947985322257338672733607972991083616094218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082P06AtanShifted.lo) = q11EdgeS001G001082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G001082P06AtanValue_exact : atanI q11EdgeS001G001082P06AtanArgument = q11EdgeS001G001082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G001082P06AtanArgument q11EdgeS001G001082P06AtanMagnitude q11EdgeS001G001082P06AtanPositive q11EdgeS001G001082P06AtanValue
    q11EdgeS001G001082P06AtanMagnitude_exact q11EdgeS001G001082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P06AtanArgument = N3.frac (281046776235557979009) (14583111590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt7 : (0 : Int) * 14583111590000000000 ≤ (281046776235557979009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 281046776235557979009 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G001082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082P06AtanPositive.lo = N3.frac (4479392475892457256868379883355745919310326238301354205631936112078475411432247193078391513687912132561109422058705044291082838745282352073207980553714093157411602629290530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89f5826280bf53bc
  have hBridge10 : q11EdgeS001G001082P06AtanPositive.hi = N3.frac (4479392475895139363542561842120640966964430729539257046855234937615576719459400993725784281303357396131108892287181046867017772460947985322257338672733607972991083616094218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ea6193a31ca3a3b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1670107874914 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4479392475892457256868379883355745919310326238301354205631936112078475411432247193078391513687912132561109422058705044291082838745282352073207980553714093157411602629290530557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2172417653136014945710260850938851850465546086828428058065714403222348271560165516160361921238206157836803023512399023264344389388923126303176029528054708160112748749737951232 rfl
  have hInt13 : (4479392475892457256868379883355745919310326238301354205631936112078475411432247193078391513687912132561109422058705044291082838745282352073207980553714093157411602629290530557 : Int) * 1099511627776 < ((1670107874914 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 776579945517619264984621746933132225766426732451769010779782790295458665620805790333976104938200897340430790218119844707859437033265024298567640977214130239887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G001082P06AtanPositive.lo) = N3.frac (1670107874914) 1099511627776 := root129_rdn_cert (1670107874914 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1670107874916 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4479392475895139363542561842120640966964430729539257046855234937615576719459400993725784281303357396131108892287181046867017772460947985322257338672733607972991083616094218499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2172427529681059889817242585032387142812455489512797751987513879259191892499018740933943641941269533028869429801668170066324927970822325712540639010329454265878453218101428223 rfl
  have hInt17 : (4479392475895139363542561842120640966964430729539257046855234937615576719459400993725784281303357396131108892287181046867017772460947985322257338672733607972991083616094218499 : Int) * 1099511627776 ≤ (1670107874916 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 776570068972574320877640012839596933419517329767399316857983314258615044681952565560394384235137522148364383928850697905878898451365824889203031494939384134121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G001082P06AtanPositive.hi) = N3.frac (1670107874916) 1099511627776 := root129_rup_cert (1670107874916 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G001082P06AtanValue.lo = N3.frac (835053937457) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G001082P06AtanValue.hi = N3.frac (417526968729) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1670107874914 : Int) * 549755813888 = (835053937457 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G001082P06AtanPositive.lo) = q11EdgeS001G001082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1670107874916 : Int) * 274877906944 = (417526968729 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G001082P06AtanPositive.hi) = q11EdgeS001G001082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G001082P06 : EV := ⟨⟨((-224058755241 : Rat) / 274877906944), ((-896235020961 : Rat) / 1099511627776)⟩, ⟨((748844006243 : Rat) / 2199023255552), ((748844006245 : Rat) / 2199023255552)⟩, ⟨((835053937457 : Rat) / 549755813888), ((417526968729 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G001082P06AtU_exact : edge q11EdgeS001G001082P06U q11EdgeS001G001082Y = q11EdgeS001G001082P06 := by
  refine q11Edge082_exact q11EdgeS001G001082P06U q11EdgeS001G001082Y q11EdgeS001G001082P06LogArgument q11EdgeS001G001082P06AtanArgument q11EdgeS001G001082P06LogValue q11EdgeS001G001082P06AtanValue q11EdgeS001G001082P06
    q11EdgeS001G001082P06LogArgument_exact q11EdgeS001G001082P06AtanArgument_exact q11EdgeS001G001082P06LogValue_exact q11EdgeS001G001082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P06U = N3.frac (281046776235557979009) (200202768009426205000) := rfl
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
  have hInt18 : (0 : Int) * 200202768009426205000 ≤ (281046776235557979009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 281046776235557979009 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G001082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40040553601885241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40040553601885240 rfl
  have hInt22 : (0 : Int) * 40040553601885241 ≤ (2916622318000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2916622318000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G001082P06LogValue.lo = N3.frac (748844006243) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G001082P06LogValue.hi = N3.frac (748844006245) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (748844006243 : Int) * (2199023255552 : Int) = (748844006243 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P06LogValue.lo) = N3.frac (748844006243) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (748844006245 : Int) * (2199023255552 : Int) = (748844006245 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P06LogValue.hi) = N3.frac (748844006245) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G001082P06AtanValue.lo = N3.frac (835053937457) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G001082P06AtanValue.hi = N3.frac (417526968729) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((748844006243 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1450179249309 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1450179249309) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (281046776235557979009 : Int) * (-1450179249309 : Int) * (440250542678610211942600540160000 : Int) = (-407568202981995970952016799754781 : Int) * 200202768009426205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P06LogValue.lo) - (1 : Rat))) = N3.frac (-407568202981995970952016799754781) (440250542678610211942600540160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (3244771098751549321510912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2916622318000000 : Int) * (835053937457 : Int) * (3244771098751549321510912 : Int) = (359011932594466740171875 : Int) * 40040553601885241 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G001082Y * q11EdgeS001G001082P06AtanValue.lo) = N3.frac (359011932594466740171875) (3244771098751549321510912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (3244771098751549321510912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-407568202981995970952016799754781 : Int) * 3244771098751549321510912 + (359011932594466740171875 : Int) * 440250542678610211942600540160000) * (440250542678610211942600540160000 : Int) = (-358857463967578723645496799754781 : Int) * 440250542678610211942600540160000 * 3244771098751549321510912 := rfl
  have hBridge57 : ((q11EdgeS001G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P06AtanValue.lo)) = N3.frac (-358857463967578723645496799754781) (440250542678610211942600540160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((748844006245 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1450179249307 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1450179249307) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (281046776235557979009 : Int) * (-1450179249307 : Int) * (440250542678610211942600540160000 : Int) = (-407568202981433877399545683796763 : Int) * 200202768009426205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P06LogValue.hi) - (1 : Rat))) = N3.frac (-407568202981433877399545683796763) (440250542678610211942600540160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (85986434116916057020039168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2916622318000000 : Int) * (417526968729 : Int) * (85986434116916057020039168 : Int) = (9513816213764761670484375 : Int) * 40040553601885241 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G001082Y * q11EdgeS001G001082P06AtanValue.hi) = N3.frac (9513816213764761670484375) (85986434116916057020039168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (85986434116916057020039168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-407568202981433877399545683796763 : Int) * 85986434116916057020039168 + (9513816213764761670484375 : Int) * 440250542678610211942600540160000) * (440250542678610211942600540160000 : Int) = (-358857463966958297646665683796763 : Int) * 440250542678610211942600540160000 * 85986434116916057020039168 := rfl
  have hBridge77 : ((q11EdgeS001G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P06AtanValue.hi)) = N3.frac (-358857463966958297646665683796763) (440250542678610211942600540160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (440250542678610211942600540160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-896235020964 : Int) * 440250542678610211942600540160000 ≤ (-358857463967578723645496799754781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 416850289876431204397348965842944 rfl
  have hInt80 : (-358857463967578723645496799754781 : Int) * 1099511627776 < ((-896235020964 : Int)+1) * 440250542678610211942600540160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23400252802179007545251574317055 rfl
  have hBridge81 : (rdn ((q11EdgeS001G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P06AtanValue.lo))) = N3.frac (-896235020964) 1099511627776 := root129_rdn_cert (-896235020964 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (440250542678610211942600540160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-896235020961 : Int)-1) * 440250542678610211942600540160000 < (-358857463966958297646665683796763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218514804408561760831128744230911 rfl
  have hInt84 : (-358857463966958297646665683796763 : Int) * 1099511627776 ≤ (-896235020961 : Int) * 440250542678610211942600540160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 221735738270048451111471795929088 rfl
  have hBridge85 : (rup ((q11EdgeS001G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P06AtanValue.hi))) = N3.frac (-896235020961) 1099511627776 := root129_rup_cert (-896235020961 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G001082P06.g.lo = N3.frac (-224058755241) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-896235020964 : Int) * 274877906944 = (-224058755241 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P06AtanValue.lo))) = q11EdgeS001G001082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G001082P06.g.hi = N3.frac (-896235020961) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-896235020961 : Int) * 1099511627776 = (-896235020961 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G001082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P06AtanValue.hi))) = q11EdgeS001G001082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G001082P06.l.lo = N3.frac (748844006243) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (748844006243 : Int) * 2199023255552 = (748844006243 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P06LogValue.lo) = q11EdgeS001G001082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G001082P06.l.hi = N3.frac (748844006245) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (748844006245 : Int) * 2199023255552 = (748844006245 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P06LogValue.hi) = q11EdgeS001G001082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G001082P06.a.lo = N3.frac (835053937457) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (835053937457 : Int) * 549755813888 = (835053937457 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G001082P06AtanValue.lo = q11EdgeS001G001082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G001082P06.a.hi = N3.frac (417526968729) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (417526968729 : Int) * 274877906944 = (417526968729 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G001082P06AtanValue.hi = q11EdgeS001G001082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G001082P06_exact : edge (q11EdgeS001G001082X - pinnedEdge 6) q11EdgeS001G001082Y = q11EdgeS001G001082P06 := by
  rw [q11EdgeS001G001082P06U_exact]
  exact q11EdgeS001G001082P06AtU_exact

end Li2Lean.P0.Q11Data
end
