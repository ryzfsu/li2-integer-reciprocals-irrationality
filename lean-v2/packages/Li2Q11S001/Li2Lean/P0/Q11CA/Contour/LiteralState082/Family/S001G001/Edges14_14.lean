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
def q11EdgeS001G001082E0U : Rat := ((481249544244984184009 : Rat) / 200202768009426205000)
def q11EdgeS001G001082E0LogArgument : Rat := ((231813790979651382071203934206555571312081 : Rat) / 40081148318636128665559733340702025000000)
def q11EdgeS001G001082E0AtanArgument : Rat := ((10239352005212429447 : Rat) / 310278970000000000)
theorem q11EdgeS001G001082E0U_exact : q11EdgeS001G001082X = q11EdgeS001G001082E0U := by
  have hBridge1 : q11EdgeS001G001082X = N3.frac (481249544244984184009) (200202768009426205000) := rfl
  have hBridge2 : q11EdgeS001G001082E0U = N3.frac (481249544244984184009) (200202768009426205000) := rfl
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481249544244984184009 : Int) * 200202768009426205000 = (481249544244984184009 : Int) * 200202768009426205000 := rfl
  have hBridge6 : q11EdgeS001G001082X = q11EdgeS001G001082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G001082E0LogArgument_exact : q11EdgeS001G001082E0U ^ 2 + q11EdgeS001G001082Y ^ 2 = q11EdgeS001G001082E0LogArgument := by
  have hBridge1 : q11EdgeS001G001082E0U = N3.frac (481249544244984184009) (200202768009426205000) := rfl
  have hInt2 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481249544244984184009 : Int) * (481249544244984184009 : Int) * (40081148318636128665559733340702025000000 : Int) = (231601123836004989743103934206555571312081 : Int) * 200202768009426205000 * 200202768009426205000 := rfl
  have hBridge6 : (q11EdgeS001G001082E0U * q11EdgeS001G001082E0U) = N3.frac (231601123836004989743103934206555571312081) (40081148318636128665559733340702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E0U ^ 2) = (q11EdgeS001G001082E0U * q11EdgeS001G001082E0U) := pow_two q11EdgeS001G001082E0U
  have hBridge8 : (q11EdgeS001G001082E0U ^ 2) = N3.frac (231601123836004989743103934206555571312081) (40081148318636128665559733340702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((231601123836004989743103934206555571312081 : Int) * 1603245932745445146622389333628081 + (8506685745855693124000000000000 : Int) * 40081148318636128665559733340702025000000) * (40081148318636128665559733340702025000000 : Int) = (231813790979651382071203934206555571312081 : Int) * 40081148318636128665559733340702025000000 * 1603245932745445146622389333628081 := rfl
  have hBridge21 : ((q11EdgeS001G001082E0U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = N3.frac (231813790979651382071203934206555571312081) (40081148318636128665559733340702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G001082E0LogArgument = N3.frac (231813790979651382071203934206555571312081) (40081148318636128665559733340702025000000) := rfl
  have hInt23 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (231813790979651382071203934206555571312081 : Int) * 40081148318636128665559733340702025000000 = (231813790979651382071203934206555571312081 : Int) * 40081148318636128665559733340702025000000 := rfl
  have hBridge26 : ((q11EdgeS001G001082E0U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = q11EdgeS001G001082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G001082E0AtanArgument_exact : q11EdgeS001G001082E0U / q11EdgeS001G001082Y = q11EdgeS001G001082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G001082E0U = N3.frac (481249544244984184009) (200202768009426205000) := rfl
  have hBridge2 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (310278970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2916622318000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (481249544244984184009 : Int) * 40040553601885241 * (310278970000000000 : Int) = (10239352005212429447 : Int) * 200202768009426205000 * (2916622318000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G001082E0U / q11EdgeS001G001082Y) = N3.frac (10239352005212429447) (310278970000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G001082E0AtanArgument = N3.frac (10239352005212429447) (310278970000000000) := rfl
  have hInt10 : (310278970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (310278970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10239352005212429447 : Int) * 310278970000000000 = (10239352005212429447 : Int) * 310278970000000000 := rfl
  have hBridge13 : (q11EdgeS001G001082E0U / q11EdgeS001G001082Y) = q11EdgeS001G001082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G001082E0LogK : Int := 3
def q11EdgeS001G001082E0LogDown : Rat := ((794893514011 : Rat) / 1099511627776)
def q11EdgeS001G001082E0LogUp : Rat := ((198723378503 : Rat) / 274877906944)
def q11EdgeS001G001082E0LogY : Rat := ((-304618113765 : Rat) / 1894405141787)
theorem q11EdgeS001G001082E0LogK_exact : logRed q11EdgeS001G001082E0LogArgument = q11EdgeS001G001082E0LogK := by
  have hBridge1 : q11EdgeS001G001082E0LogArgument = N3.frac (231813790979651382071203934206555571312081) (40081148318636128665559733340702025000000) := rfl
  have hInt2 : (40081148318636128665559733340702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (14937986204007407173839556603172420862321 : Int) * 231813790979651382071203934206555571312081 + (-86395509031426907814444288303318114992057 : Int) * 40081148318636128665559733340702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G001082E0LogArgument.num = (231813790979651382071203934206555571312081 : Int) ∧ q11EdgeS001G001082E0LogArgument.den = (40081148318636128665559733340702025000000 : Nat) := N3.canonical hInt2 (14937986204007407173839556603172420862321) (-86395509031426907814444288303318114992057) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 231813790979651382071203934206555571312081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (231813790979651382071203934206555571312081 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 231813790979651382071203934206555571312081 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (231813790979651382071203934206555571312081 : Int) * 1 * (320649186549089029324477866725616200000000 : Int) = (231813790979651382071203934206555571312081 : Int) * 40081148318636128665559733340702025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G001082E0LogArgument / pow2z (3 : Int)) = N3.frac (231813790979651382071203934206555571312081) (320649186549089029324477866725616200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (231813790979651382071203934206555571312081 : Int) * 3 ≤ (4 : Int) * 320649186549089029324477866725616200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 587155373257401971084299664282798086063757 rfl
  have hBridge42 : (q11EdgeS001G001082E0LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (320649186549089029324477866725616200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320649186549089029324477866725616199999999 rfl
  have hInt45 : (2 : Int) * 320649186549089029324477866725616200000000 ≤ (231813790979651382071203934206555571312081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54142999840776087564656069168434313936243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G001082E0LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G001082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G001082E0LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 231813790979651382071203934206555571312081 : Int) - (Nat.log2 40081148318636128665559733340702025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G001082E0LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G001082E0LogDown_exact : rdn (q11EdgeS001G001082E0LogArgument / pow2z q11EdgeS001G001082E0LogK) = q11EdgeS001G001082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G001082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G001082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082E0LogArgument = N3.frac (231813790979651382071203934206555571312081) (40081148318636128665559733340702025000000) := rfl
  have hInt10 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (320649186549089029324477866725616200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (231813790979651382071203934206555571312081 : Int) * 1 * (320649186549089029324477866725616200000000 : Int) = (231813790979651382071203934206555571312081 : Int) * 40081148318636128665559733340702025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082E0LogArgument / pow2z q11EdgeS001G001082E0LogK) = N3.frac (231813790979651382071203934206555571312081) (320649186549089029324477866725616200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (320649186549089029324477866725616200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (794893514011 : Int) * 320649186549089029324477866725616200000000 ≤ (231813790979651382071203934206555571312081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187863723494303016187131656239250203961856 rfl
  have hInt18 : (231813790979651382071203934206555571312081 : Int) * 1099511627776 < ((794893514011 : Int)+1) * 320649186549089029324477866725616200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132785463054786013137346210486365996038143 rfl
  have hBridge19 : (rdn (q11EdgeS001G001082E0LogArgument / pow2z q11EdgeS001G001082E0LogK)) = N3.frac (794893514011) 1099511627776 := root129_rdn_cert (794893514011 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082E0LogDown = N3.frac (794893514011) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794893514011 : Int) * 1099511627776 = (794893514011 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G001082E0LogArgument / pow2z q11EdgeS001G001082E0LogK)) = q11EdgeS001G001082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082E0LogUp_exact : rup (q11EdgeS001G001082E0LogArgument / pow2z q11EdgeS001G001082E0LogK) = q11EdgeS001G001082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G001082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G001082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082E0LogArgument = N3.frac (231813790979651382071203934206555571312081) (40081148318636128665559733340702025000000) := rfl
  have hInt10 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (320649186549089029324477866725616200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (231813790979651382071203934206555571312081 : Int) * 1 * (320649186549089029324477866725616200000000 : Int) = (231813790979651382071203934206555571312081 : Int) * 40081148318636128665559733340702025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082E0LogArgument / pow2z q11EdgeS001G001082E0LogK) = N3.frac (231813790979651382071203934206555571312081) (320649186549089029324477866725616200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (320649186549089029324477866725616200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((794893514012 : Int)-1) * 320649186549089029324477866725616200000000 < (231813790979651382071203934206555571312081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187863723494303016187131656239250203961855 rfl
  have hInt18 : (231813790979651382071203934206555571312081 : Int) * 1099511627776 ≤ (794893514012 : Int) * 320649186549089029324477866725616200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132785463054786013137346210486365996038144 rfl
  have hBridge19 : (rup (q11EdgeS001G001082E0LogArgument / pow2z q11EdgeS001G001082E0LogK)) = N3.frac (794893514012) 1099511627776 := root129_rup_cert (794893514012 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082E0LogUp = N3.frac (198723378503) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794893514012 : Int) * 274877906944 = (198723378503 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G001082E0LogArgument / pow2z q11EdgeS001G001082E0LogK)) = q11EdgeS001G001082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082E0LogY_exact : logCoordinate q11EdgeS001G001082E0LogDown = q11EdgeS001G001082E0LogY := by
  have hBridge1 : q11EdgeS001G001082E0LogDown = N3.frac (794893514011) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((794893514011 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-304618113765 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G001082E0LogDown - (1 : Rat)) = N3.frac (-304618113765) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((794893514011 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1894405141787 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G001082E0LogDown + (1 : Rat)) = N3.frac (1894405141787) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-304618113765 : Int) * 1099511627776 * (1894405141787 : Int) = (-304618113765 : Int) * 1099511627776 * (1894405141787 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G001082E0LogDown - (1 : Rat)) / (q11EdgeS001G001082E0LogDown + (1 : Rat))) = N3.frac (-304618113765) (1894405141787) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G001082E0LogDown = ((q11EdgeS001G001082E0LogDown - (1 : Rat)) / (q11EdgeS001G001082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G001082E0LogDown = N3.frac (-304618113765) (1894405141787) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G001082E0LogY = N3.frac (-304618113765) (1894405141787) := rfl
  have hInt23 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-304618113765 : Int) * 1894405141787 = (-304618113765 : Int) * 1894405141787 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G001082E0LogDown = q11EdgeS001G001082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G001082E0LogH0 : Rat := ((6605520067270092299645302688545635227115822800399970302252752747979288538164853849592126939612396102103961315523907252184164 : Rat) / 6548190768153855255166635689076486518632962781481771005173229518301815854601317564280929614019450548940274517887867413156339)
def q11EdgeS001G001082E0LogH1 : Rat := ((1853473742220109846866521401959360075335313481134663350241304385427663489233082300517330464546639371 : Rat) / 5473899887609991214807154063646400820089169962967946427478390194146740648527525516602883598123355393)
def q11EdgeS001G001082E0LogH2 : Rat := ((518011352813002866293036332092060151604290328255839553081695366092099038624 : Rat) / 2542142388847996890988018659609164303366128316224156603070338639809483832495)
def q11EdgeS001G001082E0LogH3 : Rat := ((144581395309912549741425864777276906717480214166471 : Rat) / 991704263615886861532210999762775633373964026262397)
def q11EdgeS001G001082E0LogH4 : Rat := ((40311609010622977651364084 : Rat) / 355288313281673333781783531)
def q11EdgeS001G001082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082E0LogP1 : Rat := ((92792195233746482475225 : Rat) / 3588770841229023573553369)
def q11EdgeS001G001082E0LogP2 : Rat := ((8610391496297723419447739807290668042738800625 : Rat) / 12879276150855673526392350646269813420441091250161)
def q11EdgeS001G001082E0LogP3 : Rat := ((798977128763448854587643637240383265514690878000849886603697777015625 : Rat) / 46220770706327216199782157447439350970293242113166483692187975269263342409)
def q11EdgeS001G001082E0LogP4 : Rat := ((74138841719516148414034358940720148644412695469468122247867038347567563976740078863500390625 : Rat) / 165875754169999733782034971625648509699671817059634740226617884671113352985682591412208593882525921)
def q11EdgeS001G001082E0LogP5 : Rat := ((6879505875241171216008378461654769933019388018230771707574451747482807784950265497813025483043250367126504384765625 : Rat) / 595290069832168659560603244461498774421178434680161000470293592572892350418301596752811783092677322630934047080715219377849)
def q11EdgeS001G001082E0LogP6 : Rat := ((638364452287084731009504428710775573368828016570878951763264925324894792913550608286692768845281803136129646879784408911107284531494140625 : Rat) / 2136359644686876108318946643497568852854318186275659366956847605498217565812450887235867555262776464733738166920613985864875614137411115266377923281)
theorem q11EdgeS001G001082E0LogH6_exact : hsum (q11EdgeS001G001082E0LogY ^ 2) 6 0 = q11EdgeS001G001082E0LogH6 := by
  have hBridge1 : q11EdgeS001G001082E0LogY = N3.frac (-304618113765) (1894405141787) := rfl
  have hInt2 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304618113765 : Int) * (-304618113765 : Int) * (3588770841229023573553369 : Int) = (92792195233746482475225 : Int) * 1894405141787 * 1894405141787 := rfl
  have hBridge6 : (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogY) = N3.frac (92792195233746482475225) (3588770841229023573553369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E0LogY ^ 2) = (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogY) := pow_two q11EdgeS001G001082E0LogY
  have hBridge8 : (q11EdgeS001G001082E0LogY ^ 2) = N3.frac (92792195233746482475225) (3588770841229023573553369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G001082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G001082E0LogH5_exact : hsum (q11EdgeS001G001082E0LogY ^ 2) 5 1 = q11EdgeS001G001082E0LogH5 := by
  have hBridge1 : q11EdgeS001G001082E0LogY = N3.frac (-304618113765) (1894405141787) := rfl
  have hInt2 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304618113765 : Int) * (-304618113765 : Int) * (3588770841229023573553369 : Int) = (92792195233746482475225 : Int) * 1894405141787 * 1894405141787 := rfl
  have hBridge6 : (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogY) = N3.frac (92792195233746482475225) (3588770841229023573553369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E0LogY ^ 2) = (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogY) := pow_two q11EdgeS001G001082E0LogY
  have hBridge8 : (q11EdgeS001G001082E0LogY ^ 2) = N3.frac (92792195233746482475225) (3588770841229023573553369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92792195233746482475225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3588770841229023573553369 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G001082E0LogY ^ 2) * q11EdgeS001G001082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082E0LogY ^ 2) * q11EdgeS001G001082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082E0LogY ^ 2) * q11EdgeS001G001082E0LogH6)) = q11EdgeS001G001082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082E0LogY ^ 2) 5 0 q11EdgeS001G001082E0LogH6 q11EdgeS001G001082E0LogH5 q11EdgeS001G001082E0LogH6_exact hBridge32
theorem q11EdgeS001G001082E0LogH4_exact : hsum (q11EdgeS001G001082E0LogY ^ 2) 4 2 = q11EdgeS001G001082E0LogH4 := by
  have hBridge1 : q11EdgeS001G001082E0LogY = N3.frac (-304618113765) (1894405141787) := rfl
  have hInt2 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304618113765 : Int) * (-304618113765 : Int) * (3588770841229023573553369 : Int) = (92792195233746482475225 : Int) * 1894405141787 * 1894405141787 := rfl
  have hBridge6 : (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogY) = N3.frac (92792195233746482475225) (3588770841229023573553369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E0LogY ^ 2) = (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogY) := pow_two q11EdgeS001G001082E0LogY
  have hBridge8 : (q11EdgeS001G001082E0LogY ^ 2) = N3.frac (92792195233746482475225) (3588770841229023573553369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082E0LogH4 = N3.frac (40311609010622977651364084) (355288313281673333781783531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39476479253519259309087059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92792195233746482475225 : Int) * (1 : Int) * (39476479253519259309087059 : Int) = (92792195233746482475225 : Int) * 3588770841229023573553369 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G001082E0LogY ^ 2) * q11EdgeS001G001082E0LogH5) = N3.frac (92792195233746482475225) (39476479253519259309087059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39476479253519259309087059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (355288313281673333781783531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39476479253519259309087059 + (92792195233746482475225 : Int) * 9) * (355288313281673333781783531 : Int) = (40311609010622977651364084 : Int) * 9 * 39476479253519259309087059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082E0LogY ^ 2) * q11EdgeS001G001082E0LogH5)) = N3.frac (40311609010622977651364084) (355288313281673333781783531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (355288313281673333781783531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (355288313281673333781783531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40311609010622977651364084 : Int) * 355288313281673333781783531 = (40311609010622977651364084 : Int) * 355288313281673333781783531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082E0LogY ^ 2) * q11EdgeS001G001082E0LogH5)) = q11EdgeS001G001082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082E0LogY ^ 2) 4 1 q11EdgeS001G001082E0LogH5 q11EdgeS001G001082E0LogH4 q11EdgeS001G001082E0LogH5_exact hBridge32
theorem q11EdgeS001G001082E0LogH3_exact : hsum (q11EdgeS001G001082E0LogY ^ 2) 3 3 = q11EdgeS001G001082E0LogH3 := by
  have hBridge1 : q11EdgeS001G001082E0LogY = N3.frac (-304618113765) (1894405141787) := rfl
  have hInt2 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304618113765 : Int) * (-304618113765 : Int) * (3588770841229023573553369 : Int) = (92792195233746482475225 : Int) * 1894405141787 * 1894405141787 := rfl
  have hBridge6 : (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogY) = N3.frac (92792195233746482475225) (3588770841229023573553369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E0LogY ^ 2) = (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogY) := pow_two q11EdgeS001G001082E0LogY
  have hBridge8 : (q11EdgeS001G001082E0LogY ^ 2) = N3.frac (92792195233746482475225) (3588770841229023573553369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082E0LogH3 = N3.frac (144581395309912549741425864777276906717480214166471) (991704263615886861532210999762775633373964026262397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082E0LogH4 = N3.frac (40311609010622977651364084) (355288313281673333781783531) := rfl
  have hInt19 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (355288313281673333781783531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141672037659412408790315857108967947624852003751771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92792195233746482475225 : Int) * (40311609010622977651364084 : Int) * (141672037659412408790315857108967947624852003751771 : Int) = (415622521500020135872858238329851298946887202100 : Int) * 3588770841229023573553369 * 355288313281673333781783531 := rfl
  have hBridge23 : ((q11EdgeS001G001082E0LogY ^ 2) * q11EdgeS001G001082E0LogH4) = N3.frac (415622521500020135872858238329851298946887202100) (141672037659412408790315857108967947624852003751771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (141672037659412408790315857108967947624852003751771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (991704263615886861532210999762775633373964026262397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 141672037659412408790315857108967947624852003751771 + (415622521500020135872858238329851298946887202100 : Int) * 7) * (991704263615886861532210999762775633373964026262397 : Int) = (144581395309912549741425864777276906717480214166471 : Int) * 7 * 141672037659412408790315857108967947624852003751771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082E0LogY ^ 2) * q11EdgeS001G001082E0LogH4)) = N3.frac (144581395309912549741425864777276906717480214166471) (991704263615886861532210999762775633373964026262397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (991704263615886861532210999762775633373964026262397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (991704263615886861532210999762775633373964026262397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144581395309912549741425864777276906717480214166471 : Int) * 991704263615886861532210999762775633373964026262397 = (144581395309912549741425864777276906717480214166471 : Int) * 991704263615886861532210999762775633373964026262397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082E0LogY ^ 2) * q11EdgeS001G001082E0LogH4)) = q11EdgeS001G001082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082E0LogY ^ 2) 3 2 q11EdgeS001G001082E0LogH4 q11EdgeS001G001082E0LogH3 q11EdgeS001G001082E0LogH4_exact hBridge32
theorem q11EdgeS001G001082E0LogH2_exact : hsum (q11EdgeS001G001082E0LogY ^ 2) 2 4 = q11EdgeS001G001082E0LogH2 := by
  have hBridge1 : q11EdgeS001G001082E0LogY = N3.frac (-304618113765) (1894405141787) := rfl
  have hInt2 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304618113765 : Int) * (-304618113765 : Int) * (3588770841229023573553369 : Int) = (92792195233746482475225 : Int) * 1894405141787 * 1894405141787 := rfl
  have hBridge6 : (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogY) = N3.frac (92792195233746482475225) (3588770841229023573553369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E0LogY ^ 2) = (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogY) := pow_two q11EdgeS001G001082E0LogY
  have hBridge8 : (q11EdgeS001G001082E0LogY ^ 2) = N3.frac (92792195233746482475225) (3588770841229023573553369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082E0LogH2 = N3.frac (518011352813002866293036332092060151604290328255839553081695366092099038624) (2542142388847996890988018659609164303366128316224156603070338639809483832495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082E0LogH3 = N3.frac (144581395309912549741425864777276906717480214166471) (991704263615886861532210999762775633373964026262397) := rfl
  have hInt19 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (991704263615886861532210999762775633373964026262397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (508428477769599378197603731921832860673225663244831320614067727961896766499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92792195233746482475225 : Int) * (144581395309912549741425864777276906717480214166471 : Int) * (508428477769599378197603731921832860673225663244831320614067727961896766499 : Int) = (1916575008680697619086520034045458186212933002201646493525527626040454425 : Int) * 3588770841229023573553369 * 991704263615886861532210999762775633373964026262397 := rfl
  have hBridge23 : ((q11EdgeS001G001082E0LogY ^ 2) * q11EdgeS001G001082E0LogH3) = N3.frac (1916575008680697619086520034045458186212933002201646493525527626040454425) (508428477769599378197603731921832860673225663244831320614067727961896766499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (508428477769599378197603731921832860673225663244831320614067727961896766499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2542142388847996890988018659609164303366128316224156603070338639809483832495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 508428477769599378197603731921832860673225663244831320614067727961896766499 + (1916575008680697619086520034045458186212933002201646493525527626040454425 : Int) * 5) * (2542142388847996890988018659609164303366128316224156603070338639809483832495 : Int) = (518011352813002866293036332092060151604290328255839553081695366092099038624 : Int) * 5 * 508428477769599378197603731921832860673225663244831320614067727961896766499 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082E0LogY ^ 2) * q11EdgeS001G001082E0LogH3)) = N3.frac (518011352813002866293036332092060151604290328255839553081695366092099038624) (2542142388847996890988018659609164303366128316224156603070338639809483832495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2542142388847996890988018659609164303366128316224156603070338639809483832495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2542142388847996890988018659609164303366128316224156603070338639809483832495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (518011352813002866293036332092060151604290328255839553081695366092099038624 : Int) * 2542142388847996890988018659609164303366128316224156603070338639809483832495 = (518011352813002866293036332092060151604290328255839553081695366092099038624 : Int) * 2542142388847996890988018659609164303366128316224156603070338639809483832495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082E0LogY ^ 2) * q11EdgeS001G001082E0LogH3)) = q11EdgeS001G001082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082E0LogY ^ 2) 2 3 q11EdgeS001G001082E0LogH3 q11EdgeS001G001082E0LogH2 q11EdgeS001G001082E0LogH3_exact hBridge32
theorem q11EdgeS001G001082E0LogH1_exact : hsum (q11EdgeS001G001082E0LogY ^ 2) 1 5 = q11EdgeS001G001082E0LogH1 := by
  have hBridge1 : q11EdgeS001G001082E0LogY = N3.frac (-304618113765) (1894405141787) := rfl
  have hInt2 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304618113765 : Int) * (-304618113765 : Int) * (3588770841229023573553369 : Int) = (92792195233746482475225 : Int) * 1894405141787 * 1894405141787 := rfl
  have hBridge6 : (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogY) = N3.frac (92792195233746482475225) (3588770841229023573553369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E0LogY ^ 2) = (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogY) := pow_two q11EdgeS001G001082E0LogY
  have hBridge8 : (q11EdgeS001G001082E0LogY ^ 2) = N3.frac (92792195233746482475225) (3588770841229023573553369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082E0LogH1 = N3.frac (1853473742220109846866521401959360075335313481134663350241304385427663489233082300517330464546639371) (5473899887609991214807154063646400820089169962967946427478390194146740648527525516602883598123355393) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082E0LogH2 = N3.frac (518011352813002866293036332092060151604290328255839553081695366092099038624) (2542142388847996890988018659609164303366128316224156603070338639809483832495) := rfl
  have hInt19 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2542142388847996890988018659609164303366128316224156603070338639809483832495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1824633295869997071602384687882133606696389987655982142492796731382246882842508505534294532707785131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92792195233746482475225 : Int) * (518011352813002866293036332092060151604290328255839553081695366092099038624 : Int) * (1824633295869997071602384687882133606696389987655982142492796731382246882842508505534294532707785131 : Int) = (9613482116704258421378904692408822879641164492893735916169218015138868796857931661011977279618080 : Int) * 3588770841229023573553369 * 2542142388847996890988018659609164303366128316224156603070338639809483832495 := rfl
  have hBridge23 : ((q11EdgeS001G001082E0LogY ^ 2) * q11EdgeS001G001082E0LogH2) = N3.frac (9613482116704258421378904692408822879641164492893735916169218015138868796857931661011977279618080) (1824633295869997071602384687882133606696389987655982142492796731382246882842508505534294532707785131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1824633295869997071602384687882133606696389987655982142492796731382246882842508505534294532707785131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5473899887609991214807154063646400820089169962967946427478390194146740648527525516602883598123355393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1824633295869997071602384687882133606696389987655982142492796731382246882842508505534294532707785131 + (9613482116704258421378904692408822879641164492893735916169218015138868796857931661011977279618080 : Int) * 3) * (5473899887609991214807154063646400820089169962967946427478390194146740648527525516602883598123355393 : Int) = (1853473742220109846866521401959360075335313481134663350241304385427663489233082300517330464546639371 : Int) * 3 * 1824633295869997071602384687882133606696389987655982142492796731382246882842508505534294532707785131 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082E0LogY ^ 2) * q11EdgeS001G001082E0LogH2)) = N3.frac (1853473742220109846866521401959360075335313481134663350241304385427663489233082300517330464546639371) (5473899887609991214807154063646400820089169962967946427478390194146740648527525516602883598123355393) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5473899887609991214807154063646400820089169962967946427478390194146740648527525516602883598123355393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5473899887609991214807154063646400820089169962967946427478390194146740648527525516602883598123355393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1853473742220109846866521401959360075335313481134663350241304385427663489233082300517330464546639371 : Int) * 5473899887609991214807154063646400820089169962967946427478390194146740648527525516602883598123355393 = (1853473742220109846866521401959360075335313481134663350241304385427663489233082300517330464546639371 : Int) * 5473899887609991214807154063646400820089169962967946427478390194146740648527525516602883598123355393 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082E0LogY ^ 2) * q11EdgeS001G001082E0LogH2)) = q11EdgeS001G001082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082E0LogY ^ 2) 1 4 q11EdgeS001G001082E0LogH2 q11EdgeS001G001082E0LogH1 q11EdgeS001G001082E0LogH2_exact hBridge32
theorem q11EdgeS001G001082E0LogH0_exact : hsum (q11EdgeS001G001082E0LogY ^ 2) 0 6 = q11EdgeS001G001082E0LogH0 := by
  have hBridge1 : q11EdgeS001G001082E0LogY = N3.frac (-304618113765) (1894405141787) := rfl
  have hInt2 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304618113765 : Int) * (-304618113765 : Int) * (3588770841229023573553369 : Int) = (92792195233746482475225 : Int) * 1894405141787 * 1894405141787 := rfl
  have hBridge6 : (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogY) = N3.frac (92792195233746482475225) (3588770841229023573553369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E0LogY ^ 2) = (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogY) := pow_two q11EdgeS001G001082E0LogY
  have hBridge8 : (q11EdgeS001G001082E0LogY ^ 2) = N3.frac (92792195233746482475225) (3588770841229023573553369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082E0LogH0 = N3.frac (6605520067270092299645302688545635227115822800399970302252752747979288538164853849592126939612396102103961315523907252184164) (6548190768153855255166635689076486518632962781481771005173229518301815854601317564280929614019450548940274517887867413156339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082E0LogH1 = N3.frac (1853473742220109846866521401959360075335313481134663350241304385427663489233082300517330464546639371) (5473899887609991214807154063646400820089169962967946427478390194146740648527525516602883598123355393) := rfl
  have hInt19 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5473899887609991214807154063646400820089169962967946427478390194146740648527525516602883598123355393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6548190768153855255166635689076486518632962781481771005173229518301815854601317564280929614019450548940274517887867413156339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92792195233746482475225 : Int) * (1853473742220109846866521401959360075335313481134663350241304385427663489233082300517330464546639371 : Int) * (6548190768153855255166635689076486518632962781481771005173229518301815854601317564280929614019450548940274517887867413156339 : Int) = (57329299116237044478666999469148708482860018918199297079523229677472683563536285311197325592945553163686797636039839027825 : Int) * 3588770841229023573553369 * 5473899887609991214807154063646400820089169962967946427478390194146740648527525516602883598123355393 := rfl
  have hBridge23 : ((q11EdgeS001G001082E0LogY ^ 2) * q11EdgeS001G001082E0LogH1) = N3.frac (57329299116237044478666999469148708482860018918199297079523229677472683563536285311197325592945553163686797636039839027825) (6548190768153855255166635689076486518632962781481771005173229518301815854601317564280929614019450548940274517887867413156339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6548190768153855255166635689076486518632962781481771005173229518301815854601317564280929614019450548940274517887867413156339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6548190768153855255166635689076486518632962781481771005173229518301815854601317564280929614019450548940274517887867413156339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6548190768153855255166635689076486518632962781481771005173229518301815854601317564280929614019450548940274517887867413156339 + (57329299116237044478666999469148708482860018918199297079523229677472683563536285311197325592945553163686797636039839027825 : Int) * 1) * (6548190768153855255166635689076486518632962781481771005173229518301815854601317564280929614019450548940274517887867413156339 : Int) = (6605520067270092299645302688545635227115822800399970302252752747979288538164853849592126939612396102103961315523907252184164 : Int) * 1 * 6548190768153855255166635689076486518632962781481771005173229518301815854601317564280929614019450548940274517887867413156339 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082E0LogY ^ 2) * q11EdgeS001G001082E0LogH1)) = N3.frac (6605520067270092299645302688545635227115822800399970302252752747979288538164853849592126939612396102103961315523907252184164) (6548190768153855255166635689076486518632962781481771005173229518301815854601317564280929614019450548940274517887867413156339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6548190768153855255166635689076486518632962781481771005173229518301815854601317564280929614019450548940274517887867413156339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6548190768153855255166635689076486518632962781481771005173229518301815854601317564280929614019450548940274517887867413156339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6605520067270092299645302688545635227115822800399970302252752747979288538164853849592126939612396102103961315523907252184164 : Int) * 6548190768153855255166635689076486518632962781481771005173229518301815854601317564280929614019450548940274517887867413156339 = (6605520067270092299645302688545635227115822800399970302252752747979288538164853849592126939612396102103961315523907252184164 : Int) * 6548190768153855255166635689076486518632962781481771005173229518301815854601317564280929614019450548940274517887867413156339 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082E0LogY ^ 2) * q11EdgeS001G001082E0LogH1)) = q11EdgeS001G001082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082E0LogY ^ 2) 0 5 q11EdgeS001G001082E0LogH1 q11EdgeS001G001082E0LogH0 q11EdgeS001G001082E0LogH1_exact hBridge32
theorem q11EdgeS001G001082E0LogP0_exact : (q11EdgeS001G001082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G001082E0LogP0 := by
  have hBridge1 : q11EdgeS001G001082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G001082E0LogP1_exact : (q11EdgeS001G001082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G001082E0LogP1 := by
  have hBridge1 : q11EdgeS001G001082E0LogP1 = N3.frac (92792195233746482475225) (3588770841229023573553369) := rfl
  have hBridge2 : q11EdgeS001G001082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082E0LogY = N3.frac (-304618113765) (1894405141787) := rfl
  have hInt4 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304618113765 : Int) * (-304618113765 : Int) * (3588770841229023573553369 : Int) = (92792195233746482475225 : Int) * 1894405141787 * 1894405141787 := rfl
  have hBridge8 : (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogY) = N3.frac (92792195233746482475225) (3588770841229023573553369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082E0LogY ^ 2) = (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogY) := pow_two q11EdgeS001G001082E0LogY
  have hBridge10 : (q11EdgeS001G001082E0LogY ^ 2) = N3.frac (92792195233746482475225) (3588770841229023573553369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92792195233746482475225 : Int) * (3588770841229023573553369 : Int) = (92792195233746482475225 : Int) * 1 * 3588770841229023573553369 := rfl
  have hBridge15 : (q11EdgeS001G001082E0LogP0 * (q11EdgeS001G001082E0LogY ^ 2)) = N3.frac (92792195233746482475225) (3588770841229023573553369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92792195233746482475225 : Int) * 3588770841229023573553369 = (92792195233746482475225 : Int) * 3588770841229023573553369 := rfl
  have hBridge19 : (q11EdgeS001G001082E0LogP0 * (q11EdgeS001G001082E0LogY ^ 2)) = q11EdgeS001G001082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082E0LogY ^ 2) 0 q11EdgeS001G001082E0LogP0 q11EdgeS001G001082E0LogP1 q11EdgeS001G001082E0LogP0_exact hBridge19
theorem q11EdgeS001G001082E0LogP2_exact : (q11EdgeS001G001082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G001082E0LogP2 := by
  have hBridge1 : q11EdgeS001G001082E0LogP2 = N3.frac (8610391496297723419447739807290668042738800625) (12879276150855673526392350646269813420441091250161) := rfl
  have hBridge2 : q11EdgeS001G001082E0LogP1 = N3.frac (92792195233746482475225) (3588770841229023573553369) := rfl
  have hBridge3 : q11EdgeS001G001082E0LogY = N3.frac (-304618113765) (1894405141787) := rfl
  have hInt4 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304618113765 : Int) * (-304618113765 : Int) * (3588770841229023573553369 : Int) = (92792195233746482475225 : Int) * 1894405141787 * 1894405141787 := rfl
  have hBridge8 : (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogY) = N3.frac (92792195233746482475225) (3588770841229023573553369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082E0LogY ^ 2) = (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogY) := pow_two q11EdgeS001G001082E0LogY
  have hBridge10 : (q11EdgeS001G001082E0LogY ^ 2) = N3.frac (92792195233746482475225) (3588770841229023573553369) := hBridge9.trans hBridge8
  have hInt11 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12879276150855673526392350646269813420441091250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92792195233746482475225 : Int) * (92792195233746482475225 : Int) * (12879276150855673526392350646269813420441091250161 : Int) = (8610391496297723419447739807290668042738800625 : Int) * 3588770841229023573553369 * 3588770841229023573553369 := rfl
  have hBridge15 : (q11EdgeS001G001082E0LogP1 * (q11EdgeS001G001082E0LogY ^ 2)) = N3.frac (8610391496297723419447739807290668042738800625) (12879276150855673526392350646269813420441091250161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12879276150855673526392350646269813420441091250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12879276150855673526392350646269813420441091250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8610391496297723419447739807290668042738800625 : Int) * 12879276150855673526392350646269813420441091250161 = (8610391496297723419447739807290668042738800625 : Int) * 12879276150855673526392350646269813420441091250161 := rfl
  have hBridge19 : (q11EdgeS001G001082E0LogP1 * (q11EdgeS001G001082E0LogY ^ 2)) = q11EdgeS001G001082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082E0LogY ^ 2) 1 q11EdgeS001G001082E0LogP1 q11EdgeS001G001082E0LogP2 q11EdgeS001G001082E0LogP1_exact hBridge19
theorem q11EdgeS001G001082E0LogP3_exact : (q11EdgeS001G001082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G001082E0LogP3 := by
  have hBridge1 : q11EdgeS001G001082E0LogP3 = N3.frac (798977128763448854587643637240383265514690878000849886603697777015625) (46220770706327216199782157447439350970293242113166483692187975269263342409) := rfl
  have hBridge2 : q11EdgeS001G001082E0LogP2 = N3.frac (8610391496297723419447739807290668042738800625) (12879276150855673526392350646269813420441091250161) := rfl
  have hBridge3 : q11EdgeS001G001082E0LogY = N3.frac (-304618113765) (1894405141787) := rfl
  have hInt4 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304618113765 : Int) * (-304618113765 : Int) * (3588770841229023573553369 : Int) = (92792195233746482475225 : Int) * 1894405141787 * 1894405141787 := rfl
  have hBridge8 : (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogY) = N3.frac (92792195233746482475225) (3588770841229023573553369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082E0LogY ^ 2) = (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogY) := pow_two q11EdgeS001G001082E0LogY
  have hBridge10 : (q11EdgeS001G001082E0LogY ^ 2) = N3.frac (92792195233746482475225) (3588770841229023573553369) := hBridge9.trans hBridge8
  have hInt11 : (12879276150855673526392350646269813420441091250161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46220770706327216199782157447439350970293242113166483692187975269263342409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8610391496297723419447739807290668042738800625 : Int) * (92792195233746482475225 : Int) * (46220770706327216199782157447439350970293242113166483692187975269263342409 : Int) = (798977128763448854587643637240383265514690878000849886603697777015625 : Int) * 12879276150855673526392350646269813420441091250161 * 3588770841229023573553369 := rfl
  have hBridge15 : (q11EdgeS001G001082E0LogP2 * (q11EdgeS001G001082E0LogY ^ 2)) = N3.frac (798977128763448854587643637240383265514690878000849886603697777015625) (46220770706327216199782157447439350970293242113166483692187975269263342409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46220770706327216199782157447439350970293242113166483692187975269263342409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46220770706327216199782157447439350970293242113166483692187975269263342409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (798977128763448854587643637240383265514690878000849886603697777015625 : Int) * 46220770706327216199782157447439350970293242113166483692187975269263342409 = (798977128763448854587643637240383265514690878000849886603697777015625 : Int) * 46220770706327216199782157447439350970293242113166483692187975269263342409 := rfl
  have hBridge19 : (q11EdgeS001G001082E0LogP2 * (q11EdgeS001G001082E0LogY ^ 2)) = q11EdgeS001G001082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082E0LogY ^ 2) 2 q11EdgeS001G001082E0LogP2 q11EdgeS001G001082E0LogP3 q11EdgeS001G001082E0LogP2_exact hBridge19
theorem q11EdgeS001G001082E0LogP4_exact : (q11EdgeS001G001082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G001082E0LogP4 := by
  have hBridge1 : q11EdgeS001G001082E0LogP4 = N3.frac (74138841719516148414034358940720148644412695469468122247867038347567563976740078863500390625) (165875754169999733782034971625648509699671817059634740226617884671113352985682591412208593882525921) := rfl
  have hBridge2 : q11EdgeS001G001082E0LogP3 = N3.frac (798977128763448854587643637240383265514690878000849886603697777015625) (46220770706327216199782157447439350970293242113166483692187975269263342409) := rfl
  have hBridge3 : q11EdgeS001G001082E0LogY = N3.frac (-304618113765) (1894405141787) := rfl
  have hInt4 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304618113765 : Int) * (-304618113765 : Int) * (3588770841229023573553369 : Int) = (92792195233746482475225 : Int) * 1894405141787 * 1894405141787 := rfl
  have hBridge8 : (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogY) = N3.frac (92792195233746482475225) (3588770841229023573553369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082E0LogY ^ 2) = (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogY) := pow_two q11EdgeS001G001082E0LogY
  have hBridge10 : (q11EdgeS001G001082E0LogY ^ 2) = N3.frac (92792195233746482475225) (3588770841229023573553369) := hBridge9.trans hBridge8
  have hInt11 : (46220770706327216199782157447439350970293242113166483692187975269263342409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (165875754169999733782034971625648509699671817059634740226617884671113352985682591412208593882525921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (798977128763448854587643637240383265514690878000849886603697777015625 : Int) * (92792195233746482475225 : Int) * (165875754169999733782034971625648509699671817059634740226617884671113352985682591412208593882525921 : Int) = (74138841719516148414034358940720148644412695469468122247867038347567563976740078863500390625 : Int) * 46220770706327216199782157447439350970293242113166483692187975269263342409 * 3588770841229023573553369 := rfl
  have hBridge15 : (q11EdgeS001G001082E0LogP3 * (q11EdgeS001G001082E0LogY ^ 2)) = N3.frac (74138841719516148414034358940720148644412695469468122247867038347567563976740078863500390625) (165875754169999733782034971625648509699671817059634740226617884671113352985682591412208593882525921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (165875754169999733782034971625648509699671817059634740226617884671113352985682591412208593882525921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (165875754169999733782034971625648509699671817059634740226617884671113352985682591412208593882525921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74138841719516148414034358940720148644412695469468122247867038347567563976740078863500390625 : Int) * 165875754169999733782034971625648509699671817059634740226617884671113352985682591412208593882525921 = (74138841719516148414034358940720148644412695469468122247867038347567563976740078863500390625 : Int) * 165875754169999733782034971625648509699671817059634740226617884671113352985682591412208593882525921 := rfl
  have hBridge19 : (q11EdgeS001G001082E0LogP3 * (q11EdgeS001G001082E0LogY ^ 2)) = q11EdgeS001G001082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082E0LogY ^ 2) 3 q11EdgeS001G001082E0LogP3 q11EdgeS001G001082E0LogP4 q11EdgeS001G001082E0LogP3_exact hBridge19
theorem q11EdgeS001G001082E0LogP5_exact : (q11EdgeS001G001082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G001082E0LogP5 := by
  have hBridge1 : q11EdgeS001G001082E0LogP5 = N3.frac (6879505875241171216008378461654769933019388018230771707574451747482807784950265497813025483043250367126504384765625) (595290069832168659560603244461498774421178434680161000470293592572892350418301596752811783092677322630934047080715219377849) := rfl
  have hBridge2 : q11EdgeS001G001082E0LogP4 = N3.frac (74138841719516148414034358940720148644412695469468122247867038347567563976740078863500390625) (165875754169999733782034971625648509699671817059634740226617884671113352985682591412208593882525921) := rfl
  have hBridge3 : q11EdgeS001G001082E0LogY = N3.frac (-304618113765) (1894405141787) := rfl
  have hInt4 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304618113765 : Int) * (-304618113765 : Int) * (3588770841229023573553369 : Int) = (92792195233746482475225 : Int) * 1894405141787 * 1894405141787 := rfl
  have hBridge8 : (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogY) = N3.frac (92792195233746482475225) (3588770841229023573553369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082E0LogY ^ 2) = (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogY) := pow_two q11EdgeS001G001082E0LogY
  have hBridge10 : (q11EdgeS001G001082E0LogY ^ 2) = N3.frac (92792195233746482475225) (3588770841229023573553369) := hBridge9.trans hBridge8
  have hInt11 : (165875754169999733782034971625648509699671817059634740226617884671113352985682591412208593882525921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (595290069832168659560603244461498774421178434680161000470293592572892350418301596752811783092677322630934047080715219377849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74138841719516148414034358940720148644412695469468122247867038347567563976740078863500390625 : Int) * (92792195233746482475225 : Int) * (595290069832168659560603244461498774421178434680161000470293592572892350418301596752811783092677322630934047080715219377849 : Int) = (6879505875241171216008378461654769933019388018230771707574451747482807784950265497813025483043250367126504384765625 : Int) * 165875754169999733782034971625648509699671817059634740226617884671113352985682591412208593882525921 * 3588770841229023573553369 := rfl
  have hBridge15 : (q11EdgeS001G001082E0LogP4 * (q11EdgeS001G001082E0LogY ^ 2)) = N3.frac (6879505875241171216008378461654769933019388018230771707574451747482807784950265497813025483043250367126504384765625) (595290069832168659560603244461498774421178434680161000470293592572892350418301596752811783092677322630934047080715219377849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (595290069832168659560603244461498774421178434680161000470293592572892350418301596752811783092677322630934047080715219377849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595290069832168659560603244461498774421178434680161000470293592572892350418301596752811783092677322630934047080715219377849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6879505875241171216008378461654769933019388018230771707574451747482807784950265497813025483043250367126504384765625 : Int) * 595290069832168659560603244461498774421178434680161000470293592572892350418301596752811783092677322630934047080715219377849 = (6879505875241171216008378461654769933019388018230771707574451747482807784950265497813025483043250367126504384765625 : Int) * 595290069832168659560603244461498774421178434680161000470293592572892350418301596752811783092677322630934047080715219377849 := rfl
  have hBridge19 : (q11EdgeS001G001082E0LogP4 * (q11EdgeS001G001082E0LogY ^ 2)) = q11EdgeS001G001082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082E0LogY ^ 2) 4 q11EdgeS001G001082E0LogP4 q11EdgeS001G001082E0LogP5 q11EdgeS001G001082E0LogP4_exact hBridge19
theorem q11EdgeS001G001082E0LogP6_exact : (q11EdgeS001G001082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G001082E0LogP6 := by
  have hBridge1 : q11EdgeS001G001082E0LogP6 = N3.frac (638364452287084731009504428710775573368828016570878951763264925324894792913550608286692768845281803136129646879784408911107284531494140625) (2136359644686876108318946643497568852854318186275659366956847605498217565812450887235867555262776464733738166920613985864875614137411115266377923281) := rfl
  have hBridge2 : q11EdgeS001G001082E0LogP5 = N3.frac (6879505875241171216008378461654769933019388018230771707574451747482807784950265497813025483043250367126504384765625) (595290069832168659560603244461498774421178434680161000470293592572892350418301596752811783092677322630934047080715219377849) := rfl
  have hBridge3 : q11EdgeS001G001082E0LogY = N3.frac (-304618113765) (1894405141787) := rfl
  have hInt4 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304618113765 : Int) * (-304618113765 : Int) * (3588770841229023573553369 : Int) = (92792195233746482475225 : Int) * 1894405141787 * 1894405141787 := rfl
  have hBridge8 : (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogY) = N3.frac (92792195233746482475225) (3588770841229023573553369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082E0LogY ^ 2) = (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogY) := pow_two q11EdgeS001G001082E0LogY
  have hBridge10 : (q11EdgeS001G001082E0LogY ^ 2) = N3.frac (92792195233746482475225) (3588770841229023573553369) := hBridge9.trans hBridge8
  have hInt11 : (595290069832168659560603244461498774421178434680161000470293592572892350418301596752811783092677322630934047080715219377849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2136359644686876108318946643497568852854318186275659366956847605498217565812450887235867555262776464733738166920613985864875614137411115266377923281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6879505875241171216008378461654769933019388018230771707574451747482807784950265497813025483043250367126504384765625 : Int) * (92792195233746482475225 : Int) * (2136359644686876108318946643497568852854318186275659366956847605498217565812450887235867555262776464733738166920613985864875614137411115266377923281 : Int) = (638364452287084731009504428710775573368828016570878951763264925324894792913550608286692768845281803136129646879784408911107284531494140625 : Int) * 595290069832168659560603244461498774421178434680161000470293592572892350418301596752811783092677322630934047080715219377849 * 3588770841229023573553369 := rfl
  have hBridge15 : (q11EdgeS001G001082E0LogP5 * (q11EdgeS001G001082E0LogY ^ 2)) = N3.frac (638364452287084731009504428710775573368828016570878951763264925324894792913550608286692768845281803136129646879784408911107284531494140625) (2136359644686876108318946643497568852854318186275659366956847605498217565812450887235867555262776464733738166920613985864875614137411115266377923281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2136359644686876108318946643497568852854318186275659366956847605498217565812450887235867555262776464733738166920613985864875614137411115266377923281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2136359644686876108318946643497568852854318186275659366956847605498217565812450887235867555262776464733738166920613985864875614137411115266377923281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (638364452287084731009504428710775573368828016570878951763264925324894792913550608286692768845281803136129646879784408911107284531494140625 : Int) * 2136359644686876108318946643497568852854318186275659366956847605498217565812450887235867555262776464733738166920613985864875614137411115266377923281 = (638364452287084731009504428710775573368828016570878951763264925324894792913550608286692768845281803136129646879784408911107284531494140625 : Int) * 2136359644686876108318946643497568852854318186275659366956847605498217565812450887235867555262776464733738166920613985864875614137411115266377923281 := rfl
  have hBridge19 : (q11EdgeS001G001082E0LogP5 * (q11EdgeS001G001082E0LogY ^ 2)) = q11EdgeS001G001082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082E0LogY ^ 2) 5 q11EdgeS001G001082E0LogP5 q11EdgeS001G001082E0LogP6 q11EdgeS001G001082E0LogP5_exact hBridge19
def q11EdgeS001G001082E0LogPositive : QI := ⟨((1929674041815 : Rat) / 1099511627776), ((964837021017 : Rat) / 549755813888)⟩
theorem q11EdgeS001G001082E0LogPositive_exact : logPos q11EdgeS001G001082E0LogArgument q11EdgeS001G001082E0LogK = q11EdgeS001G001082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G001082E0LogArgument q11EdgeS001G001082E0LogK q11EdgeS001G001082E0LogDown q11EdgeS001G001082E0LogUp q11EdgeS001G001082E0LogY q11EdgeS001G001082E0LogH0 q11EdgeS001G001082E0LogP6 q11EdgeS001G001082E0LogPositive
    q11EdgeS001G001082E0LogDown_exact q11EdgeS001G001082E0LogUp_exact q11EdgeS001G001082E0LogY_exact q11EdgeS001G001082E0LogH0_exact q11EdgeS001G001082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082E0LogDown = N3.frac (794893514011) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G001082E0LogUp = N3.frac (198723378503) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G001082E0LogY = N3.frac (-304618113765) (1894405141787) := rfl
  have hBridge7 : q11EdgeS001G001082E0LogH0 = N3.frac (6605520067270092299645302688545635227115822800399970302252752747979288538164853849592126939612396102103961315523907252184164) (6548190768153855255166635689076486518632962781481771005173229518301815854601317564280929614019450548940274517887867413156339) := rfl
  have hBridge8 : q11EdgeS001G001082E0LogP6 = N3.frac (638364452287084731009504428710775573368828016570878951763264925324894792913550608286692768845281803136129646879784408911107284531494140625) (2136359644686876108318946643497568852854318186275659366956847605498217565812450887235867555262776464733738166920613985864875614137411115266377923281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (794893514011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794893514010 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G001082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1894405141787 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1894405141786 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-304618113765 : Int) * 1 < (0 : Int) * 1894405141787 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304618113764 rfl
  have hBridge16 : q11EdgeS001G001082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G001082E0LogY) = N3.frac (304618113765) (1894405141787) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-304618113765) (1894405141787))
  have hInt18 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6548190768153855255166635689076486518632962781481771005173229518301815854601317564280929614019450548940274517887867413156339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12404926260592828608894625546876715890418671875464868299011057376115245175495573576718627952146684400141035730654068534587491292492837793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-304618113765 : Int) * (6605520067270092299645302688545635227115822800399970302252752747979288538164853849592126939612396102103961315523907252184164 : Int) * (12404926260592828608894625546876715890418671875464868299011057376115245175495573576718627952146684400141035730654068534587491292492837793 : Int) = (-2012161063328671429115403283527254674007759322643819041034250472368371289782461994279652722939170160834947043869420639923144214083417460 : Int) * 1894405141787 * 6548190768153855255166635689076486518632962781481771005173229518301815854601317564280929614019450548940274517887867413156339 := rfl
  have hBridge22 : (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogH0) = N3.frac (-2012161063328671429115403283527254674007759322643819041034250472368371289782461994279652722939170160834947043869420639923144214083417460) (12404926260592828608894625546876715890418671875464868299011057376115245175495573576718627952146684400141035730654068534587491292492837793) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12404926260592828608894625546876715890418671875464868299011057376115245175495573576718627952146684400141035730654068534587491292492837793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12404926260592828608894625546876715890418671875464868299011057376115245175495573576718627952146684400141035730654068534587491292492837793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2012161063328671429115403283527254674007759322643819041034250472368371289782461994279652722939170160834947043869420639923144214083417460 : Int) * (12404926260592828608894625546876715890418671875464868299011057376115245175495573576718627952146684400141035730654068534587491292492837793 : Int) = (-4024322126657342858230806567054509348015518645287638082068500944736742579564923988559305445878340321669894087738841279846288428166834920 : Int) * 1 * 12404926260592828608894625546876715890418671875464868299011057376115245175495573576718627952146684400141035730654068534587491292492837793 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogH0)) = N3.frac (-4024322126657342858230806567054509348015518645287638082068500944736742579564923988559305445878340321669894087738841279846288428166834920) (12404926260592828608894625546876715890418671875464868299011057376115245175495573576718627952146684400141035730654068534587491292492837793) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2136359644686876108318946643497568852854318186275659366956847605498217565812450887235867555262776464733738166920613985864875614137411115266377923281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4047130695601066475198056886393499664281279583326753160526801550804402288538710026884037624539533106717203857307779211065444901623101005517312470027069413243147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304618113765 : Int) * (638364452287084731009504428710775573368828016570878951763264925324894792913550608286692768845281803136129646879784408911107284531494140625 : Int) * (4047130695601066475198056886393499664281279583326753160526801550804402288538710026884037624539533106717203857307779211065444901623101005517312470027069413243147 : Int) = (194457375350319091030847643361290365889848757056507309714266182370453031614396075005160729595714899991205874555015444352356958571534906854337158203125 : Int) * 1894405141787 * 2136359644686876108318946643497568852854318186275659366956847605498217565812450887235867555262776464733738166920613985864875614137411115266377923281 := rfl
  have hBridge32 : ((-q11EdgeS001G001082E0LogY) * q11EdgeS001G001082E0LogP6) = N3.frac (194457375350319091030847643361290365889848757056507309714266182370453031614396075005160729595714899991205874555015444352356958571534906854337158203125) (4047130695601066475198056886393499664281279583326753160526801550804402288538710026884037624539533106717203857307779211065444901623101005517312470027069413243147) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1894405141787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-304618113765 : Int) * (-304618113765 : Int) * (3588770841229023573553369 : Int) = (92792195233746482475225 : Int) * 1894405141787 * 1894405141787 := rfl
  have hBridge37 : (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogY) = N3.frac (92792195233746482475225) (3588770841229023573553369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G001082E0LogY ^ 2) = (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogY) := pow_two q11EdgeS001G001082E0LogY
  have hBridge39 : (q11EdgeS001G001082E0LogY ^ 2) = N3.frac (92792195233746482475225) (3588770841229023573553369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3588770841229023573553369 - (92792195233746482475225 : Int) * 1) * (3588770841229023573553369 : Int) = (3495978645995277091078144 : Int) * 1 * 3588770841229023573553369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G001082E0LogY ^ 2)) = N3.frac (3495978645995277091078144) (3588770841229023573553369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4047130695601066475198056886393499664281279583326753160526801550804402288538710026884037624539533106717203857307779211065444901623101005517312470027069413243147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3588770841229023573553369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3942487028379870252774761538016584621752640048333798511265199663103890929360345152986614651473799820522785056391690546980125036112137499083985194682950952681472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3495978645995277091078144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (194457375350319091030847643361290365889848757056507309714266182370453031614396075005160729595714899991205874555015444352356958571534906854337158203125 : Int) * 3588770841229023573553369 * (3942487028379870252774761538016584621752640048333798511265199663103890929360345152986614651473799820522785056391690546980125036112137499083985194682950952681472 : Int) = (194457375350319091030847643361290365889848757056507309714266182370453031614396075005160729595714899991205874555015444352356958571534906854337158203125 : Int) * 4047130695601066475198056886393499664281279583326753160526801550804402288538710026884037624539533106717203857307779211065444901623101005517312470027069413243147 * (3495978645995277091078144 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G001082E0LogY) * q11EdgeS001G001082E0LogP6) / ((1 : Rat) - (q11EdgeS001G001082E0LogY ^ 2))) = N3.frac (194457375350319091030847643361290365889848757056507309714266182370453031614396075005160729595714899991205874555015444352356958571534906854337158203125) (3942487028379870252774761538016584621752640048333798511265199663103890929360345152986614651473799820522785056391690546980125036112137499083985194682950952681472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3942487028379870252774761538016584621752640048333798511265199663103890929360345152986614651473799820522785056391690546980125036112137499083985194682950952681472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1971243514189935126387380769008292310876320024166899255632599831551945464680172576493307325736899910261392528195845273490062518056068749541992597341475476340736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (194457375350319091030847643361290365889848757056507309714266182370453031614396075005160729595714899991205874555015444352356958571534906854337158203125 : Int) * (1971243514189935126387380769008292310876320024166899255632599831551945464680172576493307325736899910261392528195845273490062518056068749541992597341475476340736 : Int) = (194457375350319091030847643361290365889848757056507309714266182370453031614396075005160729595714899991205874555015444352356958571534906854337158203125 : Int) * 1 * 3942487028379870252774761538016584621752640048333798511265199663103890929360345152986614651473799820522785056391690546980125036112137499083985194682950952681472 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G001082E0LogY) * q11EdgeS001G001082E0LogP6) / ((1 : Rat) - (q11EdgeS001G001082E0LogY ^ 2)))) = N3.frac (194457375350319091030847643361290365889848757056507309714266182370453031614396075005160729595714899991205874555015444352356958571534906854337158203125) (1971243514189935126387380769008292310876320024166899255632599831551945464680172576493307325736899910261392528195845273490062518056068749541992597341475476340736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G001082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G001082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G001082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G001082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((198723378503 : Int) * 1099511627776 - (794893514011 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G001082E0LogUp - q11EdgeS001G001082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (794893514011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (794893514011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (794893514011 : Int) = (1 : Int) * 1099511627776 * (794893514011 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G001082E0LogUp - q11EdgeS001G001082E0LogDown) / q11EdgeS001G001082E0LogDown) = N3.frac (1) (794893514011) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (12404926260592828608894625546876715890418671875464868299011057376115245175495573576718627952146684400141035730654068534587491292492837793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1971243514189935126387380769008292310876320024166899255632599831551945464680172576493307325736899910261392528195845273490062518056068749541992597341475476340736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (21683678656089286390261188459091215419639520265835891811958598147071400111481898341426380583105899012875317810154298008390687698616756244961918570756230239748096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4024322126657342858230806567054509348015518645287638082068500944736742579564923988559305445878340321669894087738841279846288428166834920 : Int) * 1971243514189935126387380769008292310876320024166899255632599831551945464680172576493307325736899910261392528195845273490062518056068749541992597341475476340736 - (194457375350319091030847643361290365889848757056507309714266182370453031614396075005160729595714899991205874555015444352356958571534906854337158203125 : Int) * 12404926260592828608894625546876715890418671875464868299011057376115245175495573576718627952146684400141035730654068534587491292492837793) * (21683678656089286390261188459091215419639520265835891811958598147071400111481898341426380583105899012875317810154298008390687698616756244961918570756230239748096 : Int) = (-7034472111839216871153056312111033676259405506401342435636431760637573645232326101899495705021680654511169564987804083808408961721059676519604817790452174228615 : Int) * 12404926260592828608894625546876715890418671875464868299011057376115245175495573576718627952146684400141035730654068534587491292492837793 * 1971243514189935126387380769008292310876320024166899255632599831551945464680172576493307325736899910261392528195845273490062518056068749541992597341475476340736 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082E0LogY) * q11EdgeS001G001082E0LogP6) / ((1 : Rat) - (q11EdgeS001G001082E0LogY ^ 2))))) = N3.frac (-7034472111839216871153056312111033676259405506401342435636431760637573645232326101899495705021680654511169564987804083808408961721059676519604817790452174228615) (21683678656089286390261188459091215419639520265835891811958598147071400111481898341426380583105899012875317810154298008390687698616756244961918570756230239748096) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G001082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (21683678656089286390261188459091215419639520265835891811958598147071400111481898341426380583105899012875317810154298008390687698616756244961918570756230239748096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10339583709759371943598360280557258329219589360158868700007723878417682700863789721215429584076833254277857689931057933993667458828333017807921681764712448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7034472111839216871153056312111033676259405506401342435636431760637573645232326101899495705021680654511169564987804083808408961721059676519604817790452174228615 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 21683678656089286390261188459091215419639520265835891811958598147071400111481898341426380583105899012875317810154298008390687698616756244961918570756230239748096) * (10339583709759371943598360280557258329219589360158868700007723878417682700863789721215429584076833254277857689931057933993667458828333017807921681764712448000000000000000000000 : Int) = (18146262198481198149137903698164184035274260022344404145555928988897136284499234338171502358861803687146979163683009671461884201246202114190459266565174019126845458095817146573 : Int) * 21683678656089286390261188459091215419639520265835891811958598147071400111481898341426380583105899012875317810154298008390687698616756244961918570756230239748096 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082E0LogY) * q11EdgeS001G001082E0LogP6) / ((1 : Rat) - (q11EdgeS001G001082E0LogY ^ 2))))) + ((q11EdgeS001G001082E0LogK : Rat) * L2.lo)) = N3.frac (18146262198481198149137903698164184035274260022344404145555928988897136284499234338171502358861803687146979163683009671461884201246202114190459266565174019126845458095817146573) (10339583709759371943598360280557258329219589360158868700007723878417682700863789721215429584076833254277857689931057933993667458828333017807921681764712448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (12404926260592828608894625546876715890418671875464868299011057376115245175495573576718627952146684400141035730654068534587491292492837793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1971243514189935126387380769008292310876320024166899255632599831551945464680172576493307325736899910261392528195845273490062518056068749541992597341475476340736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (21683678656089286390261188459091215419639520265835891811958598147071400111481898341426380583105899012875317810154298008390687698616756244961918570756230239748096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4024322126657342858230806567054509348015518645287638082068500944736742579564923988559305445878340321669894087738841279846288428166834920 : Int) * 1971243514189935126387380769008292310876320024166899255632599831551945464680172576493307325736899910261392528195845273490062518056068749541992597341475476340736 + (194457375350319091030847643361290365889848757056507309714266182370453031614396075005160729595714899991205874555015444352356958571534906854337158203125 : Int) * 12404926260592828608894625546876715890418671875464868299011057376115245175495573576718627952146684400141035730654068534587491292492837793) * (21683678656089286390261188459091215419639520265835891811958598147071400111481898341426380583105899012875317810154298008390687698616756244961918570756230239748096 : Int) = (-7034472107561154613446036309432385522311017456824669780393270946923717633082359406382782054908144603405441765181274843598069185969206587945836866995034693759865 : Int) * 12404926260592828608894625546876715890418671875464868299011057376115245175495573576718627952146684400141035730654068534587491292492837793 * 1971243514189935126387380769008292310876320024166899255632599831551945464680172576493307325736899910261392528195845273490062518056068749541992597341475476340736 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082E0LogY) * q11EdgeS001G001082E0LogP6) / ((1 : Rat) - (q11EdgeS001G001082E0LogY ^ 2))))) = N3.frac (-7034472107561154613446036309432385522311017456824669780393270946923717633082359406382782054908144603405441765181274843598069185969206587945836866995034693759865) (21683678656089286390261188459091215419639520265835891811958598147071400111481898341426380583105899012875317810154298008390687698616756244961918570756230239748096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (21683678656089286390261188459091215419639520265835891811958598147071400111481898341426380583105899012875317810154298008390687698616756244961918570756230239748096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (794893514011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (21683678656089286390261188459091215419639520265835891811958598147071400111481898341426380583105899012875317810154298008390687698616756244961918570756230239748096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7034472107561154613446036309432385522311017456824669780393270946923717633082359406382782054908144603405441765181274843598069185969206587945836866995034693759865 : Int) * 794893514011 + (1 : Int) * 21683678656089286390261188459091215419639520265835891811958598147071400111481898341426380583105899012875317810154298008390687698616756244961918570756230239748096) * (21683678656089286390261188459091215419639520265835891811958598147071400111481898341426380583105899012875317810154298008390687698616756244961918570756230239748096 : Int) = (-7034472107533875892115584969939349699496808632661735142081398130723423417109088597010225117126503257332629496384634010957697121177963876930442814573828771083129 : Int) * 21683678656089286390261188459091215419639520265835891811958598147071400111481898341426380583105899012875317810154298008390687698616756244961918570756230239748096 * 794893514011 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082E0LogY) * q11EdgeS001G001082E0LogP6) / ((1 : Rat) - (q11EdgeS001G001082E0LogY ^ 2))))) + ((q11EdgeS001G001082E0LogUp - q11EdgeS001G001082E0LogDown) / q11EdgeS001G001082E0LogDown)) = N3.frac (-7034472107533875892115584969939349699496808632661735142081398130723423417109088597010225117126503257332629496384634010957697121177963876930442814573828771083129) (21683678656089286390261188459091215419639520265835891811958598147071400111481898341426380583105899012875317810154298008390687698616756244961918570756230239748096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G001082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (21683678656089286390261188459091215419639520265835891811958598147071400111481898341426380583105899012875317810154298008390687698616756244961918570756230239748096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10339583709759371943598360280557258329219589360158868700007723878417682700863789721215429584076833254277857689931057933993667458828333017807921681764712448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7034472107533875892115584969939349699496808632661735142081398130723423417109088597010225117126503257332629496384634010957697121177963876930442814573828771083129 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 21683678656089286390261188459091215419639520265835891811958598147071400111481898341426380583105899012875317810154298008390687698616756244961918570756230239748096) * (10339583709759371943598360280557258329219589360158868700007723878417682700863789721215429584076833254277857689931057933993667458828333017807921681764712448000000000000000000000 : Int) = (18146262200534144706708610245968039853037293144939657584416799441163666275438905520484698916969953736453285626138991769988523087685315108200590180448609111995827656673826127667 : Int) * 21683678656089286390261188459091215419639520265835891811958598147071400111481898341426380583105899012875317810154298008390687698616756244961918570756230239748096 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082E0LogY) * q11EdgeS001G001082E0LogP6) / ((1 : Rat) - (q11EdgeS001G001082E0LogY ^ 2))))) + ((q11EdgeS001G001082E0LogUp - q11EdgeS001G001082E0LogDown) / q11EdgeS001G001082E0LogDown)) + ((q11EdgeS001G001082E0LogK : Rat) * L2.hi)) = N3.frac (18146262200534144706708610245968039853037293144939657584416799441163666275438905520484698916969953736453285626138991769988523087685315108200590180448609111995827656673826127667) (10339583709759371943598360280557258329219589360158868700007723878417682700863789721215429584076833254277857689931057933993667458828333017807921681764712448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10339583709759371943598360280557258329219589360158868700007723878417682700863789721215429584076833254277857689931057933993667458828333017807921681764712448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1929674041815 : Int) * 10339583709759371943598360280557258329219589360158868700007723878417682700863789721215429584076833254277857689931057933993667458828333017807921681764712448000000000000000000000 ≤ (18146262198481198149137903698164184035274260022344404145555928988897136284499234338171502358861803687146979163683009671461884201246202114190459266565174019126845458095817146573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6259452410054808679350130846994924469444038903202660845418723052631081072592550200498279398180422033617514955323501759919775599215893694212726789458994730924308205330810011648 rfl
  have hInt115 : (18146262198481198149137903698164184035274260022344404145555928988897136284499234338171502358861803687146979163683009671461884201246202114190459266565174019126845458095817146573 : Int) * 1099511627776 < ((1929674041815 : Int)+1) * 10339583709759371943598360280557258329219589360158868700007723878417682700863789721215429584076833254277857689931057933993667458828333017807921681764712448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4080131299704563264248229433562333859775550456956207854589000825786601628271239520717150185896411220660342734607556174073891859612439323595194892305717717075691794669189988351 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082E0LogY) * q11EdgeS001G001082E0LogP6) / ((1 : Rat) - (q11EdgeS001G001082E0LogY ^ 2))))) + ((q11EdgeS001G001082E0LogK : Rat) * L2.lo))) = N3.frac (1929674041815) 1099511627776 := root129_rdn_cert (1929674041815 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10339583709759371943598360280557258329219589360158868700007723878417682700863789721215429584076833254277857689931057933993667458828333017807921681764712448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1929674042034 : Int)-1) * 10339583709759371943598360280557258329219589360158868700007723878417682700863789721215429584076833254277857689931057933993667458828333017807921681764712448000000000000000000000 < (18146262200534144706708610245968039853037293144939657584416799441163666275438905520484698916969953736453285626138991769988523087685315108200590180448609111995827656673826127667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9468814934214977565146657843352772363284832561746650407568616498776645763667599626867261834262450758329646450094005476109409932311274770919996647568028125798235525141959278591 rfl
  have hInt119 : (18146262200534144706708610245968039853037293144939657584416799441163666275438905520484698916969953736453285626138991769988523087685315108200590180448609111995827656673826127667 : Int) * 1099511627776 ≤ (1929674042034 : Int) * 10339583709759371943598360280557258329219589360158868700007723878417682700863789721215429584076833254277857689931057933993667458828333017807921681764712448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 870768775544394378451702437204485965934756798412218292439107379641036937196190094348167749814382495948211239837052457884257526517058246887925034196684322201764474858040721408 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082E0LogY) * q11EdgeS001G001082E0LogP6) / ((1 : Rat) - (q11EdgeS001G001082E0LogY ^ 2))))) + ((q11EdgeS001G001082E0LogUp - q11EdgeS001G001082E0LogDown) / q11EdgeS001G001082E0LogDown)) + ((q11EdgeS001G001082E0LogK : Rat) * L2.hi))) = N3.frac (1929674042034) 1099511627776 := root129_rup_cert (1929674042034 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G001082E0LogPositive.lo = N3.frac (1929674041815) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G001082E0LogPositive.hi = N3.frac (964837021017) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1929674041815 : Int) * 1099511627776 = (1929674041815 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082E0LogY) * q11EdgeS001G001082E0LogP6) / ((1 : Rat) - (q11EdgeS001G001082E0LogY ^ 2))))) + ((q11EdgeS001G001082E0LogK : Rat) * L2.lo))) = q11EdgeS001G001082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1929674042034 : Int) * 549755813888 = (964837021017 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G001082E0LogY * q11EdgeS001G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082E0LogY) * q11EdgeS001G001082E0LogP6) / ((1 : Rat) - (q11EdgeS001G001082E0LogY ^ 2))))) + ((q11EdgeS001G001082E0LogUp - q11EdgeS001G001082E0LogDown) / q11EdgeS001G001082E0LogDown)) + ((q11EdgeS001G001082E0LogK : Rat) * L2.hi))) = q11EdgeS001G001082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G001082E0LogValue : QI := ⟨((1929674041815 : Rat) / 1099511627776), ((964837021017 : Rat) / 549755813888)⟩
theorem q11EdgeS001G001082E0LogValue_exact : logI q11EdgeS001G001082E0LogArgument = q11EdgeS001G001082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G001082E0LogArgument q11EdgeS001G001082E0LogK q11EdgeS001G001082E0LogPositive q11EdgeS001G001082E0LogValue q11EdgeS001G001082E0LogK_exact q11EdgeS001G001082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082E0LogArgument = N3.frac (231813790979651382071203934206555571312081) (40081148318636128665559733340702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40081148318636128665559733340702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40081148318636128665559733340702024999999 rfl
  have hInt7 : (0 : Int) * 40081148318636128665559733340702025000000 < (231813790979651382071203934206555571312081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231813790979651382071203934206555571312080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G001082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082E0LogPositive.lo = N3.frac (1929674041815) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G001082E0LogPositive.hi = N3.frac (964837021017) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G001082E0LogValue.lo = N3.frac (1929674041815) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G001082E0LogValue.hi = N3.frac (964837021017) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1929674041815 : Int) * 1099511627776 = (1929674041815 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G001082E0LogPositive.lo = q11EdgeS001G001082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (964837021017 : Int) * 549755813888 = (964837021017 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G001082E0LogPositive.hi = q11EdgeS001G001082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G001082E0AtanMagnitude : Rat := ((10239352005212429447 : Rat) / 310278970000000000)
def q11EdgeS001G001082E0AtanReduced : Rat := ((310278970000000000 : Rat) / 10239352005212429447)
def q11EdgeS001G001082E0AtanRatio : Rat := ((310278970000000000 : Rat) / 10239352005212429447)
def q11EdgeS001G001082E0AtanDown : Rat := ((33318059111 : Rat) / 1099511627776)
def q11EdgeS001G001082E0AtanUp : Rat := ((4164757389 : Rat) / 137438953472)
def q11EdgeS001G001082E0AtanIndex : Nat := 0
theorem q11EdgeS001G001082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G001082E0AtanArgument = q11EdgeS001G001082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G001082E0AtanArgument = N3.frac (10239352005212429447) (310278970000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (310278970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310278969999999999 rfl
  have hInt5 : (0 : Int) * 310278970000000000 ≤ (10239352005212429447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10239352005212429447 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G001082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G001082E0AtanMagnitude = N3.frac (10239352005212429447) (310278970000000000) := rfl
  have hInt8 : (310278970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (310278970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10239352005212429447 : Int) * 310278970000000000 = (10239352005212429447 : Int) * 310278970000000000 := rfl
  have hBridge11 : q11EdgeS001G001082E0AtanArgument = q11EdgeS001G001082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G001082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G001082E0AtanMagnitude = q11EdgeS001G001082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G001082E0AtanMagnitude = N3.frac (10239352005212429447) (310278970000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (310278970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310278969999999999 rfl
  have hInt5 : (1 : Int) * 310278970000000000 < (10239352005212429447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9929073035212429446 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G001082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (310278970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10239352005212429447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10239352005212429447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 310278970000000000 * (10239352005212429447 : Int) = (310278970000000000 : Int) * 1 * (10239352005212429447 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G001082E0AtanMagnitude) = N3.frac (310278970000000000) (10239352005212429447) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G001082E0AtanReduced = N3.frac (310278970000000000) (10239352005212429447) := rfl
  have hInt14 : (10239352005212429447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10239352005212429447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (310278970000000000 : Int) * 10239352005212429447 = (310278970000000000 : Int) * 10239352005212429447 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G001082E0AtanMagnitude) = q11EdgeS001G001082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G001082E0AtanIndex_exact : atIdx q11EdgeS001G001082E0AtanReduced = q11EdgeS001G001082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G001082E0AtanReduced = N3.frac (310278970000000000) (10239352005212429447) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10239352005212429447 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10239352005212429446 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (310278970000000000 : Int) * 8 < (1 : Int) * 10239352005212429447 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757120245212429446 rfl
  have hBridge13 : q11EdgeS001G001082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G001082E0AtanIndex]
theorem q11EdgeS001G001082E0AtanRatio_exact : (q11EdgeS001G001082E0AtanReduced - (q11EdgeS001G001082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G001082E0AtanReduced * ((q11EdgeS001G001082E0AtanIndex : Rat) / 4)) = q11EdgeS001G001082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G001082E0AtanReduced = N3.frac (310278970000000000) (10239352005212429447) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G001082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G001082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G001082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G001082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10239352005212429447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10239352005212429447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((310278970000000000 : Int) * 1 - (0 : Int) * 10239352005212429447) * (10239352005212429447 : Int) = (310278970000000000 : Int) * 10239352005212429447 * 1 := rfl
  have hBridge16 : (q11EdgeS001G001082E0AtanReduced - ((q11EdgeS001G001082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (310278970000000000) (10239352005212429447) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10239352005212429447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (310278970000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10239352005212429447 * 1 := rfl
  have hBridge22 : (q11EdgeS001G001082E0AtanReduced * ((q11EdgeS001G001082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G001082E0AtanReduced * ((q11EdgeS001G001082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10239352005212429447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10239352005212429447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (310278970000000000 : Int) * 1 * (10239352005212429447 : Int) = (310278970000000000 : Int) * 10239352005212429447 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082E0AtanReduced - ((q11EdgeS001G001082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082E0AtanReduced * ((q11EdgeS001G001082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (310278970000000000) (10239352005212429447) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G001082E0AtanRatio = N3.frac (310278970000000000) (10239352005212429447) := rfl
  have hInt35 : (10239352005212429447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10239352005212429447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (310278970000000000 : Int) * 10239352005212429447 = (310278970000000000 : Int) * 10239352005212429447 := rfl
  have hBridge38 : ((q11EdgeS001G001082E0AtanReduced - ((q11EdgeS001G001082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082E0AtanReduced * ((q11EdgeS001G001082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G001082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G001082E0AtanDown_exact : rdn q11EdgeS001G001082E0AtanRatio = q11EdgeS001G001082E0AtanDown := by
  have hBridge1 : q11EdgeS001G001082E0AtanRatio = N3.frac (310278970000000000) (10239352005212429447) := rfl
  have hInt2 : 0 < (10239352005212429447 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (33318059111 : Int) * 10239352005212429447 ≤ (310278970000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1356566292936958383 rfl
  have hInt4 : (310278970000000000 : Int) * 1099511627776 < ((33318059111 : Int)+1) * 10239352005212429447 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8882785712275471063 rfl
  have hBridge5 : (rdn q11EdgeS001G001082E0AtanRatio) = N3.frac (33318059111) 1099511627776 := root129_rdn_cert (33318059111 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082E0AtanDown = N3.frac (33318059111) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33318059111 : Int) * 1099511627776 = (33318059111 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G001082E0AtanRatio) = q11EdgeS001G001082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G001082E0AtanUp_exact : rup q11EdgeS001G001082E0AtanRatio = q11EdgeS001G001082E0AtanUp := by
  have hBridge1 : q11EdgeS001G001082E0AtanRatio = N3.frac (310278970000000000) (10239352005212429447) := rfl
  have hInt2 : 0 < (10239352005212429447 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((33318059112 : Int)-1) * 10239352005212429447 < (310278970000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1356566292936958382 rfl
  have hInt4 : (310278970000000000 : Int) * 1099511627776 ≤ (33318059112 : Int) * 10239352005212429447 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8882785712275471064 rfl
  have hBridge5 : (rup q11EdgeS001G001082E0AtanRatio) = N3.frac (33318059112) 1099511627776 := root129_rup_cert (33318059112 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082E0AtanUp = N3.frac (4164757389) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33318059112 : Int) * 137438953472 = (4164757389 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G001082E0AtanRatio) = q11EdgeS001G001082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G001082E0AtanH0 : Rat := ((8944758663677542985706835133969322413513659697116864383243825014277337680479669789240585668472565299880708443583303653640373 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G001082E0AtanH1 : Rat := ((2465706691640184561596504186737468741121372004708512509672532193066918703803516947664834918711432827 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G001082E0AtanH2 : Rat := ((1223622499620528318444973844846740196363226102233688948593994115707802660693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G001082E0AtanH3 : Rat := ((144585404178298025568900309745819720314928014034015 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G001082E0AtanH4 : Rat := ((13288193178194604110775047 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G001082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082E0AtanP1 : Rat := ((1110093062924090110321 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G001082E0AtanP2 : Rat := ((1232306608352187885114255917797077950723041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G001082E0AtanP3 : Rat := ((1367975017327277373447259214415930981737754568416633559406606161 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G001082E0AtanP4 : Rat := ((1518579576988472580291721111430140248622631504352072695112586984496036576614688287681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G001082E0AtanP5 : Rat := ((1685764653913102634189572681504587679907381325598048619318161168812154074216848072118456637694161875255601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G001082E0AtanP6 : Rat := ((1871355648031564830117570024058616430315283037527986217277885854024224305349637891335471112292977534133204921102842568163157921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G001082E0AtanH6_exact : hsum (-q11EdgeS001G001082E0AtanDown ^ 2) 6 0 = q11EdgeS001G001082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G001082E0AtanDown = N3.frac (33318059111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33318059111 : Int) * (33318059111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1110093062924090110321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanDown) = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E0AtanDown ^ 2) = (q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanDown) := pow_two q11EdgeS001G001082E0AtanDown
  have hBridge8 : (q11EdgeS001G001082E0AtanDown ^ 2) = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082E0AtanDown ^ 2)) = N3.frac (-1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G001082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G001082E0AtanH5_exact : hsum (-q11EdgeS001G001082E0AtanDown ^ 2) 5 1 = q11EdgeS001G001082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G001082E0AtanDown = N3.frac (33318059111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33318059111 : Int) * (33318059111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1110093062924090110321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanDown) = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E0AtanDown ^ 2) = (q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanDown) := pow_two q11EdgeS001G001082E0AtanDown
  have hBridge8 : (q11EdgeS001G001082E0AtanDown ^ 2) = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082E0AtanDown ^ 2)) = N3.frac (-1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1110093062924090110321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082E0AtanDown ^ 2)) * q11EdgeS001G001082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082E0AtanDown ^ 2)) * q11EdgeS001G001082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082E0AtanDown ^ 2)) * q11EdgeS001G001082E0AtanH6)) = q11EdgeS001G001082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082E0AtanDown ^ 2) 5 0 q11EdgeS001G001082E0AtanH6 q11EdgeS001G001082E0AtanH5 q11EdgeS001G001082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cd8b0069c22ed5c1 : q11EdgeS001G001082E0AtanH4 = N3.frac (13288193178194604110775047) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G001082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082E0AtanH4_exact : hsum (-q11EdgeS001G001082E0AtanDown ^ 2) 4 2 = q11EdgeS001G001082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G001082E0AtanDown = N3.frac (33318059111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33318059111 : Int) * (33318059111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1110093062924090110321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanDown) = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E0AtanDown ^ 2) = (q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanDown) := pow_two q11EdgeS001G001082E0AtanDown
  have hBridge8 : (q11EdgeS001G001082E0AtanDown ^ 2) = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082E0AtanDown ^ 2)) = N3.frac (-1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082E0AtanH4 = N3.frac (13288193178194604110775047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cd8b0069c22ed5c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1110093062924090110321 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1110093062924090110321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082E0AtanDown ^ 2)) * q11EdgeS001G001082E0AtanH5) = N3.frac (-1110093062924090110321) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1110093062924090110321 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13288193178194604110775047 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082E0AtanDown ^ 2)) * q11EdgeS001G001082E0AtanH5)) = N3.frac (13288193178194604110775047) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13288193178194604110775047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13288193178194604110775047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082E0AtanDown ^ 2)) * q11EdgeS001G001082E0AtanH5)) = q11EdgeS001G001082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082E0AtanDown ^ 2) 4 1 q11EdgeS001G001082E0AtanH5 q11EdgeS001G001082E0AtanH4 q11EdgeS001G001082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2c7d5478834b7c7f : q11EdgeS001G001082E0AtanH3 = N3.frac (144585404178298025568900309745819720314928014034015) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G001082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082E0AtanH3_exact : hsum (-q11EdgeS001G001082E0AtanDown ^ 2) 3 3 = q11EdgeS001G001082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G001082E0AtanDown = N3.frac (33318059111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33318059111 : Int) * (33318059111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1110093062924090110321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanDown) = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E0AtanDown ^ 2) = (q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanDown) := pow_two q11EdgeS001G001082E0AtanDown
  have hBridge8 : (q11EdgeS001G001082E0AtanDown ^ 2) = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082E0AtanDown ^ 2)) = N3.frac (-1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082E0AtanH3 = N3.frac (144585404178298025568900309745819720314928014034015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2c7d5478834b7c7f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082E0AtanH4 = N3.frac (13288193178194604110775047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cd8b0069c22ed5c1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1110093062924090110321 : Int) * (13288193178194604110775047 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-14751131065909047609212670441756947287043960087 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082E0AtanDown ^ 2)) * q11EdgeS001G001082E0AtanH4) = N3.frac (-14751131065909047609212670441756947287043960087) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-14751131065909047609212670441756947287043960087 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144585404178298025568900309745819720314928014034015 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082E0AtanDown ^ 2)) * q11EdgeS001G001082E0AtanH4)) = N3.frac (144585404178298025568900309745819720314928014034015) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144585404178298025568900309745819720314928014034015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144585404178298025568900309745819720314928014034015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082E0AtanDown ^ 2)) * q11EdgeS001G001082E0AtanH4)) = q11EdgeS001G001082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082E0AtanDown ^ 2) 3 2 q11EdgeS001G001082E0AtanH4 q11EdgeS001G001082E0AtanH3 q11EdgeS001G001082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_42104ddfc3e3c548 : q11EdgeS001G001082E0AtanH2 = N3.frac (1223622499620528318444973844846740196363226102233688948593994115707802660693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G001082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082E0AtanH2_exact : hsum (-q11EdgeS001G001082E0AtanDown ^ 2) 2 4 = q11EdgeS001G001082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G001082E0AtanDown = N3.frac (33318059111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33318059111 : Int) * (33318059111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1110093062924090110321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanDown) = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E0AtanDown ^ 2) = (q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanDown) := pow_two q11EdgeS001G001082E0AtanDown
  have hBridge8 : (q11EdgeS001G001082E0AtanDown ^ 2) = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082E0AtanDown ^ 2)) = N3.frac (-1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082E0AtanH2 = N3.frac (1223622499620528318444973844846740196363226102233688948593994115707802660693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_42104ddfc3e3c548
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082E0AtanH3 = N3.frac (144585404178298025568900309745819720314928014034015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2c7d5478834b7c7f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1110093062924090110321 : Int) * (144585404178298025568900309745819720314928014034015 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-160503254178404391250264633620467021044047660222997876855796357596568815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082E0AtanDown ^ 2)) * q11EdgeS001G001082E0AtanH3) = N3.frac (-160503254178404391250264633620467021044047660222997876855796357596568815) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-160503254178404391250264633620467021044047660222997876855796357596568815 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223622499620528318444973844846740196363226102233688948593994115707802660693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082E0AtanDown ^ 2)) * q11EdgeS001G001082E0AtanH3)) = N3.frac (1223622499620528318444973844846740196363226102233688948593994115707802660693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223622499620528318444973844846740196363226102233688948593994115707802660693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223622499620528318444973844846740196363226102233688948593994115707802660693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082E0AtanDown ^ 2)) * q11EdgeS001G001082E0AtanH3)) = q11EdgeS001G001082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082E0AtanDown ^ 2) 2 3 q11EdgeS001G001082E0AtanH3 q11EdgeS001G001082E0AtanH2 q11EdgeS001G001082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bb8599277a419100 : q11EdgeS001G001082E0AtanH1 = N3.frac (2465706691640184561596504186737468741121372004708512509672532193066918703803516947664834918711432827) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G001082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082E0AtanH1_exact : hsum (-q11EdgeS001G001082E0AtanDown ^ 2) 1 5 = q11EdgeS001G001082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G001082E0AtanDown = N3.frac (33318059111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33318059111 : Int) * (33318059111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1110093062924090110321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanDown) = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E0AtanDown ^ 2) = (q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanDown) := pow_two q11EdgeS001G001082E0AtanDown
  have hBridge8 : (q11EdgeS001G001082E0AtanDown ^ 2) = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082E0AtanDown ^ 2)) = N3.frac (-1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082E0AtanH1 = N3.frac (2465706691640184561596504186737468741121372004708512509672532193066918703803516947664834918711432827) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bb8599277a419100
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082E0AtanH2 = N3.frac (1223622499620528318444973844846740196363226102233688948593994115707802660693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_42104ddfc3e3c548
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1110093062924090110321 : Int) * (1223622499620528318444973844846740196363226102233688948593994115707802660693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1358334848466583569745883888363951244751718613421439616300863967745079473122887611686291700312453 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082E0AtanDown ^ 2)) * q11EdgeS001G001082E0AtanH2) = N3.frac (-1358334848466583569745883888363951244751718613421439616300863967745079473122887611686291700312453) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1358334848466583569745883888363951244751718613421439616300863967745079473122887611686291700312453 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465706691640184561596504186737468741121372004708512509672532193066918703803516947664834918711432827 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082E0AtanDown ^ 2)) * q11EdgeS001G001082E0AtanH2)) = N3.frac (2465706691640184561596504186737468741121372004708512509672532193066918703803516947664834918711432827) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465706691640184561596504186737468741121372004708512509672532193066918703803516947664834918711432827 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465706691640184561596504186737468741121372004708512509672532193066918703803516947664834918711432827 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082E0AtanDown ^ 2)) * q11EdgeS001G001082E0AtanH2)) = q11EdgeS001G001082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082E0AtanDown ^ 2) 1 4 q11EdgeS001G001082E0AtanH2 q11EdgeS001G001082E0AtanH1 q11EdgeS001G001082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d2356d85e1d3757a : q11EdgeS001G001082E0AtanH0 = N3.frac (8944758663677542985706835133969322413513659697116864383243825014277337680479669789240585668472565299880708443583303653640373) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G001082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082E0AtanH0_exact : hsum (-q11EdgeS001G001082E0AtanDown ^ 2) 0 6 = q11EdgeS001G001082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G001082E0AtanDown = N3.frac (33318059111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33318059111 : Int) * (33318059111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1110093062924090110321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanDown) = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082E0AtanDown ^ 2) = (q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanDown) := pow_two q11EdgeS001G001082E0AtanDown
  have hBridge8 : (q11EdgeS001G001082E0AtanDown ^ 2) = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082E0AtanDown ^ 2)) = N3.frac (-1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082E0AtanH0 = N3.frac (8944758663677542985706835133969322413513659697116864383243825014277337680479669789240585668472565299880708443583303653640373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d2356d85e1d3757a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082E0AtanH1 = N3.frac (2465706691640184561596504186737468741121372004708512509672532193066918703803516947664834918711432827) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bb8599277a419100
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1110093062924090110321 : Int) * (2465706691640184561596504186737468741121372004708512509672532193066918703803516947664834918711432827 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2737163893595277450924797021113731038770875036395088714409656136006329808684950151135480643112286044696047302266410907467 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082E0AtanDown ^ 2)) * q11EdgeS001G001082E0AtanH1) = N3.frac (-2737163893595277450924797021113731038770875036395088714409656136006329808684950151135480643112286044696047302266410907467) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2737163893595277450924797021113731038770875036395088714409656136006329808684950151135480643112286044696047302266410907467 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944758663677542985706835133969322413513659697116864383243825014277337680479669789240585668472565299880708443583303653640373 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082E0AtanDown ^ 2)) * q11EdgeS001G001082E0AtanH1)) = N3.frac (8944758663677542985706835133969322413513659697116864383243825014277337680479669789240585668472565299880708443583303653640373) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944758663677542985706835133969322413513659697116864383243825014277337680479669789240585668472565299880708443583303653640373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944758663677542985706835133969322413513659697116864383243825014277337680479669789240585668472565299880708443583303653640373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082E0AtanDown ^ 2)) * q11EdgeS001G001082E0AtanH1)) = q11EdgeS001G001082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082E0AtanDown ^ 2) 0 5 q11EdgeS001G001082E0AtanH1 q11EdgeS001G001082E0AtanH0 q11EdgeS001G001082E0AtanH1_exact hBridge33
theorem q11EdgeS001G001082E0AtanP0_exact : (q11EdgeS001G001082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G001082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G001082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_968113d7551dcc38 : q11EdgeS001G001082E0AtanP1 = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G001082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082E0AtanP1_exact : (q11EdgeS001G001082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G001082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G001082E0AtanP1 = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_968113d7551dcc38
  have hBridge2 : q11EdgeS001G001082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082E0AtanDown = N3.frac (33318059111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33318059111 : Int) * (33318059111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1110093062924090110321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanDown) = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082E0AtanDown ^ 2) = (q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanDown) := pow_two q11EdgeS001G001082E0AtanDown
  have hBridge10 : (q11EdgeS001G001082E0AtanDown ^ 2) = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1110093062924090110321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1110093062924090110321 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082E0AtanP0 * (q11EdgeS001G001082E0AtanDown ^ 2)) = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1110093062924090110321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1110093062924090110321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082E0AtanP0 * (q11EdgeS001G001082E0AtanDown ^ 2)) = q11EdgeS001G001082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082E0AtanDown ^ 2) 0 q11EdgeS001G001082E0AtanP0 q11EdgeS001G001082E0AtanP1 q11EdgeS001G001082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9a55fe98c141de30 : q11EdgeS001G001082E0AtanP2 = N3.frac (1232306608352187885114255917797077950723041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G001082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082E0AtanP2_exact : (q11EdgeS001G001082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G001082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G001082E0AtanP2 = N3.frac (1232306608352187885114255917797077950723041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9a55fe98c141de30
  have hBridge2 : q11EdgeS001G001082E0AtanP1 = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_968113d7551dcc38
  have hBridge3 : q11EdgeS001G001082E0AtanDown = N3.frac (33318059111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33318059111 : Int) * (33318059111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1110093062924090110321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanDown) = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082E0AtanDown ^ 2) = (q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanDown) := pow_two q11EdgeS001G001082E0AtanDown
  have hBridge10 : (q11EdgeS001G001082E0AtanDown ^ 2) = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1110093062924090110321 : Int) * (1110093062924090110321 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1232306608352187885114255917797077950723041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082E0AtanP1 * (q11EdgeS001G001082E0AtanDown ^ 2)) = N3.frac (1232306608352187885114255917797077950723041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1232306608352187885114255917797077950723041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1232306608352187885114255917797077950723041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082E0AtanP1 * (q11EdgeS001G001082E0AtanDown ^ 2)) = q11EdgeS001G001082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082E0AtanDown ^ 2) 1 q11EdgeS001G001082E0AtanP1 q11EdgeS001G001082E0AtanP2 q11EdgeS001G001082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cedaaddfdf9b924b : q11EdgeS001G001082E0AtanP3 = N3.frac (1367975017327277373447259214415930981737754568416633559406606161) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G001082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082E0AtanP3_exact : (q11EdgeS001G001082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G001082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G001082E0AtanP3 = N3.frac (1367975017327277373447259214415930981737754568416633559406606161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cedaaddfdf9b924b
  have hBridge2 : q11EdgeS001G001082E0AtanP2 = N3.frac (1232306608352187885114255917797077950723041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9a55fe98c141de30
  have hBridge3 : q11EdgeS001G001082E0AtanDown = N3.frac (33318059111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33318059111 : Int) * (33318059111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1110093062924090110321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanDown) = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082E0AtanDown ^ 2) = (q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanDown) := pow_two q11EdgeS001G001082E0AtanDown
  have hBridge10 : (q11EdgeS001G001082E0AtanDown ^ 2) = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1232306608352187885114255917797077950723041 : Int) * (1110093062924090110321 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1367975017327277373447259214415930981737754568416633559406606161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082E0AtanP2 * (q11EdgeS001G001082E0AtanDown ^ 2)) = N3.frac (1367975017327277373447259214415930981737754568416633559406606161) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1367975017327277373447259214415930981737754568416633559406606161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1367975017327277373447259214415930981737754568416633559406606161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082E0AtanP2 * (q11EdgeS001G001082E0AtanDown ^ 2)) = q11EdgeS001G001082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082E0AtanDown ^ 2) 2 q11EdgeS001G001082E0AtanP2 q11EdgeS001G001082E0AtanP3 q11EdgeS001G001082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_59e3cbf25693e1c1 : q11EdgeS001G001082E0AtanP4 = N3.frac (1518579576988472580291721111430140248622631504352072695112586984496036576614688287681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G001082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082E0AtanP4_exact : (q11EdgeS001G001082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G001082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G001082E0AtanP4 = N3.frac (1518579576988472580291721111430140248622631504352072695112586984496036576614688287681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_59e3cbf25693e1c1
  have hBridge2 : q11EdgeS001G001082E0AtanP3 = N3.frac (1367975017327277373447259214415930981737754568416633559406606161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cedaaddfdf9b924b
  have hBridge3 : q11EdgeS001G001082E0AtanDown = N3.frac (33318059111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33318059111 : Int) * (33318059111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1110093062924090110321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanDown) = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082E0AtanDown ^ 2) = (q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanDown) := pow_two q11EdgeS001G001082E0AtanDown
  have hBridge10 : (q11EdgeS001G001082E0AtanDown ^ 2) = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1367975017327277373447259214415930981737754568416633559406606161 : Int) * (1110093062924090110321 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1518579576988472580291721111430140248622631504352072695112586984496036576614688287681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082E0AtanP3 * (q11EdgeS001G001082E0AtanDown ^ 2)) = N3.frac (1518579576988472580291721111430140248622631504352072695112586984496036576614688287681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1518579576988472580291721111430140248622631504352072695112586984496036576614688287681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1518579576988472580291721111430140248622631504352072695112586984496036576614688287681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082E0AtanP3 * (q11EdgeS001G001082E0AtanDown ^ 2)) = q11EdgeS001G001082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082E0AtanDown ^ 2) 3 q11EdgeS001G001082E0AtanP3 q11EdgeS001G001082E0AtanP4 q11EdgeS001G001082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_16cd88558d089470 : q11EdgeS001G001082E0AtanP5 = N3.frac (1685764653913102634189572681504587679907381325598048619318161168812154074216848072118456637694161875255601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G001082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082E0AtanP5_exact : (q11EdgeS001G001082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G001082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G001082E0AtanP5 = N3.frac (1685764653913102634189572681504587679907381325598048619318161168812154074216848072118456637694161875255601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_16cd88558d089470
  have hBridge2 : q11EdgeS001G001082E0AtanP4 = N3.frac (1518579576988472580291721111430140248622631504352072695112586984496036576614688287681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_59e3cbf25693e1c1
  have hBridge3 : q11EdgeS001G001082E0AtanDown = N3.frac (33318059111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33318059111 : Int) * (33318059111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1110093062924090110321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanDown) = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082E0AtanDown ^ 2) = (q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanDown) := pow_two q11EdgeS001G001082E0AtanDown
  have hBridge10 : (q11EdgeS001G001082E0AtanDown ^ 2) = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1518579576988472580291721111430140248622631504352072695112586984496036576614688287681 : Int) * (1110093062924090110321 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1685764653913102634189572681504587679907381325598048619318161168812154074216848072118456637694161875255601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082E0AtanP4 * (q11EdgeS001G001082E0AtanDown ^ 2)) = N3.frac (1685764653913102634189572681504587679907381325598048619318161168812154074216848072118456637694161875255601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1685764653913102634189572681504587679907381325598048619318161168812154074216848072118456637694161875255601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1685764653913102634189572681504587679907381325598048619318161168812154074216848072118456637694161875255601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082E0AtanP4 * (q11EdgeS001G001082E0AtanDown ^ 2)) = q11EdgeS001G001082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082E0AtanDown ^ 2) 4 q11EdgeS001G001082E0AtanP4 q11EdgeS001G001082E0AtanP5 q11EdgeS001G001082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ee23fa29599cbc05 : q11EdgeS001G001082E0AtanP6 = N3.frac (1871355648031564830117570024058616430315283037527986217277885854024224305349637891335471112292977534133204921102842568163157921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G001082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082E0AtanP6_exact : (q11EdgeS001G001082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G001082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G001082E0AtanP6 = N3.frac (1871355648031564830117570024058616430315283037527986217277885854024224305349637891335471112292977534133204921102842568163157921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ee23fa29599cbc05
  have hBridge2 : q11EdgeS001G001082E0AtanP5 = N3.frac (1685764653913102634189572681504587679907381325598048619318161168812154074216848072118456637694161875255601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_16cd88558d089470
  have hBridge3 : q11EdgeS001G001082E0AtanDown = N3.frac (33318059111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33318059111 : Int) * (33318059111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1110093062924090110321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanDown) = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082E0AtanDown ^ 2) = (q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanDown) := pow_two q11EdgeS001G001082E0AtanDown
  have hBridge10 : (q11EdgeS001G001082E0AtanDown ^ 2) = N3.frac (1110093062924090110321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1685764653913102634189572681504587679907381325598048619318161168812154074216848072118456637694161875255601 : Int) * (1110093062924090110321 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1871355648031564830117570024058616430315283037527986217277885854024224305349637891335471112292977534133204921102842568163157921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082E0AtanP5 * (q11EdgeS001G001082E0AtanDown ^ 2)) = N3.frac (1871355648031564830117570024058616430315283037527986217277885854024224305349637891335471112292977534133204921102842568163157921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1871355648031564830117570024058616430315283037527986217277885854024224305349637891335471112292977534133204921102842568163157921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1871355648031564830117570024058616430315283037527986217277885854024224305349637891335471112292977534133204921102842568163157921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082E0AtanP5 * (q11EdgeS001G001082E0AtanDown ^ 2)) = q11EdgeS001G001082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082E0AtanDown ^ 2) 5 q11EdgeS001G001082E0AtanP5 q11EdgeS001G001082E0AtanP6 q11EdgeS001G001082E0AtanP5_exact hBridge19
def q11EdgeS001G001082E0AtanSeries : QI := ⟨((4683724344811241189493728013253529272541222966495197754374819569174805925623340291603132057629434920880800406934543553806135725727871419944819142253459917579649 : Rat) / (45045 * 2 ^ 520)), ((4683724344951860353374796954340931677236799229746621410985217654059854468270786342032872870824479800380002508040781643449344319100818431982869579233921425398399 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G001082E0AtanShifted : QI := ⟨((4683724344811241189493728013253529272541222966495197754374819569174805925623340291603132057629434920880800406934543553806135725727871419944819142253459917579649 : Rat) / (45045 * 2 ^ 520)), ((4683724344951860353374796954340931677236799229746621410985217654059854468270786342032872870824479800380002508040781643449344319100818431982869579233921425398399 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G001082E0AtanPositive : QI := ⟨((4542939643433953856183215304660510041170035747399677597287219519723335410735950295616614208818990535628222158182801559825776305755581321425497491241999817110130108488665530557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4542939643436635953897718229915119353060141482548831822642180006471505052670590799819023434186258400268817667685979701242623332089190333078706335176136772340272577756719218499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G001082E0AtanValue : QI := ⟨((846900479763 : Rat) / 549755813888), ((211725119941 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_788543766723bb85 : q11EdgeS001G001082E0AtanSeries.lo = N3.frac (4683724344811241189493728013253529272541222966495197754374819569174805925623340291603132057629434920880800406934543553806135725727871419944819142253459917579649) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0bfdf0525b843a7e : q11EdgeS001G001082E0AtanSeries.hi = N3.frac (4683724344951860353374796954340931677236799229746621410985217654059854468270786342032872870824479800380002508040781643449344319100818431982869579233921425398399) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082E0AtanSeries_exact : atser q11EdgeS001G001082E0AtanRatio = q11EdgeS001G001082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G001082E0AtanRatio q11EdgeS001G001082E0AtanDown q11EdgeS001G001082E0AtanUp q11EdgeS001G001082E0AtanH0 q11EdgeS001G001082E0AtanP6 q11EdgeS001G001082E0AtanSeries
    q11EdgeS001G001082E0AtanDown_exact q11EdgeS001G001082E0AtanUp_exact q11EdgeS001G001082E0AtanH0_exact q11EdgeS001G001082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082E0AtanDown = N3.frac (33318059111) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G001082E0AtanUp = N3.frac (4164757389) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G001082E0AtanH0 = N3.frac (8944758663677542985706835133969322413513659697116864383243825014277337680479669789240585668472565299880708443583303653640373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d2356d85e1d3757a
  have hBridge7 : q11EdgeS001G001082E0AtanP6 = N3.frac (1871355648031564830117570024058616430315283037527986217277885854024224305349637891335471112292977534133204921102842568163157921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ee23fa29599cbc05
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (33318059111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33318059111 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G001082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (33318059111 : Int) * (8944758663677542985706835133969322413513659697116864383243825014277337680479669789240585668472565299880708443583303653640373 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (298021997890037745841023761110321488234065298994478043795888319751432755785929268871678745102428379743232885171865319784652217950088403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanH0) = N3.frac (298021997890037745841023761110321488234065298994478043795888319751432755785929268871678745102428379743232885171865319784652217950088403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (33318059111 : Int) * (1871355648031564830117570024058616430315283037527986217277885854024224305349637891335471112292977534133204921102842568163157921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (62349938098819387803685871141266674354120412611053076104057890397489822631562148785960621250410344232445141709180599996187142304305868231 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanP6) = N3.frac (62349938098819387803685871141266674354120412611053076104057890397489822631562148785960621250410344232445141709180599996187142304305868231) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (62349938098819387803685871141266674354120412611053076104057890397489822631562148785960621250410344232445141709180599996187142304305868231 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (62349938098819387803685871141266674354120412611053076104057890397489822631562148785960621250410344232445141709180599996187142304305868231 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanP6) / (13 : Rat)) = N3.frac (62349938098819387803685871141266674354120412611053076104057890397489822631562148785960621250410344232445141709180599996187142304305868231) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((298021997890037745841023761110321488234065298994478043795888319751432755785929268871678745102428379743232885171865319784652217950088403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (62349938098819387803685871141266674354120412611053076104057890397489822631562148785960621250410344232445141709180599996187142304305868231 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4683724344811241189493728013253529272541222966495197754374819569174805925623340291603132057629434920880800406934543553806135725727871419944819142253459917579649 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanH0) - ((q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanP6) / (13 : Rat))) = N3.frac (4683724344811241189493728013253529272541222966495197754374819569174805925623340291603132057629434920880800406934543553806135725727871419944819142253459917579649) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((298021997890037745841023761110321488234065298994478043795888319751432755785929268871678745102428379743232885171865319784652217950088403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (62349938098819387803685871141266674354120412611053076104057890397489822631562148785960621250410344232445141709180599996187142304305868231 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4683724344811241189925813084278347630020766053504175807648874028569403743024461472057736528466160611967507512199887239336980557772492977918396038422299584420479 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanH0) + ((q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanP6) / (13 : Rat))) = N3.frac (4683724344811241189925813084278347630020766053504175807648874028569403743024461472057736528466160611967507512199887239336980557772492977918396038422299584420479) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4164757389 : Int) * 1099511627776 - (33318059111 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G001082E0AtanUp - q11EdgeS001G001082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4683724344811241189925813084278347630020766053504175807648874028569403743024461472057736528466160611967507512199887239336980557772492977918396038422299584420479 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4683724344951860353374796954340931677236799229746621410985217654059854468270786342032872870824479800380002508040781643449344319100818431982869579233921425398399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanH0) + ((q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G001082E0AtanUp - q11EdgeS001G001082E0AtanDown)) = N3.frac (4683724344951860353374796954340931677236799229746621410985217654059854468270786342032872870824479800380002508040781643449344319100818431982869579233921425398399) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G001082E0AtanSeries.lo = N3.frac (4683724344811241189493728013253529272541222966495197754374819569174805925623340291603132057629434920880800406934543553806135725727871419944819142253459917579649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_788543766723bb85
  have hBridge52 : q11EdgeS001G001082E0AtanSeries.hi = N3.frac (4683724344951860353374796954340931677236799229746621410985217654059854468270786342032872870824479800380002508040781643449344319100818431982869579233921425398399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0bfdf0525b843a7e
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4683724344811241189493728013253529272541222966495197754374819569174805925623340291603132057629434920880800406934543553806135725727871419944819142253459917579649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4683724344811241189493728013253529272541222966495197754374819569174805925623340291603132057629434920880800406934543553806135725727871419944819142253459917579649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanH0) - ((q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanP6) / (13 : Rat))) = q11EdgeS001G001082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4683724344951860353374796954340931677236799229746621410985217654059854468270786342032872870824479800380002508040781643449344319100818431982869579233921425398399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4683724344951860353374796954340931677236799229746621410985217654059854468270786342032872870824479800380002508040781643449344319100818431982869579233921425398399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanH0) + ((q11EdgeS001G001082E0AtanDown * q11EdgeS001G001082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G001082E0AtanUp - q11EdgeS001G001082E0AtanDown)) = q11EdgeS001G001082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_41ec2b4ff21da35e : q11EdgeS001G001082E0AtanShifted.lo = N3.frac (4683724344811241189493728013253529272541222966495197754374819569174805925623340291603132057629434920880800406934543553806135725727871419944819142253459917579649) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_597a80fe6780f622 : q11EdgeS001G001082E0AtanShifted.hi = N3.frac (4683724344951860353374796954340931677236799229746621410985217654059854468270786342032872870824479800380002508040781643449344319100818431982869579233921425398399) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082E0AtanShifted_exact : atanS q11EdgeS001G001082E0AtanReduced = q11EdgeS001G001082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G001082E0AtanReduced q11EdgeS001G001082E0AtanRatio q11EdgeS001G001082E0AtanIndex q11EdgeS001G001082E0AtanSeries q11EdgeS001G001082E0AtanShifted
    q11EdgeS001G001082E0AtanIndex_exact q11EdgeS001G001082E0AtanRatio_exact q11EdgeS001G001082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082E0AtanSeries.lo = N3.frac (4683724344811241189493728013253529272541222966495197754374819569174805925623340291603132057629434920880800406934543553806135725727871419944819142253459917579649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_788543766723bb85
  have hBridge5 : q11EdgeS001G001082E0AtanSeries.hi = N3.frac (4683724344951860353374796954340931677236799229746621410985217654059854468270786342032872870824479800380002508040781643449344319100818431982869579233921425398399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0bfdf0525b843a7e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4683724344811241189493728013253529272541222966495197754374819569174805925623340291603132057629434920880800406934543553806135725727871419944819142253459917579649 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4683724344811241189493728013253529272541222966495197754374819569174805925623340291603132057629434920880800406934543553806135725727871419944819142253459917579649 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G001082E0AtanSeries.lo) = N3.frac (4683724344811241189493728013253529272541222966495197754374819569174805925623340291603132057629434920880800406934543553806135725727871419944819142253459917579649) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4683724344951860353374796954340931677236799229746621410985217654059854468270786342032872870824479800380002508040781643449344319100818431982869579233921425398399 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4683724344951860353374796954340931677236799229746621410985217654059854468270786342032872870824479800380002508040781643449344319100818431982869579233921425398399 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G001082E0AtanSeries.hi) = N3.frac (4683724344951860353374796954340931677236799229746621410985217654059854468270786342032872870824479800380002508040781643449344319100818431982869579233921425398399) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G001082E0AtanShifted.lo = N3.frac (4683724344811241189493728013253529272541222966495197754374819569174805925623340291603132057629434920880800406934543553806135725727871419944819142253459917579649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41ec2b4ff21da35e
  have hBridge17 : q11EdgeS001G001082E0AtanShifted.hi = N3.frac (4683724344951860353374796954340931677236799229746621410985217654059854468270786342032872870824479800380002508040781643449344319100818431982869579233921425398399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_597a80fe6780f622
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (4683724344811241189493728013253529272541222966495197754374819569174805925623340291603132057629434920880800406934543553806135725727871419944819142253459917579649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4683724344811241189493728013253529272541222966495197754374819569174805925623340291603132057629434920880800406934543553806135725727871419944819142253459917579649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G001082E0AtanSeries.lo) = q11EdgeS001G001082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (4683724344951860353374796954340931677236799229746621410985217654059854468270786342032872870824479800380002508040781643449344319100818431982869579233921425398399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4683724344951860353374796954340931677236799229746621410985217654059854468270786342032872870824479800380002508040781643449344319100818431982869579233921425398399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G001082E0AtanSeries.hi) = q11EdgeS001G001082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G001082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e0fccd67302f6d82 : q11EdgeS001G001082E0AtanPositive.lo = N3.frac (4542939643433953856183215304660510041170035747399677597287219519723335410735950295616614208818990535628222158182801559825776305755581321425497491241999817110130108488665530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_59b953c72d0675f2 : q11EdgeS001G001082E0AtanPositive.hi = N3.frac (4542939643436635953897718229915119353060141482548831822642180006471505052670590799819023434186258400268817667685979701242623332089190333078706335176136772340272577756719218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082E0AtanPositive_exact : atanP q11EdgeS001G001082E0AtanMagnitude = q11EdgeS001G001082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G001082E0AtanMagnitude q11EdgeS001G001082E0AtanReduced q11EdgeS001G001082E0AtanShifted q11EdgeS001G001082E0AtanPositive
    q11EdgeS001G001082E0AtanReduced_exact q11EdgeS001G001082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082E0AtanMagnitude = N3.frac (10239352005212429447) (310278970000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (310278970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310278969999999999 rfl
  have hInt7 : (1 : Int) * 310278970000000000 < (10239352005212429447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9929073035212429446 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G001082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G001082E0AtanShifted.lo = N3.frac (4683724344811241189493728013253529272541222966495197754374819569174805925623340291603132057629434920880800406934543553806135725727871419944819142253459917579649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41ec2b4ff21da35e
  have hBridge24 : q11EdgeS001G001082E0AtanShifted.hi = N3.frac (4683724344951860353374796954340931677236799229746621410985217654059854468270786342032872870824479800380002508040781643449344319100818431982869579233921425398399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_597a80fe6780f622
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4683724344951860353374796954340931677236799229746621410985217654059854468270786342032872870824479800380002508040781643449344319100818431982869579233921425398399 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4542939643433953856183215304660510041170035747399677597287219519723335410735950295616614208818990535628222158182801559825776305755581321425497491241999817110130108488665530557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082E0AtanShifted.hi) = N3.frac (4542939643433953856183215304660510041170035747399677597287219519723335410735950295616614208818990535628222158182801559825776305755581321425497491241999817110130108488665530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4683724344811241189493728013253529272541222966495197754374819569174805925623340291603132057629434920880800406934543553806135725727871419944819142253459917579649 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4542939643436635953897718229915119353060141482548831822642180006471505052670590799819023434186258400268817667685979701242623332089190333078706335176136772340272577756719218499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082E0AtanShifted.lo) = N3.frac (4542939643436635953897718229915119353060141482548831822642180006471505052670590799819023434186258400268817667685979701242623332089190333078706335176136772340272577756719218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G001082E0AtanPositive.lo = N3.frac (4542939643433953856183215304660510041170035747399677597287219519723335410735950295616614208818990535628222158182801559825776305755581321425497491241999817110130108488665530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0fccd67302f6d82
  have hBridge46 : q11EdgeS001G001082E0AtanPositive.hi = N3.frac (4542939643436635953897718229915119353060141482548831822642180006471505052670590799819023434186258400268817667685979701242623332089190333078706335176136772340272577756719218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59b953c72d0675f2
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4542939643433953856183215304660510041170035747399677597287219519723335410735950295616614208818990535628222158182801559825776305755581321425497491241999817110130108488665530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4542939643433953856183215304660510041170035747399677597287219519723335410735950295616614208818990535628222158182801559825776305755581321425497491241999817110130108488665530557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082E0AtanShifted.hi) = q11EdgeS001G001082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4542939643436635953897718229915119353060141482548831822642180006471505052670590799819023434186258400268817667685979701242623332089190333078706335176136772340272577756719218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4542939643436635953897718229915119353060141482548831822642180006471505052670590799819023434186258400268817667685979701242623332089190333078706335176136772340272577756719218499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082E0AtanShifted.lo) = q11EdgeS001G001082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G001082E0AtanValue_exact : atanI q11EdgeS001G001082E0AtanArgument = q11EdgeS001G001082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G001082E0AtanArgument q11EdgeS001G001082E0AtanMagnitude q11EdgeS001G001082E0AtanPositive q11EdgeS001G001082E0AtanValue
    q11EdgeS001G001082E0AtanMagnitude_exact q11EdgeS001G001082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082E0AtanArgument = N3.frac (10239352005212429447) (310278970000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (310278970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310278969999999999 rfl
  have hInt7 : (0 : Int) * 310278970000000000 ≤ (10239352005212429447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10239352005212429447 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G001082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082E0AtanPositive.lo = N3.frac (4542939643433953856183215304660510041170035747399677597287219519723335410735950295616614208818990535628222158182801559825776305755581321425497491241999817110130108488665530557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0fccd67302f6d82
  have hBridge10 : q11EdgeS001G001082E0AtanPositive.hi = N3.frac (4542939643436635953897718229915119353060141482548831822642180006471505052670590799819023434186258400268817667685979701242623332089190333078706335176136772340272577756719218499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_59b953c72d0675f2
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1693800959526 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4542939643433953856183215304660510041170035747399677597287219519723335410735950295616614208818990535628222158182801559825776305755581321425497491241999817110130108488665530557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 792162957667466623266920398150488362779086389995508507043957065957851206868302344591483367370008221318689050865001813420055251948987915573979127746017245120112748749737951232 rfl
  have hInt13 : (4542939643433953856183215304660510041170035747399677597287219519723335410735950295616614208818990535628222158182801559825776305755581321425497491241999817110130108488665530557 : Int) * 1099511627776 < ((1693800959526 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2156834640986167587427962199721495713452886429284688561801540127559955730312668961902854658806398833858544762865517054552148574473200235027764542759251593279887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G001082E0AtanPositive.lo) = N3.frac (1693800959526) 1099511627776 := root129_rdn_cert (1693800959526 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1693800959528 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4542939643436635953897718229915119353060141482548831822642180006471505052670590799819023434186258400268817667685979701242623332089190333078706335176136772340272577756719218499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 792162982941233081981181563495932369146814040416247618839739864583694846659667002541066621990403029976930551674279819099433045089008572674302836051131492025878453218101428223 rfl
  have hInt17 : (4542939643436635953897718229915119353060141482548831822642180006471505052670590799819023434186258400268817667685979701242623332089190333078706335176136772340272577756719218499 : Int) * 1099511627776 ≤ (1693800959528 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2156834615712401128713701034376051707085158778863949450005757328934112090521304303953271404186004025200303262056239048872770781333179577927440834454137346374121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G001082E0AtanPositive.hi) = N3.frac (1693800959528) 1099511627776 := root129_rup_cert (1693800959528 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G001082E0AtanValue.lo = N3.frac (846900479763) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G001082E0AtanValue.hi = N3.frac (211725119941) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1693800959526 : Int) * 549755813888 = (846900479763 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G001082E0AtanPositive.lo) = q11EdgeS001G001082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1693800959528 : Int) * 137438953472 = (211725119941 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G001082E0AtanPositive.hi) = q11EdgeS001G001082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G001082E0 : EV := ⟨⟨((-200352898073 : Rat) / 1099511627776), ((-200352897809 : Rat) / 1099511627776)⟩, ⟨((1929674041815 : Rat) / 2199023255552), ((964837021017 : Rat) / 1099511627776)⟩, ⟨((846900479763 : Rat) / 549755813888), ((211725119941 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G001082E0AtU_exact : edge q11EdgeS001G001082E0U q11EdgeS001G001082Y = q11EdgeS001G001082E0 := by
  refine q11Edge082_exact q11EdgeS001G001082E0U q11EdgeS001G001082Y q11EdgeS001G001082E0LogArgument q11EdgeS001G001082E0AtanArgument q11EdgeS001G001082E0LogValue q11EdgeS001G001082E0AtanValue q11EdgeS001G001082E0
    q11EdgeS001G001082E0LogArgument_exact q11EdgeS001G001082E0AtanArgument_exact q11EdgeS001G001082E0LogValue_exact q11EdgeS001G001082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082E0U = N3.frac (481249544244984184009) (200202768009426205000) := rfl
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
  have hInt18 : (0 : Int) * 200202768009426205000 ≤ (481249544244984184009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481249544244984184009 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G001082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40040553601885241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40040553601885240 rfl
  have hInt22 : (0 : Int) * 40040553601885241 ≤ (2916622318000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2916622318000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G001082E0LogValue.lo = N3.frac (1929674041815) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G001082E0LogValue.hi = N3.frac (964837021017) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1929674041815 : Int) * (2199023255552 : Int) = (1929674041815 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082E0LogValue.lo) = N3.frac (1929674041815) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (964837021017 : Int) * (1099511627776 : Int) = (964837021017 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082E0LogValue.hi) = N3.frac (964837021017) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G001082E0AtanValue.lo = N3.frac (846900479763) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G001082E0AtanValue.hi = N3.frac (211725119941) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1929674041815 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-269349213737 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082E0LogValue.lo) - (1 : Rat)) = N3.frac (-269349213737) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (481249544244984184009 : Int) * (-269349213737 : Int) * (440250542678610211942600540160000 : Int) = (-129624186353676083268824678531633 : Int) * 200202768009426205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082E0LogValue.lo) - (1 : Rat))) = N3.frac (-129624186353676083268824678531633) (440250542678610211942600540160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (171972868233832114040078336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2916622318000000 : Int) * (846900479763 : Int) * (171972868233832114040078336 : Int) = (19297569065638071489328125 : Int) * 40040553601885241 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G001082Y * q11EdgeS001G001082E0AtanValue.lo) = N3.frac (19297569065638071489328125) (171972868233832114040078336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (171972868233832114040078336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-129624186353676083268824678531633 : Int) * 171972868233832114040078336 + (19297569065638071489328125 : Int) * 440250542678610211942600540160000) * (440250542678610211942600540160000 : Int) = (-80222409545642620256144678531633 : Int) * 440250542678610211942600540160000 * 171972868233832114040078336 := rfl
  have hBridge57 : ((q11EdgeS001G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082E0AtanValue.lo)) = N3.frac (-80222409545642620256144678531633) (440250542678610211942600540160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((964837021017 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-134674606759 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082E0LogValue.hi) - (1 : Rat)) = N3.frac (-134674606759) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (220125271339305105971300270080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (481249544244984184009 : Int) * (-134674606759 : Int) * (220125271339305105971300270080000 : Int) = (-64812093124141216539586571116831 : Int) * 200202768009426205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082E0LogValue.hi) - (1 : Rat))) = N3.frac (-64812093124141216539586571116831) (220125271339305105971300270080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (42993217058458028510019584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2916622318000000 : Int) * (211725119941 : Int) * (42993217058458028510019584 : Int) = (4824392266415214400296875 : Int) * 40040553601885241 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G001082Y * q11EdgeS001G001082E0AtanValue.hi) = N3.frac (4824392266415214400296875) (42993217058458028510019584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (220125271339305105971300270080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (42993217058458028510019584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (220125271339305105971300270080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-64812093124141216539586571116831 : Int) * 42993217058458028510019584 + (4824392266415214400296875 : Int) * 220125271339305105971300270080000) * (220125271339305105971300270080000 : Int) = (-40111204720095318810066571116831 : Int) * 220125271339305105971300270080000 * 42993217058458028510019584 := rfl
  have hBridge77 : ((q11EdgeS001G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082E0AtanValue.hi)) = N3.frac (-40111204720095318810066571116831) (220125271339305105971300270080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (440250542678610211942600540160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-200352898073 : Int) * 440250542678610211942600540160000 ≤ (-80222409545642620256144678531633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 228090224837307790755181774241792 rfl
  have hInt80 : (-80222409545642620256144678531633 : Int) * 1099511627776 < ((-200352898073 : Int)+1) * 440250542678610211942600540160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212160317841302421187418765918207 rfl
  have hBridge81 : (rdn ((q11EdgeS001G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082E0AtanValue.lo))) = N3.frac (-200352898073) 1099511627776 := root129_rdn_cert (-200352898073 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (220125271339305105971300270080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-200352897809 : Int)-1) * 220125271339305105971300270080000 < (-40111204720095318810066571116831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193939290345176820573921444102143 rfl
  have hInt84 : (-40111204720095318810066571116831 : Int) * 1099511627776 ≤ (-200352897809 : Int) * 220125271339305105971300270080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26185980994128285397378825977856 rfl
  have hBridge85 : (rup ((q11EdgeS001G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082E0AtanValue.hi))) = N3.frac (-200352897809) 1099511627776 := root129_rup_cert (-200352897809 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G001082E0.g.lo = N3.frac (-200352898073) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-200352898073 : Int) * 1099511627776 = (-200352898073 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082E0AtanValue.lo))) = q11EdgeS001G001082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G001082E0.g.hi = N3.frac (-200352897809) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-200352897809 : Int) * 1099511627776 = (-200352897809 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082E0AtanValue.hi))) = q11EdgeS001G001082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G001082E0.l.lo = N3.frac (1929674041815) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1929674041815 : Int) * 2199023255552 = (1929674041815 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082E0LogValue.lo) = q11EdgeS001G001082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G001082E0.l.hi = N3.frac (964837021017) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (964837021017 : Int) * 1099511627776 = (964837021017 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082E0LogValue.hi) = q11EdgeS001G001082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G001082E0.a.lo = N3.frac (846900479763) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (846900479763 : Int) * 549755813888 = (846900479763 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G001082E0AtanValue.lo = q11EdgeS001G001082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G001082E0.a.hi = N3.frac (211725119941) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (211725119941 : Int) * 137438953472 = (211725119941 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G001082E0AtanValue.hi = q11EdgeS001G001082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G001082E0_exact : edge (q11EdgeS001G001082X) q11EdgeS001G001082Y = q11EdgeS001G001082E0 := by
  rw [q11EdgeS001G001082E0U_exact]
  exact q11EdgeS001G001082E0AtU_exact

end Li2Lean.P0.Q11Data
end
