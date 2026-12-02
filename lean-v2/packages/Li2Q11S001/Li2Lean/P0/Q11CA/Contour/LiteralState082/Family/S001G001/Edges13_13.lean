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
def q11EdgeS001G001082F04U : Rat := ((1382162000287402106509 : Rat) / 200202768009426205000)
def q11EdgeS001G001082F04LogArgument : Rat := ((1910584462182118933084084886825810580167081 : Rat) / 40081148318636128665559733340702025000000)
def q11EdgeS001G001082F04AtanArgument : Rat := ((1382162000287402106509 : Rat) / 14583111590000000000)
theorem q11EdgeS001G001082F04U_exact : q11EdgeS001G001082X + frequencyEdge 4 = q11EdgeS001G001082F04U := by
  have hBridge1 : q11EdgeS001G001082X = N3.frac (481249544244984184009) (200202768009426205000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481249544244984184009 : Int) * 2 + (9 : Int) * 200202768009426205000) * (200202768009426205000 : Int) = (1382162000287402106509 : Int) * 200202768009426205000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G001082X + frequencyEdge 4) = N3.frac (1382162000287402106509) (200202768009426205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G001082F04U = N3.frac (1382162000287402106509) (200202768009426205000) := rfl
  have hInt9 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1382162000287402106509 : Int) * 200202768009426205000 = (1382162000287402106509 : Int) * 200202768009426205000 := rfl
  have hBridge12 : (q11EdgeS001G001082X + frequencyEdge 4) = q11EdgeS001G001082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G001082F04LogArgument_exact : q11EdgeS001G001082F04U ^ 2 + q11EdgeS001G001082Y ^ 2 = q11EdgeS001G001082F04LogArgument := by
  have hBridge1 : q11EdgeS001G001082F04U = N3.frac (1382162000287402106509) (200202768009426205000) := rfl
  have hInt2 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1382162000287402106509 : Int) * (1382162000287402106509 : Int) * (40081148318636128665559733340702025000000 : Int) = (1910371795038472540755984886825810580167081 : Int) * 200202768009426205000 * 200202768009426205000 := rfl
  have hBridge6 : (q11EdgeS001G001082F04U * q11EdgeS001G001082F04U) = N3.frac (1910371795038472540755984886825810580167081) (40081148318636128665559733340702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F04U ^ 2) = (q11EdgeS001G001082F04U * q11EdgeS001G001082F04U) := pow_two q11EdgeS001G001082F04U
  have hBridge8 : (q11EdgeS001G001082F04U ^ 2) = N3.frac (1910371795038472540755984886825810580167081) (40081148318636128665559733340702025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1910371795038472540755984886825810580167081 : Int) * 1603245932745445146622389333628081 + (8506685745855693124000000000000 : Int) * 40081148318636128665559733340702025000000) * (40081148318636128665559733340702025000000 : Int) = (1910584462182118933084084886825810580167081 : Int) * 40081148318636128665559733340702025000000 * 1603245932745445146622389333628081 := rfl
  have hBridge21 : ((q11EdgeS001G001082F04U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = N3.frac (1910584462182118933084084886825810580167081) (40081148318636128665559733340702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G001082F04LogArgument = N3.frac (1910584462182118933084084886825810580167081) (40081148318636128665559733340702025000000) := rfl
  have hInt23 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1910584462182118933084084886825810580167081 : Int) * 40081148318636128665559733340702025000000 = (1910584462182118933084084886825810580167081 : Int) * 40081148318636128665559733340702025000000 := rfl
  have hBridge26 : ((q11EdgeS001G001082F04U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = q11EdgeS001G001082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G001082F04AtanArgument_exact : q11EdgeS001G001082F04U / q11EdgeS001G001082Y = q11EdgeS001G001082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G001082F04U = N3.frac (1382162000287402106509) (200202768009426205000) := rfl
  have hBridge2 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2916622318000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1382162000287402106509 : Int) * 40040553601885241 * (14583111590000000000 : Int) = (1382162000287402106509 : Int) * 200202768009426205000 * (2916622318000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G001082F04U / q11EdgeS001G001082Y) = N3.frac (1382162000287402106509) (14583111590000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G001082F04AtanArgument = N3.frac (1382162000287402106509) (14583111590000000000) := rfl
  have hInt10 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1382162000287402106509 : Int) * 14583111590000000000 = (1382162000287402106509 : Int) * 14583111590000000000 := rfl
  have hBridge13 : (q11EdgeS001G001082F04U / q11EdgeS001G001082Y) = q11EdgeS001G001082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G001082F04LogK : Int := 6
def q11EdgeS001G001082F04LogDown : Rat := ((818928411539 : Rat) / 1099511627776)
def q11EdgeS001G001082F04LogUp : Rat := ((204732102885 : Rat) / 274877906944)
def q11EdgeS001G001082F04LogY : Rat := ((-280583216237 : Rat) / 1918440039315)
theorem q11EdgeS001G001082F04LogK_exact : logRed q11EdgeS001G001082F04LogArgument = q11EdgeS001G001082F04LogK := by
  have hBridge1 : q11EdgeS001G001082F04LogArgument = N3.frac (1910584462182118933084084886825810580167081) (40081148318636128665559733340702025000000) := rfl
  have hInt2 : (40081148318636128665559733340702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-14300140109629216921258164606445977192679 : Int) * 1910584462182118933084084886825810580167081 + (681657752998594181992130977712617090635486 : Int) * 40081148318636128665559733340702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G001082F04LogArgument.num = (1910584462182118933084084886825810580167081 : Int) ∧ q11EdgeS001G001082F04LogArgument.den = (40081148318636128665559733340702025000000 : Nat) := N3.canonical hInt2 (-14300140109629216921258164606445977192679) (681657752998594181992130977712617090635486) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1910584462182118933084084886825810580167081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1910584462182118933084084886825810580167081 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1910584462182118933084084886825810580167081 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40081148318636128665559733340702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40081148318636128665559733340702025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40081148318636128665559733340702025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2565193492392712234595822933804929600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1910584462182118933084084886825810580167081 : Int) * 1 * (2565193492392712234595822933804929600000000 : Int) = (1910584462182118933084084886825810580167081 : Int) * 40081148318636128665559733340702025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS001G001082F04LogArgument / pow2z (6 : Int)) = N3.frac (1910584462182118933084084886825810580167081) (2565193492392712234595822933804929600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2565193492392712234595822933804929600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2565193492392712234595822933804929599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1910584462182118933084084886825810580167081 : Int) * 3 ≤ (4 : Int) * 2565193492392712234595822933804929600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4529020583024492139131037074742286659498757 rfl
  have hBridge42 : (q11EdgeS001G001082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2565193492392712234595822933804929600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2565193492392712234595822933804929599999999 rfl
  have hInt45 : (2 : Int) * 2565193492392712234595822933804929600000000 ≤ (1910584462182118933084084886825810580167081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 601366401760932330060608792867572540501243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G001082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 134 = 6 := rfl
  have he : (Nat.log2 q11EdgeS001G001082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G001082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1910584462182118933084084886825810580167081 : Int) - (Nat.log2 40081148318636128665559733340702025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G001082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS001G001082F04LogDown_exact : rdn (q11EdgeS001G001082F04LogArgument / pow2z q11EdgeS001G001082F04LogK) = q11EdgeS001G001082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G001082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G001082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F04LogArgument = N3.frac (1910584462182118933084084886825810580167081) (40081148318636128665559733340702025000000) := rfl
  have hInt10 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2565193492392712234595822933804929600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1910584462182118933084084886825810580167081 : Int) * 1 * (2565193492392712234595822933804929600000000 : Int) = (1910584462182118933084084886825810580167081 : Int) * 40081148318636128665559733340702025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F04LogArgument / pow2z q11EdgeS001G001082F04LogK) = N3.frac (1910584462182118933084084886825810580167081) (2565193492392712234595822933804929600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2565193492392712234595822933804929600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818928411539 : Int) * 2565193492392712234595822933804929600000000 ≤ (1910584462182118933084084886825810580167081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2051390418622196927829986154427517960441856 rfl
  have hInt18 : (1910584462182118933084084886825810580167081 : Int) * 1099511627776 < ((818928411539 : Int)+1) * 2565193492392712234595822933804929600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 513803073770515306765836779377411639558143 rfl
  have hBridge19 : (rdn (q11EdgeS001G001082F04LogArgument / pow2z q11EdgeS001G001082F04LogK)) = N3.frac (818928411539) 1099511627776 := root129_rdn_cert (818928411539 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082F04LogDown = N3.frac (818928411539) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818928411539 : Int) * 1099511627776 = (818928411539 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G001082F04LogArgument / pow2z q11EdgeS001G001082F04LogK)) = q11EdgeS001G001082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082F04LogUp_exact : rup (q11EdgeS001G001082F04LogArgument / pow2z q11EdgeS001G001082F04LogK) = q11EdgeS001G001082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G001082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G001082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F04LogArgument = N3.frac (1910584462182118933084084886825810580167081) (40081148318636128665559733340702025000000) := rfl
  have hInt10 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2565193492392712234595822933804929600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1910584462182118933084084886825810580167081 : Int) * 1 * (2565193492392712234595822933804929600000000 : Int) = (1910584462182118933084084886825810580167081 : Int) * 40081148318636128665559733340702025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F04LogArgument / pow2z q11EdgeS001G001082F04LogK) = N3.frac (1910584462182118933084084886825810580167081) (2565193492392712234595822933804929600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2565193492392712234595822933804929600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818928411540 : Int)-1) * 2565193492392712234595822933804929600000000 < (1910584462182118933084084886825810580167081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2051390418622196927829986154427517960441855 rfl
  have hInt18 : (1910584462182118933084084886825810580167081 : Int) * 1099511627776 ≤ (818928411540 : Int) * 2565193492392712234595822933804929600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 513803073770515306765836779377411639558144 rfl
  have hBridge19 : (rup (q11EdgeS001G001082F04LogArgument / pow2z q11EdgeS001G001082F04LogK)) = N3.frac (818928411540) 1099511627776 := root129_rup_cert (818928411540 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082F04LogUp = N3.frac (204732102885) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818928411540 : Int) * 274877906944 = (204732102885 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G001082F04LogArgument / pow2z q11EdgeS001G001082F04LogK)) = q11EdgeS001G001082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082F04LogY_exact : logCoordinate q11EdgeS001G001082F04LogDown = q11EdgeS001G001082F04LogY := by
  have hBridge1 : q11EdgeS001G001082F04LogDown = N3.frac (818928411539) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((818928411539 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-280583216237 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G001082F04LogDown - (1 : Rat)) = N3.frac (-280583216237) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((818928411539 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1918440039315 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G001082F04LogDown + (1 : Rat)) = N3.frac (1918440039315) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-280583216237 : Int) * 1099511627776 * (1918440039315 : Int) = (-280583216237 : Int) * 1099511627776 * (1918440039315 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G001082F04LogDown - (1 : Rat)) / (q11EdgeS001G001082F04LogDown + (1 : Rat))) = N3.frac (-280583216237) (1918440039315) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G001082F04LogDown = ((q11EdgeS001G001082F04LogDown - (1 : Rat)) / (q11EdgeS001G001082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G001082F04LogDown = N3.frac (-280583216237) (1918440039315) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G001082F04LogY = N3.frac (-280583216237) (1918440039315) := rfl
  have hInt23 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-280583216237 : Int) * 1918440039315 = (-280583216237 : Int) * 1918440039315 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G001082F04LogDown = q11EdgeS001G001082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G001082F04LogH0 : Rat := ((1939701853061290910840193969409568215055669143950548329362360013847413145054492105339405691282873928494819689938229780472884 : Rat) / 1925791476046640145079217557390874935538139329198772801693482250725318445308172855546215725970467209413712291710587880859375)
def q11EdgeS001G001082F04LogH1 : Rat := ((176691445096574953895566963833440090170629300246087255662231904084889722210701228436084077959412861 : Rat) / 523254293142720866407166783019514583453616232348224709057313558004461793104229472217241689246484375)
def q11EdgeS001G001082F04LogH2 : Rat := ((28876358546441056374560355471975203111832967811619095041365444836391971744 : Rat) / 142172742323249074235990493606297874570808180464306818558019871681843109375)
def q11EdgeS001G001082F04LogH3 : Rat := ((5611929980597317418535659050645364425109621011301 : Rat) / 38629570601917130922482806923490699056643319694375)
def q11EdgeS001G001082F04LogH4 : Rat := ((508556500000264421065716 : Rat) / 4498281558768480689151275)
def q11EdgeS001G001082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082F04LogP1 : Rat := ((78726941233899100440169 : Rat) / 3680412184446938745669225)
def q11EdgeS001G001082F04LogP2 : Rat := ((6197931276045802415321306972778266089548748561 : Rat) / 13545433847425487466325140090055180188693112100625)
def q11EdgeS001G001082F04LogP3 : Rat := ((487944171341003150105759985656087875620330351392490201914778205346809 : Rat) / 49852779775684740316516147108701852122231439903068624689175799161165765625)
def q11EdgeS001G001082F04LogP4 : Rat := ((38414352102586748620874638012807857514651216729347598986535226229190035298128820841199570721 : Rat) / 183478778114980044064850690149699918873345951602624248630486572287278810569015529219032800125390625)
def q11EdgeS001G001082F04LogP5 : Rat := ((3024244440518655306844384120223007040615667860094339635170476956418801218311872068041600499337381913878224944691849 : Rat) / 675277530561808882040764598046150951422464440108660592801610659345241532770398274022699020794839151352860154236180166015625)
def q11EdgeS001G001082F04LogP6 : Rat := ((238089514345658239889770385433914855661973147205352275327777526360410824355217371372216777550092140700725572610713843214746654115966482481 : Rat) / 2485299651362921467030155423384295473293337103119400321802701759387926686915051748124309611208336363758901659872895297181991618086622759492431640625)
theorem q11EdgeS001G001082F04LogH6_exact : hsum (q11EdgeS001G001082F04LogY ^ 2) 6 0 = q11EdgeS001G001082F04LogH6 := by
  have hBridge1 : q11EdgeS001G001082F04LogY = N3.frac (-280583216237) (1918440039315) := rfl
  have hInt2 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280583216237 : Int) * (-280583216237 : Int) * (3680412184446938745669225 : Int) = (78726941233899100440169 : Int) * 1918440039315 * 1918440039315 := rfl
  have hBridge6 : (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogY) = N3.frac (78726941233899100440169) (3680412184446938745669225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F04LogY ^ 2) = (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogY) := pow_two q11EdgeS001G001082F04LogY
  have hBridge8 : (q11EdgeS001G001082F04LogY ^ 2) = N3.frac (78726941233899100440169) (3680412184446938745669225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G001082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G001082F04LogH5_exact : hsum (q11EdgeS001G001082F04LogY ^ 2) 5 1 = q11EdgeS001G001082F04LogH5 := by
  have hBridge1 : q11EdgeS001G001082F04LogY = N3.frac (-280583216237) (1918440039315) := rfl
  have hInt2 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280583216237 : Int) * (-280583216237 : Int) * (3680412184446938745669225 : Int) = (78726941233899100440169 : Int) * 1918440039315 * 1918440039315 := rfl
  have hBridge6 : (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogY) = N3.frac (78726941233899100440169) (3680412184446938745669225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F04LogY ^ 2) = (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogY) := pow_two q11EdgeS001G001082F04LogY
  have hBridge8 : (q11EdgeS001G001082F04LogY ^ 2) = N3.frac (78726941233899100440169) (3680412184446938745669225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78726941233899100440169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3680412184446938745669225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G001082F04LogY ^ 2) * q11EdgeS001G001082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082F04LogY ^ 2) * q11EdgeS001G001082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082F04LogY ^ 2) * q11EdgeS001G001082F04LogH6)) = q11EdgeS001G001082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F04LogY ^ 2) 5 0 q11EdgeS001G001082F04LogH6 q11EdgeS001G001082F04LogH5 q11EdgeS001G001082F04LogH6_exact hBridge32
theorem q11EdgeS001G001082F04LogH4_exact : hsum (q11EdgeS001G001082F04LogY ^ 2) 4 2 = q11EdgeS001G001082F04LogH4 := by
  have hBridge1 : q11EdgeS001G001082F04LogY = N3.frac (-280583216237) (1918440039315) := rfl
  have hInt2 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280583216237 : Int) * (-280583216237 : Int) * (3680412184446938745669225 : Int) = (78726941233899100440169 : Int) * 1918440039315 * 1918440039315 := rfl
  have hBridge6 : (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogY) = N3.frac (78726941233899100440169) (3680412184446938745669225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F04LogY ^ 2) = (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogY) := pow_two q11EdgeS001G001082F04LogY
  have hBridge8 : (q11EdgeS001G001082F04LogY ^ 2) = N3.frac (78726941233899100440169) (3680412184446938745669225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F04LogH4 = N3.frac (508556500000264421065716) (4498281558768480689151275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40484534028916326202361475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78726941233899100440169 : Int) * (1 : Int) * (40484534028916326202361475 : Int) = (78726941233899100440169 : Int) * 3680412184446938745669225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G001082F04LogY ^ 2) * q11EdgeS001G001082F04LogH5) = N3.frac (78726941233899100440169) (40484534028916326202361475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40484534028916326202361475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4498281558768480689151275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40484534028916326202361475 + (78726941233899100440169 : Int) * 9) * (4498281558768480689151275 : Int) = (508556500000264421065716 : Int) * 9 * 40484534028916326202361475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082F04LogY ^ 2) * q11EdgeS001G001082F04LogH5)) = N3.frac (508556500000264421065716) (4498281558768480689151275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4498281558768480689151275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4498281558768480689151275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (508556500000264421065716 : Int) * 4498281558768480689151275 = (508556500000264421065716 : Int) * 4498281558768480689151275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082F04LogY ^ 2) * q11EdgeS001G001082F04LogH5)) = q11EdgeS001G001082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F04LogY ^ 2) 4 1 q11EdgeS001G001082F04LogH5 q11EdgeS001G001082F04LogH4 q11EdgeS001G001082F04LogH5_exact hBridge32
theorem q11EdgeS001G001082F04LogH3_exact : hsum (q11EdgeS001G001082F04LogY ^ 2) 3 3 = q11EdgeS001G001082F04LogH3 := by
  have hBridge1 : q11EdgeS001G001082F04LogY = N3.frac (-280583216237) (1918440039315) := rfl
  have hInt2 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280583216237 : Int) * (-280583216237 : Int) * (3680412184446938745669225 : Int) = (78726941233899100440169 : Int) * 1918440039315 * 1918440039315 := rfl
  have hBridge6 : (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogY) = N3.frac (78726941233899100440169) (3680412184446938745669225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F04LogY ^ 2) = (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogY) := pow_two q11EdgeS001G001082F04LogY
  have hBridge8 : (q11EdgeS001G001082F04LogY ^ 2) = N3.frac (78726941233899100440169) (3680412184446938745669225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F04LogH3 = N3.frac (5611929980597317418535659050645364425109621011301) (38629570601917130922482806923490699056643319694375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F04LogH4 = N3.frac (508556500000264421065716) (4498281558768480689151275) := rfl
  have hInt19 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4498281558768480689151275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5518510085988161560354686703355814150949045670625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78726941233899100440169 : Int) * (508556500000264421065716 : Int) * (5518510085988161560354686703355814150949045670625 : Int) = (13345699229879408311567478184221467737225048668 : Int) * 3680412184446938745669225 * 4498281558768480689151275 := rfl
  have hBridge23 : ((q11EdgeS001G001082F04LogY ^ 2) * q11EdgeS001G001082F04LogH4) = N3.frac (13345699229879408311567478184221467737225048668) (5518510085988161560354686703355814150949045670625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5518510085988161560354686703355814150949045670625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38629570601917130922482806923490699056643319694375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5518510085988161560354686703355814150949045670625 + (13345699229879408311567478184221467737225048668 : Int) * 7) * (38629570601917130922482806923490699056643319694375 : Int) = (5611929980597317418535659050645364425109621011301 : Int) * 7 * 5518510085988161560354686703355814150949045670625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082F04LogY ^ 2) * q11EdgeS001G001082F04LogH4)) = N3.frac (5611929980597317418535659050645364425109621011301) (38629570601917130922482806923490699056643319694375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38629570601917130922482806923490699056643319694375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38629570601917130922482806923490699056643319694375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5611929980597317418535659050645364425109621011301 : Int) * 38629570601917130922482806923490699056643319694375 = (5611929980597317418535659050645364425109621011301 : Int) * 38629570601917130922482806923490699056643319694375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082F04LogY ^ 2) * q11EdgeS001G001082F04LogH4)) = q11EdgeS001G001082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F04LogY ^ 2) 3 2 q11EdgeS001G001082F04LogH4 q11EdgeS001G001082F04LogH3 q11EdgeS001G001082F04LogH4_exact hBridge32
theorem q11EdgeS001G001082F04LogH2_exact : hsum (q11EdgeS001G001082F04LogY ^ 2) 2 4 = q11EdgeS001G001082F04LogH2 := by
  have hBridge1 : q11EdgeS001G001082F04LogY = N3.frac (-280583216237) (1918440039315) := rfl
  have hInt2 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280583216237 : Int) * (-280583216237 : Int) * (3680412184446938745669225 : Int) = (78726941233899100440169 : Int) * 1918440039315 * 1918440039315 := rfl
  have hBridge6 : (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogY) = N3.frac (78726941233899100440169) (3680412184446938745669225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F04LogY ^ 2) = (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogY) := pow_two q11EdgeS001G001082F04LogY
  have hBridge8 : (q11EdgeS001G001082F04LogY ^ 2) = N3.frac (78726941233899100440169) (3680412184446938745669225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F04LogH2 = N3.frac (28876358546441056374560355471975203111832967811619095041365444836391971744) (142172742323249074235990493606297874570808180464306818558019871681843109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F04LogH3 = N3.frac (5611929980597317418535659050645364425109621011301) (38629570601917130922482806923490699056643319694375) := rfl
  have hInt19 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38629570601917130922482806923490699056643319694375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (142172742323249074235990493606297874570808180464306818558019871681843109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78726941233899100440169 : Int) * (5611929980597317418535659050645364425109621011301 : Int) * (142172742323249074235990493606297874570808180464306818558019871681843109375 : Int) = (441810081791241527362256750715628197671331718757731329761470500023349869 : Int) * 3680412184446938745669225 * 38629570601917130922482806923490699056643319694375 := rfl
  have hBridge23 : ((q11EdgeS001G001082F04LogY ^ 2) * q11EdgeS001G001082F04LogH3) = N3.frac (441810081791241527362256750715628197671331718757731329761470500023349869) (142172742323249074235990493606297874570808180464306818558019871681843109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (142172742323249074235990493606297874570808180464306818558019871681843109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (142172742323249074235990493606297874570808180464306818558019871681843109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 142172742323249074235990493606297874570808180464306818558019871681843109375 + (441810081791241527362256750715628197671331718757731329761470500023349869 : Int) * 5) * (142172742323249074235990493606297874570808180464306818558019871681843109375 : Int) = (28876358546441056374560355471975203111832967811619095041365444836391971744 : Int) * 5 * 142172742323249074235990493606297874570808180464306818558019871681843109375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082F04LogY ^ 2) * q11EdgeS001G001082F04LogH3)) = N3.frac (28876358546441056374560355471975203111832967811619095041365444836391971744) (142172742323249074235990493606297874570808180464306818558019871681843109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (142172742323249074235990493606297874570808180464306818558019871681843109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (142172742323249074235990493606297874570808180464306818558019871681843109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28876358546441056374560355471975203111832967811619095041365444836391971744 : Int) * 142172742323249074235990493606297874570808180464306818558019871681843109375 = (28876358546441056374560355471975203111832967811619095041365444836391971744 : Int) * 142172742323249074235990493606297874570808180464306818558019871681843109375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082F04LogY ^ 2) * q11EdgeS001G001082F04LogH3)) = q11EdgeS001G001082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F04LogY ^ 2) 2 3 q11EdgeS001G001082F04LogH3 q11EdgeS001G001082F04LogH2 q11EdgeS001G001082F04LogH3_exact hBridge32
theorem q11EdgeS001G001082F04LogH1_exact : hsum (q11EdgeS001G001082F04LogY ^ 2) 1 5 = q11EdgeS001G001082F04LogH1 := by
  have hBridge1 : q11EdgeS001G001082F04LogY = N3.frac (-280583216237) (1918440039315) := rfl
  have hInt2 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280583216237 : Int) * (-280583216237 : Int) * (3680412184446938745669225 : Int) = (78726941233899100440169 : Int) * 1918440039315 * 1918440039315 := rfl
  have hBridge6 : (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogY) = N3.frac (78726941233899100440169) (3680412184446938745669225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F04LogY ^ 2) = (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogY) := pow_two q11EdgeS001G001082F04LogY
  have hBridge8 : (q11EdgeS001G001082F04LogY ^ 2) = N3.frac (78726941233899100440169) (3680412184446938745669225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F04LogH1 = N3.frac (176691445096574953895566963833440090170629300246087255662231904084889722210701228436084077959412861) (523254293142720866407166783019514583453616232348224709057313558004461793104229472217241689246484375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F04LogH2 = N3.frac (28876358546441056374560355471975203111832967811619095041365444836391971744) (142172742323249074235990493606297874570808180464306818558019871681843109375) := rfl
  have hInt19 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (142172742323249074235990493606297874570808180464306818558019871681843109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (523254293142720866407166783019514583453616232348224709057313558004461793104229472217241689246484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78726941233899100440169 : Int) * (28876358546441056374560355471975203111832967811619095041365444836391971744 : Int) * (523254293142720866407166783019514583453616232348224709057313558004461793104229472217241689246484375 : Int) = (2273347382334665093178036160268562352757222796679019309794051416735791175958071030336848210584736 : Int) * 3680412184446938745669225 * 142172742323249074235990493606297874570808180464306818558019871681843109375 := rfl
  have hBridge23 : ((q11EdgeS001G001082F04LogY ^ 2) * q11EdgeS001G001082F04LogH2) = N3.frac (2273347382334665093178036160268562352757222796679019309794051416735791175958071030336848210584736) (523254293142720866407166783019514583453616232348224709057313558004461793104229472217241689246484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (523254293142720866407166783019514583453616232348224709057313558004461793104229472217241689246484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (523254293142720866407166783019514583453616232348224709057313558004461793104229472217241689246484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 523254293142720866407166783019514583453616232348224709057313558004461793104229472217241689246484375 + (2273347382334665093178036160268562352757222796679019309794051416735791175958071030336848210584736 : Int) * 3) * (523254293142720866407166783019514583453616232348224709057313558004461793104229472217241689246484375 : Int) = (176691445096574953895566963833440090170629300246087255662231904084889722210701228436084077959412861 : Int) * 3 * 523254293142720866407166783019514583453616232348224709057313558004461793104229472217241689246484375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082F04LogY ^ 2) * q11EdgeS001G001082F04LogH2)) = N3.frac (176691445096574953895566963833440090170629300246087255662231904084889722210701228436084077959412861) (523254293142720866407166783019514583453616232348224709057313558004461793104229472217241689246484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (523254293142720866407166783019514583453616232348224709057313558004461793104229472217241689246484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (523254293142720866407166783019514583453616232348224709057313558004461793104229472217241689246484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (176691445096574953895566963833440090170629300246087255662231904084889722210701228436084077959412861 : Int) * 523254293142720866407166783019514583453616232348224709057313558004461793104229472217241689246484375 = (176691445096574953895566963833440090170629300246087255662231904084889722210701228436084077959412861 : Int) * 523254293142720866407166783019514583453616232348224709057313558004461793104229472217241689246484375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082F04LogY ^ 2) * q11EdgeS001G001082F04LogH2)) = q11EdgeS001G001082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F04LogY ^ 2) 1 4 q11EdgeS001G001082F04LogH2 q11EdgeS001G001082F04LogH1 q11EdgeS001G001082F04LogH2_exact hBridge32
theorem q11EdgeS001G001082F04LogH0_exact : hsum (q11EdgeS001G001082F04LogY ^ 2) 0 6 = q11EdgeS001G001082F04LogH0 := by
  have hBridge1 : q11EdgeS001G001082F04LogY = N3.frac (-280583216237) (1918440039315) := rfl
  have hInt2 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280583216237 : Int) * (-280583216237 : Int) * (3680412184446938745669225 : Int) = (78726941233899100440169 : Int) * 1918440039315 * 1918440039315 := rfl
  have hBridge6 : (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogY) = N3.frac (78726941233899100440169) (3680412184446938745669225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F04LogY ^ 2) = (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogY) := pow_two q11EdgeS001G001082F04LogY
  have hBridge8 : (q11EdgeS001G001082F04LogY ^ 2) = N3.frac (78726941233899100440169) (3680412184446938745669225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F04LogH0 = N3.frac (1939701853061290910840193969409568215055669143950548329362360013847413145054492105339405691282873928494819689938229780472884) (1925791476046640145079217557390874935538139329198772801693482250725318445308172855546215725970467209413712291710587880859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F04LogH1 = N3.frac (176691445096574953895566963833440090170629300246087255662231904084889722210701228436084077959412861) (523254293142720866407166783019514583453616232348224709057313558004461793104229472217241689246484375) := rfl
  have hInt19 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (523254293142720866407166783019514583453616232348224709057313558004461793104229472217241689246484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1925791476046640145079217557390874935538139329198772801693482250725318445308172855546215725970467209413712291710587880859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78726941233899100440169 : Int) * (176691445096574953895566963833440090170629300246087255662231904084889722210701228436084077959412861 : Int) * (1925791476046640145079217557390874935538139329198772801693482250725318445308172855546215725970467209413712291710587880859375 : Int) = (13910377014650765760976412018693279517529814751775527668877763122094699746319249793189965312406719081107398227641899613509 : Int) * 3680412184446938745669225 * 523254293142720866407166783019514583453616232348224709057313558004461793104229472217241689246484375 := rfl
  have hBridge23 : ((q11EdgeS001G001082F04LogY ^ 2) * q11EdgeS001G001082F04LogH1) = N3.frac (13910377014650765760976412018693279517529814751775527668877763122094699746319249793189965312406719081107398227641899613509) (1925791476046640145079217557390874935538139329198772801693482250725318445308172855546215725970467209413712291710587880859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1925791476046640145079217557390874935538139329198772801693482250725318445308172855546215725970467209413712291710587880859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1925791476046640145079217557390874935538139329198772801693482250725318445308172855546215725970467209413712291710587880859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1925791476046640145079217557390874935538139329198772801693482250725318445308172855546215725970467209413712291710587880859375 + (13910377014650765760976412018693279517529814751775527668877763122094699746319249793189965312406719081107398227641899613509 : Int) * 1) * (1925791476046640145079217557390874935538139329198772801693482250725318445308172855546215725970467209413712291710587880859375 : Int) = (1939701853061290910840193969409568215055669143950548329362360013847413145054492105339405691282873928494819689938229780472884 : Int) * 1 * 1925791476046640145079217557390874935538139329198772801693482250725318445308172855546215725970467209413712291710587880859375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082F04LogY ^ 2) * q11EdgeS001G001082F04LogH1)) = N3.frac (1939701853061290910840193969409568215055669143950548329362360013847413145054492105339405691282873928494819689938229780472884) (1925791476046640145079217557390874935538139329198772801693482250725318445308172855546215725970467209413712291710587880859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1925791476046640145079217557390874935538139329198772801693482250725318445308172855546215725970467209413712291710587880859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1925791476046640145079217557390874935538139329198772801693482250725318445308172855546215725970467209413712291710587880859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1939701853061290910840193969409568215055669143950548329362360013847413145054492105339405691282873928494819689938229780472884 : Int) * 1925791476046640145079217557390874935538139329198772801693482250725318445308172855546215725970467209413712291710587880859375 = (1939701853061290910840193969409568215055669143950548329362360013847413145054492105339405691282873928494819689938229780472884 : Int) * 1925791476046640145079217557390874935538139329198772801693482250725318445308172855546215725970467209413712291710587880859375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082F04LogY ^ 2) * q11EdgeS001G001082F04LogH1)) = q11EdgeS001G001082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F04LogY ^ 2) 0 5 q11EdgeS001G001082F04LogH1 q11EdgeS001G001082F04LogH0 q11EdgeS001G001082F04LogH1_exact hBridge32
theorem q11EdgeS001G001082F04LogP0_exact : (q11EdgeS001G001082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G001082F04LogP0 := by
  have hBridge1 : q11EdgeS001G001082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G001082F04LogP1_exact : (q11EdgeS001G001082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G001082F04LogP1 := by
  have hBridge1 : q11EdgeS001G001082F04LogP1 = N3.frac (78726941233899100440169) (3680412184446938745669225) := rfl
  have hBridge2 : q11EdgeS001G001082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082F04LogY = N3.frac (-280583216237) (1918440039315) := rfl
  have hInt4 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280583216237 : Int) * (-280583216237 : Int) * (3680412184446938745669225 : Int) = (78726941233899100440169 : Int) * 1918440039315 * 1918440039315 := rfl
  have hBridge8 : (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogY) = N3.frac (78726941233899100440169) (3680412184446938745669225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F04LogY ^ 2) = (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogY) := pow_two q11EdgeS001G001082F04LogY
  have hBridge10 : (q11EdgeS001G001082F04LogY ^ 2) = N3.frac (78726941233899100440169) (3680412184446938745669225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78726941233899100440169 : Int) * (3680412184446938745669225 : Int) = (78726941233899100440169 : Int) * 1 * 3680412184446938745669225 := rfl
  have hBridge15 : (q11EdgeS001G001082F04LogP0 * (q11EdgeS001G001082F04LogY ^ 2)) = N3.frac (78726941233899100440169) (3680412184446938745669225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78726941233899100440169 : Int) * 3680412184446938745669225 = (78726941233899100440169 : Int) * 3680412184446938745669225 := rfl
  have hBridge19 : (q11EdgeS001G001082F04LogP0 * (q11EdgeS001G001082F04LogY ^ 2)) = q11EdgeS001G001082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F04LogY ^ 2) 0 q11EdgeS001G001082F04LogP0 q11EdgeS001G001082F04LogP1 q11EdgeS001G001082F04LogP0_exact hBridge19
theorem q11EdgeS001G001082F04LogP2_exact : (q11EdgeS001G001082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G001082F04LogP2 := by
  have hBridge1 : q11EdgeS001G001082F04LogP2 = N3.frac (6197931276045802415321306972778266089548748561) (13545433847425487466325140090055180188693112100625) := rfl
  have hBridge2 : q11EdgeS001G001082F04LogP1 = N3.frac (78726941233899100440169) (3680412184446938745669225) := rfl
  have hBridge3 : q11EdgeS001G001082F04LogY = N3.frac (-280583216237) (1918440039315) := rfl
  have hInt4 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280583216237 : Int) * (-280583216237 : Int) * (3680412184446938745669225 : Int) = (78726941233899100440169 : Int) * 1918440039315 * 1918440039315 := rfl
  have hBridge8 : (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogY) = N3.frac (78726941233899100440169) (3680412184446938745669225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F04LogY ^ 2) = (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogY) := pow_two q11EdgeS001G001082F04LogY
  have hBridge10 : (q11EdgeS001G001082F04LogY ^ 2) = N3.frac (78726941233899100440169) (3680412184446938745669225) := hBridge9.trans hBridge8
  have hInt11 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13545433847425487466325140090055180188693112100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78726941233899100440169 : Int) * (78726941233899100440169 : Int) * (13545433847425487466325140090055180188693112100625 : Int) = (6197931276045802415321306972778266089548748561 : Int) * 3680412184446938745669225 * 3680412184446938745669225 := rfl
  have hBridge15 : (q11EdgeS001G001082F04LogP1 * (q11EdgeS001G001082F04LogY ^ 2)) = N3.frac (6197931276045802415321306972778266089548748561) (13545433847425487466325140090055180188693112100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13545433847425487466325140090055180188693112100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13545433847425487466325140090055180188693112100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6197931276045802415321306972778266089548748561 : Int) * 13545433847425487466325140090055180188693112100625 = (6197931276045802415321306972778266089548748561 : Int) * 13545433847425487466325140090055180188693112100625 := rfl
  have hBridge19 : (q11EdgeS001G001082F04LogP1 * (q11EdgeS001G001082F04LogY ^ 2)) = q11EdgeS001G001082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F04LogY ^ 2) 1 q11EdgeS001G001082F04LogP1 q11EdgeS001G001082F04LogP2 q11EdgeS001G001082F04LogP1_exact hBridge19
theorem q11EdgeS001G001082F04LogP3_exact : (q11EdgeS001G001082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G001082F04LogP3 := by
  have hBridge1 : q11EdgeS001G001082F04LogP3 = N3.frac (487944171341003150105759985656087875620330351392490201914778205346809) (49852779775684740316516147108701852122231439903068624689175799161165765625) := rfl
  have hBridge2 : q11EdgeS001G001082F04LogP2 = N3.frac (6197931276045802415321306972778266089548748561) (13545433847425487466325140090055180188693112100625) := rfl
  have hBridge3 : q11EdgeS001G001082F04LogY = N3.frac (-280583216237) (1918440039315) := rfl
  have hInt4 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280583216237 : Int) * (-280583216237 : Int) * (3680412184446938745669225 : Int) = (78726941233899100440169 : Int) * 1918440039315 * 1918440039315 := rfl
  have hBridge8 : (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogY) = N3.frac (78726941233899100440169) (3680412184446938745669225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F04LogY ^ 2) = (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogY) := pow_two q11EdgeS001G001082F04LogY
  have hBridge10 : (q11EdgeS001G001082F04LogY ^ 2) = N3.frac (78726941233899100440169) (3680412184446938745669225) := hBridge9.trans hBridge8
  have hInt11 : (13545433847425487466325140090055180188693112100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49852779775684740316516147108701852122231439903068624689175799161165765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6197931276045802415321306972778266089548748561 : Int) * (78726941233899100440169 : Int) * (49852779775684740316516147108701852122231439903068624689175799161165765625 : Int) = (487944171341003150105759985656087875620330351392490201914778205346809 : Int) * 13545433847425487466325140090055180188693112100625 * 3680412184446938745669225 := rfl
  have hBridge15 : (q11EdgeS001G001082F04LogP2 * (q11EdgeS001G001082F04LogY ^ 2)) = N3.frac (487944171341003150105759985656087875620330351392490201914778205346809) (49852779775684740316516147108701852122231439903068624689175799161165765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49852779775684740316516147108701852122231439903068624689175799161165765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49852779775684740316516147108701852122231439903068624689175799161165765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (487944171341003150105759985656087875620330351392490201914778205346809 : Int) * 49852779775684740316516147108701852122231439903068624689175799161165765625 = (487944171341003150105759985656087875620330351392490201914778205346809 : Int) * 49852779775684740316516147108701852122231439903068624689175799161165765625 := rfl
  have hBridge19 : (q11EdgeS001G001082F04LogP2 * (q11EdgeS001G001082F04LogY ^ 2)) = q11EdgeS001G001082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F04LogY ^ 2) 2 q11EdgeS001G001082F04LogP2 q11EdgeS001G001082F04LogP3 q11EdgeS001G001082F04LogP2_exact hBridge19
theorem q11EdgeS001G001082F04LogP4_exact : (q11EdgeS001G001082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G001082F04LogP4 := by
  have hBridge1 : q11EdgeS001G001082F04LogP4 = N3.frac (38414352102586748620874638012807857514651216729347598986535226229190035298128820841199570721) (183478778114980044064850690149699918873345951602624248630486572287278810569015529219032800125390625) := rfl
  have hBridge2 : q11EdgeS001G001082F04LogP3 = N3.frac (487944171341003150105759985656087875620330351392490201914778205346809) (49852779775684740316516147108701852122231439903068624689175799161165765625) := rfl
  have hBridge3 : q11EdgeS001G001082F04LogY = N3.frac (-280583216237) (1918440039315) := rfl
  have hInt4 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280583216237 : Int) * (-280583216237 : Int) * (3680412184446938745669225 : Int) = (78726941233899100440169 : Int) * 1918440039315 * 1918440039315 := rfl
  have hBridge8 : (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogY) = N3.frac (78726941233899100440169) (3680412184446938745669225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F04LogY ^ 2) = (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogY) := pow_two q11EdgeS001G001082F04LogY
  have hBridge10 : (q11EdgeS001G001082F04LogY ^ 2) = N3.frac (78726941233899100440169) (3680412184446938745669225) := hBridge9.trans hBridge8
  have hInt11 : (49852779775684740316516147108701852122231439903068624689175799161165765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183478778114980044064850690149699918873345951602624248630486572287278810569015529219032800125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (487944171341003150105759985656087875620330351392490201914778205346809 : Int) * (78726941233899100440169 : Int) * (183478778114980044064850690149699918873345951602624248630486572287278810569015529219032800125390625 : Int) = (38414352102586748620874638012807857514651216729347598986535226229190035298128820841199570721 : Int) * 49852779775684740316516147108701852122231439903068624689175799161165765625 * 3680412184446938745669225 := rfl
  have hBridge15 : (q11EdgeS001G001082F04LogP3 * (q11EdgeS001G001082F04LogY ^ 2)) = N3.frac (38414352102586748620874638012807857514651216729347598986535226229190035298128820841199570721) (183478778114980044064850690149699918873345951602624248630486572287278810569015529219032800125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183478778114980044064850690149699918873345951602624248630486572287278810569015529219032800125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183478778114980044064850690149699918873345951602624248630486572287278810569015529219032800125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38414352102586748620874638012807857514651216729347598986535226229190035298128820841199570721 : Int) * 183478778114980044064850690149699918873345951602624248630486572287278810569015529219032800125390625 = (38414352102586748620874638012807857514651216729347598986535226229190035298128820841199570721 : Int) * 183478778114980044064850690149699918873345951602624248630486572287278810569015529219032800125390625 := rfl
  have hBridge19 : (q11EdgeS001G001082F04LogP3 * (q11EdgeS001G001082F04LogY ^ 2)) = q11EdgeS001G001082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F04LogY ^ 2) 3 q11EdgeS001G001082F04LogP3 q11EdgeS001G001082F04LogP4 q11EdgeS001G001082F04LogP3_exact hBridge19
theorem q11EdgeS001G001082F04LogP5_exact : (q11EdgeS001G001082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G001082F04LogP5 := by
  have hBridge1 : q11EdgeS001G001082F04LogP5 = N3.frac (3024244440518655306844384120223007040615667860094339635170476956418801218311872068041600499337381913878224944691849) (675277530561808882040764598046150951422464440108660592801610659345241532770398274022699020794839151352860154236180166015625) := rfl
  have hBridge2 : q11EdgeS001G001082F04LogP4 = N3.frac (38414352102586748620874638012807857514651216729347598986535226229190035298128820841199570721) (183478778114980044064850690149699918873345951602624248630486572287278810569015529219032800125390625) := rfl
  have hBridge3 : q11EdgeS001G001082F04LogY = N3.frac (-280583216237) (1918440039315) := rfl
  have hInt4 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280583216237 : Int) * (-280583216237 : Int) * (3680412184446938745669225 : Int) = (78726941233899100440169 : Int) * 1918440039315 * 1918440039315 := rfl
  have hBridge8 : (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogY) = N3.frac (78726941233899100440169) (3680412184446938745669225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F04LogY ^ 2) = (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogY) := pow_two q11EdgeS001G001082F04LogY
  have hBridge10 : (q11EdgeS001G001082F04LogY ^ 2) = N3.frac (78726941233899100440169) (3680412184446938745669225) := hBridge9.trans hBridge8
  have hInt11 : (183478778114980044064850690149699918873345951602624248630486572287278810569015529219032800125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (675277530561808882040764598046150951422464440108660592801610659345241532770398274022699020794839151352860154236180166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38414352102586748620874638012807857514651216729347598986535226229190035298128820841199570721 : Int) * (78726941233899100440169 : Int) * (675277530561808882040764598046150951422464440108660592801610659345241532770398274022699020794839151352860154236180166015625 : Int) = (3024244440518655306844384120223007040615667860094339635170476956418801218311872068041600499337381913878224944691849 : Int) * 183478778114980044064850690149699918873345951602624248630486572287278810569015529219032800125390625 * 3680412184446938745669225 := rfl
  have hBridge15 : (q11EdgeS001G001082F04LogP4 * (q11EdgeS001G001082F04LogY ^ 2)) = N3.frac (3024244440518655306844384120223007040615667860094339635170476956418801218311872068041600499337381913878224944691849) (675277530561808882040764598046150951422464440108660592801610659345241532770398274022699020794839151352860154236180166015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (675277530561808882040764598046150951422464440108660592801610659345241532770398274022699020794839151352860154236180166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (675277530561808882040764598046150951422464440108660592801610659345241532770398274022699020794839151352860154236180166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3024244440518655306844384120223007040615667860094339635170476956418801218311872068041600499337381913878224944691849 : Int) * 675277530561808882040764598046150951422464440108660592801610659345241532770398274022699020794839151352860154236180166015625 = (3024244440518655306844384120223007040615667860094339635170476956418801218311872068041600499337381913878224944691849 : Int) * 675277530561808882040764598046150951422464440108660592801610659345241532770398274022699020794839151352860154236180166015625 := rfl
  have hBridge19 : (q11EdgeS001G001082F04LogP4 * (q11EdgeS001G001082F04LogY ^ 2)) = q11EdgeS001G001082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F04LogY ^ 2) 4 q11EdgeS001G001082F04LogP4 q11EdgeS001G001082F04LogP5 q11EdgeS001G001082F04LogP4_exact hBridge19
theorem q11EdgeS001G001082F04LogP6_exact : (q11EdgeS001G001082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G001082F04LogP6 := by
  have hBridge1 : q11EdgeS001G001082F04LogP6 = N3.frac (238089514345658239889770385433914855661973147205352275327777526360410824355217371372216777550092140700725572610713843214746654115966482481) (2485299651362921467030155423384295473293337103119400321802701759387926686915051748124309611208336363758901659872895297181991618086622759492431640625) := rfl
  have hBridge2 : q11EdgeS001G001082F04LogP5 = N3.frac (3024244440518655306844384120223007040615667860094339635170476956418801218311872068041600499337381913878224944691849) (675277530561808882040764598046150951422464440108660592801610659345241532770398274022699020794839151352860154236180166015625) := rfl
  have hBridge3 : q11EdgeS001G001082F04LogY = N3.frac (-280583216237) (1918440039315) := rfl
  have hInt4 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280583216237 : Int) * (-280583216237 : Int) * (3680412184446938745669225 : Int) = (78726941233899100440169 : Int) * 1918440039315 * 1918440039315 := rfl
  have hBridge8 : (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogY) = N3.frac (78726941233899100440169) (3680412184446938745669225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F04LogY ^ 2) = (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogY) := pow_two q11EdgeS001G001082F04LogY
  have hBridge10 : (q11EdgeS001G001082F04LogY ^ 2) = N3.frac (78726941233899100440169) (3680412184446938745669225) := hBridge9.trans hBridge8
  have hInt11 : (675277530561808882040764598046150951422464440108660592801610659345241532770398274022699020794839151352860154236180166015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2485299651362921467030155423384295473293337103119400321802701759387926686915051748124309611208336363758901659872895297181991618086622759492431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3024244440518655306844384120223007040615667860094339635170476956418801218311872068041600499337381913878224944691849 : Int) * (78726941233899100440169 : Int) * (2485299651362921467030155423384295473293337103119400321802701759387926686915051748124309611208336363758901659872895297181991618086622759492431640625 : Int) = (238089514345658239889770385433914855661973147205352275327777526360410824355217371372216777550092140700725572610713843214746654115966482481 : Int) * 675277530561808882040764598046150951422464440108660592801610659345241532770398274022699020794839151352860154236180166015625 * 3680412184446938745669225 := rfl
  have hBridge15 : (q11EdgeS001G001082F04LogP5 * (q11EdgeS001G001082F04LogY ^ 2)) = N3.frac (238089514345658239889770385433914855661973147205352275327777526360410824355217371372216777550092140700725572610713843214746654115966482481) (2485299651362921467030155423384295473293337103119400321802701759387926686915051748124309611208336363758901659872895297181991618086622759492431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2485299651362921467030155423384295473293337103119400321802701759387926686915051748124309611208336363758901659872895297181991618086622759492431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2485299651362921467030155423384295473293337103119400321802701759387926686915051748124309611208336363758901659872895297181991618086622759492431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (238089514345658239889770385433914855661973147205352275327777526360410824355217371372216777550092140700725572610713843214746654115966482481 : Int) * 2485299651362921467030155423384295473293337103119400321802701759387926686915051748124309611208336363758901659872895297181991618086622759492431640625 = (238089514345658239889770385433914855661973147205352275327777526360410824355217371372216777550092140700725572610713843214746654115966482481 : Int) * 2485299651362921467030155423384295473293337103119400321802701759387926686915051748124309611208336363758901659872895297181991618086622759492431640625 := rfl
  have hBridge19 : (q11EdgeS001G001082F04LogP5 * (q11EdgeS001G001082F04LogY ^ 2)) = q11EdgeS001G001082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F04LogY ^ 2) 5 q11EdgeS001G001082F04LogP5 q11EdgeS001G001082F04LogP6 q11EdgeS001G001082F04LogP5_exact hBridge19
def q11EdgeS001G001082F04LogPositive : QI := ⟨((2124398504347 : Rat) / 549755813888), ((4248797008759 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G001082F04LogPositive_exact : logPos q11EdgeS001G001082F04LogArgument q11EdgeS001G001082F04LogK = q11EdgeS001G001082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G001082F04LogArgument q11EdgeS001G001082F04LogK q11EdgeS001G001082F04LogDown q11EdgeS001G001082F04LogUp q11EdgeS001G001082F04LogY q11EdgeS001G001082F04LogH0 q11EdgeS001G001082F04LogP6 q11EdgeS001G001082F04LogPositive
    q11EdgeS001G001082F04LogDown_exact q11EdgeS001G001082F04LogUp_exact q11EdgeS001G001082F04LogY_exact q11EdgeS001G001082F04LogH0_exact q11EdgeS001G001082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F04LogDown = N3.frac (818928411539) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G001082F04LogUp = N3.frac (204732102885) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G001082F04LogY = N3.frac (-280583216237) (1918440039315) := rfl
  have hBridge7 : q11EdgeS001G001082F04LogH0 = N3.frac (1939701853061290910840193969409568215055669143950548329362360013847413145054492105339405691282873928494819689938229780472884) (1925791476046640145079217557390874935538139329198772801693482250725318445308172855546215725970467209413712291710587880859375) := rfl
  have hBridge8 : q11EdgeS001G001082F04LogP6 = N3.frac (238089514345658239889770385433914855661973147205352275327777526360410824355217371372216777550092140700725572610713843214746654115966482481) (2485299651362921467030155423384295473293337103119400321802701759387926686915051748124309611208336363758901659872895297181991618086622759492431640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (818928411539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 818928411538 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G001082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1918440039315 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918440039314 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-280583216237 : Int) * 1 < (0 : Int) * 1918440039315 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280583216236 rfl
  have hBridge16 : q11EdgeS001G001082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G001082F04LogY) = N3.frac (280583216237) (1918440039315) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-280583216237) (1918440039315))
  have hInt18 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1925791476046640145079217557390874935538139329198772801693482250725318445308172855546215725970467209413712291710587880859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3694515475019408200699431434590388380156036105390041421130596787660734605482905810284897913130254379756560547009358962757621910986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-280583216237 : Int) * (1939701853061290910840193969409568215055669143950548329362360013847413145054492105339405691282873928494819689938229780472884 : Int) * (3694515475019408200699431434590388380156036105390041421130596787660734605482905810284897913130254379756560547009358962757621910986328125 : Int) = (-544247784472805788050636831869868241701766934409805382332198156093991036801900805540655849354291081413671668996263619667416251487017508 : Int) * 1918440039315 * 1925791476046640145079217557390874935538139329198772801693482250725318445308172855546215725970467209413712291710587880859375 := rfl
  have hBridge22 : (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogH0) = N3.frac (-544247784472805788050636831869868241701766934409805382332198156093991036801900805540655849354291081413671668996263619667416251487017508) (3694515475019408200699431434590388380156036105390041421130596787660734605482905810284897913130254379756560547009358962757621910986328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3694515475019408200699431434590388380156036105390041421130596787660734605482905810284897913130254379756560547009358962757621910986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3694515475019408200699431434590388380156036105390041421130596787660734605482905810284897913130254379756560547009358962757621910986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-544247784472805788050636831869868241701766934409805382332198156093991036801900805540655849354291081413671668996263619667416251487017508 : Int) * (3694515475019408200699431434590388380156036105390041421130596787660734605482905810284897913130254379756560547009358962757621910986328125 : Int) = (-1088495568945611576101273663739736483403533868819610764664396312187982073603801611081311698708582162827343337992527239334832502974035016 : Int) * 1 * 3694515475019408200699431434590388380156036105390041421130596787660734605482905810284897913130254379756560547009358962757621910986328125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogH0)) = N3.frac (-1088495568945611576101273663739736483403533868819610764664396312187982073603801611081311698708582162827343337992527239334832502974035016) (3694515475019408200699431434590388380156036105390041421130596787660734605482905810284897913130254379756560547009358962757621910986328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2485299651362921467030155423384295473293337103119400321802701759387926686915051748124309611208336363758901659872895297181991618086622759492431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4767898360870238852542588846727928278138446164635930562498398814953393743581649571736860008033753178345371441547776011828698608512101031796234346085574951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280583216237 : Int) * (238089514345658239889770385433914855661973147205352275327777526360410824355217371372216777550092140700725572610713843214746654115966482481 : Int) * (4767898360870238852542588846727928278138446164635930562498398814953393743581649571736860008033753178345371441547776011828698608512101031796234346085574951171875 : Int) = (66803921687410139485092263100482967019650055340406789712053761731412117926215381810869433509376830213505912042627566893652575678992469628210695243997 : Int) * 1918440039315 * 2485299651362921467030155423384295473293337103119400321802701759387926686915051748124309611208336363758901659872895297181991618086622759492431640625 := rfl
  have hBridge32 : ((-q11EdgeS001G001082F04LogY) * q11EdgeS001G001082F04LogP6) = N3.frac (66803921687410139485092263100482967019650055340406789712053761731412117926215381810869433509376830213505912042627566893652575678992469628210695243997) (4767898360870238852542588846727928278138446164635930562498398814953393743581649571736860008033753178345371441547776011828698608512101031796234346085574951171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1918440039315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-280583216237 : Int) * (-280583216237 : Int) * (3680412184446938745669225 : Int) = (78726941233899100440169 : Int) * 1918440039315 * 1918440039315 := rfl
  have hBridge37 : (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogY) = N3.frac (78726941233899100440169) (3680412184446938745669225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G001082F04LogY ^ 2) = (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogY) := pow_two q11EdgeS001G001082F04LogY
  have hBridge39 : (q11EdgeS001G001082F04LogY ^ 2) = N3.frac (78726941233899100440169) (3680412184446938745669225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3680412184446938745669225 - (78726941233899100440169 : Int) * 1) * (3680412184446938745669225 : Int) = (3601685243213039645229056 : Int) * 1 * 3680412184446938745669225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G001082F04LogY ^ 2)) = N3.frac (3601685243213039645229056) (3680412184446938745669225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4767898360870238852542588846727928278138446164635930562498398814953393743581649571736860008033753178345371441547776011828698608512101031796234346085574951171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3680412184446938745669225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4665909226160904284037407085919050580914447964357615765190020191683784286999626157333638886519863058038079822025201733684693748168414586451532342886400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3601685243213039645229056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (66803921687410139485092263100482967019650055340406789712053761731412117926215381810869433509376830213505912042627566893652575678992469628210695243997 : Int) * 3680412184446938745669225 * (4665909226160904284037407085919050580914447964357615765190020191683784286999626157333638886519863058038079822025201733684693748168414586451532342886400000000000 : Int) = (66803921687410139485092263100482967019650055340406789712053761731412117926215381810869433509376830213505912042627566893652575678992469628210695243997 : Int) * 4767898360870238852542588846727928278138446164635930562498398814953393743581649571736860008033753178345371441547776011828698608512101031796234346085574951171875 * (3601685243213039645229056 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G001082F04LogY) * q11EdgeS001G001082F04LogP6) / ((1 : Rat) - (q11EdgeS001G001082F04LogY ^ 2))) = N3.frac (66803921687410139485092263100482967019650055340406789712053761731412117926215381810869433509376830213505912042627566893652575678992469628210695243997) (4665909226160904284037407085919050580914447964357615765190020191683784286999626157333638886519863058038079822025201733684693748168414586451532342886400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4665909226160904284037407085919050580914447964357615765190020191683784286999626157333638886519863058038079822025201733684693748168414586451532342886400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2332954613080452142018703542959525290457223982178807882595010095841892143499813078666819443259931529019039911012600866842346874084207293225766171443200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (66803921687410139485092263100482967019650055340406789712053761731412117926215381810869433509376830213505912042627566893652575678992469628210695243997 : Int) * (2332954613080452142018703542959525290457223982178807882595010095841892143499813078666819443259931529019039911012600866842346874084207293225766171443200000000000 : Int) = (66803921687410139485092263100482967019650055340406789712053761731412117926215381810869433509376830213505912042627566893652575678992469628210695243997 : Int) * 1 * 4665909226160904284037407085919050580914447964357615765190020191683784286999626157333638886519863058038079822025201733684693748168414586451532342886400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G001082F04LogY) * q11EdgeS001G001082F04LogP6) / ((1 : Rat) - (q11EdgeS001G001082F04LogY ^ 2)))) = N3.frac (66803921687410139485092263100482967019650055340406789712053761731412117926215381810869433509376830213505912042627566893652575678992469628210695243997) (2332954613080452142018703542959525290457223982178807882595010095841892143499813078666819443259931529019039911012600866842346874084207293225766171443200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G001082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G001082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G001082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G001082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((204732102885 : Int) * 1099511627776 - (818928411539 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G001082F04LogUp - q11EdgeS001G001082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818928411539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (818928411539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (818928411539 : Int) = (1 : Int) * 1099511627776 * (818928411539 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G001082F04LogUp - q11EdgeS001G001082F04LogDown) / q11EdgeS001G001082F04LogDown) = N3.frac (1) (818928411539) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3694515475019408200699431434590388380156036105390041421130596787660734605482905810284897913130254379756560547009358962757621910986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2332954613080452142018703542959525290457223982178807882595010095841892143499813078666819443259931529019039911012600866842346874084207293225766171443200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5132500148776994712441147794510955639005892760793377341709022210852162715699588773067002775171849363841887804227721907053163122985256045096685577175040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1088495568945611576101273663739736483403533868819610764664396312187982073603801611081311698708582162827343337992527239334832502974035016 : Int) * 2332954613080452142018703542959525290457223982178807882595010095841892143499813078666819443259931529019039911012600866842346874084207293225766171443200000000000 - (66803921687410139485092263100482967019650055340406789712053761731412117926215381810869433509376830213505912042627566893652575678992469628210695243997 : Int) * 3694515475019408200699431434590388380156036105390041421130596787660734605482905810284897913130254379756560547009358962757621910986328125) * (5132500148776994712441147794510955639005892760793377341709022210852162715699588773067002775171849363841887804227721907053163122985256045096685577175040000000000 : Int) = (-1512161393794156582191995697729422303382494528985770102810590441985974905875481474231261165174066066437913413470209342430584861395027298382742718001215056463539 : Int) * 3694515475019408200699431434590388380156036105390041421130596787660734605482905810284897913130254379756560547009358962757621910986328125 * 2332954613080452142018703542959525290457223982178807882595010095841892143499813078666819443259931529019039911012600866842346874084207293225766171443200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082F04LogY) * q11EdgeS001G001082F04LogP6) / ((1 : Rat) - (q11EdgeS001G001082F04LogY ^ 2))))) = N3.frac (-1512161393794156582191995697729422303382494528985770102810590441985974905875481474231261165174066066437913413470209342430584861395027298382742718001215056463539) (5132500148776994712441147794510955639005892760793377341709022210852162715699588773067002775171849363841887804227721907053163122985256045096685577175040000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G001082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5132500148776994712441147794510955639005892760793377341709022210852162715699588773067002775171849363841887804227721907053163122985256045096685577175040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (250610358827001694943415419653855255810834607460614128013135850139265757602518983059912244881437957218842177940806733742830230614514455326986600448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1512161393794156582191995697729422303382494528985770102810590441985974905875481474231261165174066066437913413470209342430584861395027298382742718001215056463539 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 5132500148776994712441147794510955639005892760793377341709022210852162715699588773067002775171849363841887804227721907053163122985256045096685577175040000000000) * (250610358827001694943415419653855255810834607460614128013135850139265757602518983059912244881437957218842177940806733742830230614514455326986600448000000000000000000000 : Int) = (968423176283959263865593573778168780542484669484833386574758230767453578245665363259339834850056442150940958745028253622084506597255351291450157148236956299526124678521 : Int) * 5132500148776994712441147794510955639005892760793377341709022210852162715699588773067002775171849363841887804227721907053163122985256045096685577175040000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082F04LogY) * q11EdgeS001G001082F04LogP6) / ((1 : Rat) - (q11EdgeS001G001082F04LogY ^ 2))))) + ((q11EdgeS001G001082F04LogK : Rat) * L2.lo)) = N3.frac (968423176283959263865593573778168780542484669484833386574758230767453578245665363259339834850056442150940958745028253622084506597255351291450157148236956299526124678521) (250610358827001694943415419653855255810834607460614128013135850139265757602518983059912244881437957218842177940806733742830230614514455326986600448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3694515475019408200699431434590388380156036105390041421130596787660734605482905810284897913130254379756560547009358962757621910986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2332954613080452142018703542959525290457223982178807882595010095841892143499813078666819443259931529019039911012600866842346874084207293225766171443200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (25662500743884973562205738972554778195029463803966886708545111054260813578497943865335013875859246819209439021138609535265815614926280225483427885875200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1088495568945611576101273663739736483403533868819610764664396312187982073603801611081311698708582162827343337992527239334832502974035016 : Int) * 2332954613080452142018703542959525290457223982178807882595010095841892143499813078666819443259931529019039911012600866842346874084207293225766171443200000000000 + (66803921687410139485092263100482967019650055340406789712053761731412117926215381810869433509376830213505912042627566893652575678992469628210695243997 : Int) * 3694515475019408200699431434590388380156036105390041421130596787660734605482905810284897913130254379756560547009358962757621910986328125) * (25662500743884973562205738972554778195029463803966886708545111054260813578497943865335013875859246819209439021138609535265815614926280225483427885875200000000000 : Int) = (-7560806967501096633836955419975081728701847370496549296564002836264691771286340776779567426031202794983276802653916647215117835314779826975879258185439986949761 : Int) * 3694515475019408200699431434590388380156036105390041421130596787660734605482905810284897913130254379756560547009358962757621910986328125 * 2332954613080452142018703542959525290457223982178807882595010095841892143499813078666819443259931529019039911012600866842346874084207293225766171443200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082F04LogY) * q11EdgeS001G001082F04LogP6) / ((1 : Rat) - (q11EdgeS001G001082F04LogY ^ 2))))) = N3.frac (-7560806967501096633836955419975081728701847370496549296564002836264691771286340776779567426031202794983276802653916647215117835314779826975879258185439986949761) (25662500743884973562205738972554778195029463803966886708545111054260813578497943865335013875859246819209439021138609535265815614926280225483427885875200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (25662500743884973562205738972554778195029463803966886708545111054260813578497943865335013875859246819209439021138609535265815614926280225483427885875200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818928411539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (25662500743884973562205738972554778195029463803966886708545111054260813578497943865335013875859246819209439021138609535265815614926280225483427885875200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7560806967501096633836955419975081728701847370496549296564002836264691771286340776779567426031202794983276802653916647215117835314779826975879258185439986949761 : Int) * 818928411539 + (1 : Int) * 25662500743884973562205738972554778195029463803966886708545111054260813578497943865335013875859246819209439021138609535265815614926280225483427885875200000000000) * (25662500743884973562205738972554778195029463803966886708545111054260813578497943865335013875859246819209439021138609535265815614926280225483427885875200000000000 : Int) = (-7560806967469759949967778360789233914623037975756242503081731618516452084572187172405998866192848914593863245857295102346332477163381526579970052988639986949761 : Int) * 25662500743884973562205738972554778195029463803966886708545111054260813578497943865335013875859246819209439021138609535265815614926280225483427885875200000000000 * 818928411539 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082F04LogY) * q11EdgeS001G001082F04LogP6) / ((1 : Rat) - (q11EdgeS001G001082F04LogY ^ 2))))) + ((q11EdgeS001G001082F04LogUp - q11EdgeS001G001082F04LogDown) / q11EdgeS001G001082F04LogDown)) = N3.frac (-7560806967469759949967778360789233914623037975756242503081731618516452084572187172405998866192848914593863245857295102346332477163381526579970052988639986949761) (25662500743884973562205738972554778195029463803966886708545111054260813578497943865335013875859246819209439021138609535265815614926280225483427885875200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G001082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (25662500743884973562205738972554778195029463803966886708545111054260813578497943865335013875859246819209439021138609535265815614926280225483427885875200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (250610358827001694943415419653855255810834607460614128013135850139265757602518983059912244881437957218842177940806733742830230614514455326986600448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7560806967469759949967778360789233914623037975756242503081731618516452084572187172405998866192848914593863245857295102346332477163381526579970052988639986949761 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 25662500743884973562205738972554778195029463803966886708545111054260813578497943865335013875859246819209439021138609535265815614926280225483427885875200000000000) * (250610358827001694943415419653855255810834607460614128013135850139265757602518983059912244881437957218842177940806733742830230614514455326986600448000000000000000000000 : Int) = (968423176298617691220536690304742876672002922443895268216764064500238966576295156863596395798771960518008477346091799429915058002905611277244477760609934587815524749959 : Int) * 25662500743884973562205738972554778195029463803966886708545111054260813578497943865335013875859246819209439021138609535265815614926280225483427885875200000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082F04LogY) * q11EdgeS001G001082F04LogP6) / ((1 : Rat) - (q11EdgeS001G001082F04LogY ^ 2))))) + ((q11EdgeS001G001082F04LogUp - q11EdgeS001G001082F04LogDown) / q11EdgeS001G001082F04LogDown)) + ((q11EdgeS001G001082F04LogK : Rat) * L2.hi)) = N3.frac (968423176298617691220536690304742876672002922443895268216764064500238966576295156863596395798771960518008477346091799429915058002905611277244477760609934587815524749959) (250610358827001694943415419653855255810834607460614128013135850139265757602518983059912244881437957218842177940806733742830230614514455326986600448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (250610358827001694943415419653855255810834607460614128013135850139265757602518983059912244881437957218842177940806733742830230614514455326986600448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4248797008694 : Int) * 250610358827001694943415419653855255810834607460614128013135850139265757602518983059912244881437957218842177940806733742830230614514455326986600448000000000000000000000 ≤ (968423176283959263865593573778168780542484669484833386574758230767453578245665363259339834850056442150940958745028253622084506597255351291450157148236956299526124678521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85468898482147768184598432807993574563509694556297814411715324320961709153081612748566278089683070836354363419105286554842939865704441146457654539746762717749414199296 rfl
  have hInt115 : (968423176283959263865593573778168780542484669484833386574758230767453578245665363259339834850056442150940958745028253622084506597255351291450157148236956299526124678521 : Int) * 1099511627776 < ((4248797008694 : Int)+1) * 250610358827001694943415419653855255810834607460614128013135850139265757602518983059912244881437957218842177940806733742830230614514455326986600448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165141460344853926758816986845861681247324912904316313601420525818304048449437370311345966791754886382487814521701447187987290748810014180528945908253237282250585800703 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082F04LogY) * q11EdgeS001G001082F04LogP6) / ((1 : Rat) - (q11EdgeS001G001082F04LogY ^ 2))))) + ((q11EdgeS001G001082F04LogK : Rat) * L2.lo))) = N3.frac (4248797008694) 1099511627776 := root129_rdn_cert (4248797008694 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (250610358827001694943415419653855255810834607460614128013135850139265757602518983059912244881437957218842177940806733742830230614514455326986600448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4248797008759 : Int)-1) * 250610358827001694943415419653855255810834607460614128013135850139265757602518983059912244881437957218842177940806733742830230614514455326986600448000000000000000000000 < (968423176298617691220536690304742876672002922443895268216764064500238966576295156863596395798771960518008477346091799429915058002905611277244477760609934587815524749959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163517255223791463825943171003772836391952991192279566793893457286992867650911987964137061803686657582992591189584790223870421275091393065557709661931233831035479261183 rfl
  have hInt119 : (968423176298617691220536690304742876672002922443895268216764064500238966576295156863596395798771960518008477346091799429915058002905611277244477760609934587815524749959 : Int) * 1099511627776 ≤ (4248797008759 : Int) * 250610358827001694943415419653855255810834607460614128013135850139265757602518983059912244881437957218842177940806733742830230614514455326986600448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87093103603210231117472248650082419418881616268334561219242392852272889951606995095775183077751299635849586751221943518959809339423062261428890786068766168964520738816 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082F04LogY) * q11EdgeS001G001082F04LogP6) / ((1 : Rat) - (q11EdgeS001G001082F04LogY ^ 2))))) + ((q11EdgeS001G001082F04LogUp - q11EdgeS001G001082F04LogDown) / q11EdgeS001G001082F04LogDown)) + ((q11EdgeS001G001082F04LogK : Rat) * L2.hi))) = N3.frac (4248797008759) 1099511627776 := root129_rup_cert (4248797008759 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G001082F04LogPositive.lo = N3.frac (2124398504347) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G001082F04LogPositive.hi = N3.frac (4248797008759) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4248797008694 : Int) * 549755813888 = (2124398504347 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082F04LogY) * q11EdgeS001G001082F04LogP6) / ((1 : Rat) - (q11EdgeS001G001082F04LogY ^ 2))))) + ((q11EdgeS001G001082F04LogK : Rat) * L2.lo))) = q11EdgeS001G001082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4248797008759 : Int) * 1099511627776 = (4248797008759 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G001082F04LogY * q11EdgeS001G001082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082F04LogY) * q11EdgeS001G001082F04LogP6) / ((1 : Rat) - (q11EdgeS001G001082F04LogY ^ 2))))) + ((q11EdgeS001G001082F04LogUp - q11EdgeS001G001082F04LogDown) / q11EdgeS001G001082F04LogDown)) + ((q11EdgeS001G001082F04LogK : Rat) * L2.hi))) = q11EdgeS001G001082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G001082F04LogValue : QI := ⟨((2124398504347 : Rat) / 549755813888), ((4248797008759 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G001082F04LogValue_exact : logI q11EdgeS001G001082F04LogArgument = q11EdgeS001G001082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G001082F04LogArgument q11EdgeS001G001082F04LogK q11EdgeS001G001082F04LogPositive q11EdgeS001G001082F04LogValue q11EdgeS001G001082F04LogK_exact q11EdgeS001G001082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F04LogArgument = N3.frac (1910584462182118933084084886825810580167081) (40081148318636128665559733340702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40081148318636128665559733340702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40081148318636128665559733340702024999999 rfl
  have hInt7 : (0 : Int) * 40081148318636128665559733340702025000000 < (1910584462182118933084084886825810580167081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1910584462182118933084084886825810580167080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G001082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082F04LogPositive.lo = N3.frac (2124398504347) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G001082F04LogPositive.hi = N3.frac (4248797008759) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G001082F04LogValue.lo = N3.frac (2124398504347) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G001082F04LogValue.hi = N3.frac (4248797008759) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2124398504347 : Int) * 549755813888 = (2124398504347 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G001082F04LogPositive.lo = q11EdgeS001G001082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4248797008759 : Int) * 1099511627776 = (4248797008759 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G001082F04LogPositive.hi = q11EdgeS001G001082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G001082F04AtanMagnitude : Rat := ((1382162000287402106509 : Rat) / 14583111590000000000)
def q11EdgeS001G001082F04AtanReduced : Rat := ((14583111590000000000 : Rat) / 1382162000287402106509)
def q11EdgeS001G001082F04AtanRatio : Rat := ((14583111590000000000 : Rat) / 1382162000287402106509)
def q11EdgeS001G001082F04AtanDown : Rat := ((11600883803 : Rat) / 1099511627776)
def q11EdgeS001G001082F04AtanUp : Rat := ((2900220951 : Rat) / 274877906944)
def q11EdgeS001G001082F04AtanIndex : Nat := 0
theorem q11EdgeS001G001082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G001082F04AtanArgument = q11EdgeS001G001082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G001082F04AtanArgument = N3.frac (1382162000287402106509) (14583111590000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt5 : (0 : Int) * 14583111590000000000 ≤ (1382162000287402106509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1382162000287402106509 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G001082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G001082F04AtanMagnitude = N3.frac (1382162000287402106509) (14583111590000000000) := rfl
  have hInt8 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1382162000287402106509 : Int) * 14583111590000000000 = (1382162000287402106509 : Int) * 14583111590000000000 := rfl
  have hBridge11 : q11EdgeS001G001082F04AtanArgument = q11EdgeS001G001082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G001082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G001082F04AtanMagnitude = q11EdgeS001G001082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G001082F04AtanMagnitude = N3.frac (1382162000287402106509) (14583111590000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt5 : (1 : Int) * 14583111590000000000 < (1382162000287402106509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1367578888697402106508 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G001082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (14583111590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1382162000287402106509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1382162000287402106509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 14583111590000000000 * (1382162000287402106509 : Int) = (14583111590000000000 : Int) * 1 * (1382162000287402106509 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G001082F04AtanMagnitude) = N3.frac (14583111590000000000) (1382162000287402106509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G001082F04AtanReduced = N3.frac (14583111590000000000) (1382162000287402106509) := rfl
  have hInt14 : (1382162000287402106509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1382162000287402106509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14583111590000000000 : Int) * 1382162000287402106509 = (14583111590000000000 : Int) * 1382162000287402106509 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G001082F04AtanMagnitude) = q11EdgeS001G001082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G001082F04AtanIndex_exact : atIdx q11EdgeS001G001082F04AtanReduced = q11EdgeS001G001082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G001082F04AtanReduced = N3.frac (14583111590000000000) (1382162000287402106509) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1382162000287402106509 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1382162000287402106508 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (14583111590000000000 : Int) * 8 < (1 : Int) * 1382162000287402106509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1265497107567402106508 rfl
  have hBridge13 : q11EdgeS001G001082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G001082F04AtanIndex]
theorem q11EdgeS001G001082F04AtanRatio_exact : (q11EdgeS001G001082F04AtanReduced - (q11EdgeS001G001082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G001082F04AtanReduced * ((q11EdgeS001G001082F04AtanIndex : Rat) / 4)) = q11EdgeS001G001082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G001082F04AtanReduced = N3.frac (14583111590000000000) (1382162000287402106509) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G001082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G001082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G001082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G001082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1382162000287402106509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1382162000287402106509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14583111590000000000 : Int) * 1 - (0 : Int) * 1382162000287402106509) * (1382162000287402106509 : Int) = (14583111590000000000 : Int) * 1382162000287402106509 * 1 := rfl
  have hBridge16 : (q11EdgeS001G001082F04AtanReduced - ((q11EdgeS001G001082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (14583111590000000000) (1382162000287402106509) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1382162000287402106509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14583111590000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1382162000287402106509 * 1 := rfl
  have hBridge22 : (q11EdgeS001G001082F04AtanReduced * ((q11EdgeS001G001082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G001082F04AtanReduced * ((q11EdgeS001G001082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1382162000287402106509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1382162000287402106509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (14583111590000000000 : Int) * 1 * (1382162000287402106509 : Int) = (14583111590000000000 : Int) * 1382162000287402106509 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082F04AtanReduced - ((q11EdgeS001G001082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082F04AtanReduced * ((q11EdgeS001G001082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14583111590000000000) (1382162000287402106509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G001082F04AtanRatio = N3.frac (14583111590000000000) (1382162000287402106509) := rfl
  have hInt35 : (1382162000287402106509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1382162000287402106509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (14583111590000000000 : Int) * 1382162000287402106509 = (14583111590000000000 : Int) * 1382162000287402106509 := rfl
  have hBridge38 : ((q11EdgeS001G001082F04AtanReduced - ((q11EdgeS001G001082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082F04AtanReduced * ((q11EdgeS001G001082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G001082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G001082F04AtanDown_exact : rdn q11EdgeS001G001082F04AtanRatio = q11EdgeS001G001082F04AtanDown := by
  have hBridge1 : q11EdgeS001G001082F04AtanRatio = N3.frac (14583111590000000000) (1382162000287402106509) := rfl
  have hInt2 : 0 < (1382162000287402106509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (11600883803 : Int) * 1382162000287402106509 ≤ (14583111590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103747081491661026273 rfl
  have hInt4 : (14583111590000000000 : Int) * 1099511627776 < ((11600883803 : Int)+1) * 1382162000287402106509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1278414918795741080235 rfl
  have hBridge5 : (rdn q11EdgeS001G001082F04AtanRatio) = N3.frac (11600883803) 1099511627776 := root129_rdn_cert (11600883803 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082F04AtanDown = N3.frac (11600883803) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11600883803 : Int) * 1099511627776 = (11600883803 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G001082F04AtanRatio) = q11EdgeS001G001082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G001082F04AtanUp_exact : rup q11EdgeS001G001082F04AtanRatio = q11EdgeS001G001082F04AtanUp := by
  have hBridge1 : q11EdgeS001G001082F04AtanRatio = N3.frac (14583111590000000000) (1382162000287402106509) := rfl
  have hInt2 : 0 < (1382162000287402106509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((11600883804 : Int)-1) * 1382162000287402106509 < (14583111590000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103747081491661026272 rfl
  have hInt4 : (14583111590000000000 : Int) * 1099511627776 ≤ (11600883804 : Int) * 1382162000287402106509 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1278414918795741080236 rfl
  have hBridge5 : (rup q11EdgeS001G001082F04AtanRatio) = N3.frac (11600883804) 1099511627776 := root129_rup_cert (11600883804 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082F04AtanUp = N3.frac (2900220951) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11600883804 : Int) * 274877906944 = (2900220951 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G001082F04AtanRatio) = q11EdgeS001G001082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G001082F04AtanH0 : Rat := ((8947163830888894458736936873564064145995459467411071736556868393450939602583990560361360141973699148431271054262750483998173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G001082F04AtanH1 : Rat := ((2466900255853472145523024674696328327544138493757113303889364518524344441339183813270862478721990363 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G001082F04AtanH2 : Rat := ((1224327662954525675888456738250197044959248905847469901371741370951793757613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G001082F04AtanH3 : Rat := ((144676135502565900641585817392004531540071972609359 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G001082F04AtanH4 : Rat := ((13296972791215824552082655 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G001082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082F04AtanP1 : Rat := ((134580505010707742809 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G001082F04AtanP2 : Rat := ((18111912328937131869405332846063691210481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G001082F04AtanP3 : Rat := ((2437510307938023019233578760504048505159284266420024433181129 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G001082F04AtanP4 : Rat := ((328041368211104880101766484147783724032953940609867955833200954088144535044251361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G001082F04AtanP5 : Rat := ((44147972998254023973577164302537725469966221633317140515943406846176793158834814307590036007536213049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G001082F04AtanP6 : Rat := ((5941456501304115805050102123061884362366526270705992550958676090954965707104645447185886256583354880101756700082521714641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G001082F04AtanH6_exact : hsum (-q11EdgeS001G001082F04AtanDown ^ 2) 6 0 = q11EdgeS001G001082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G001082F04AtanDown = N3.frac (11600883803) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11600883803 : Int) * (11600883803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134580505010707742809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanDown) = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F04AtanDown ^ 2) = (q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanDown) := pow_two q11EdgeS001G001082F04AtanDown
  have hBridge8 : (q11EdgeS001G001082F04AtanDown ^ 2) = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F04AtanDown ^ 2)) = N3.frac (-134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G001082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G001082F04AtanH5_exact : hsum (-q11EdgeS001G001082F04AtanDown ^ 2) 5 1 = q11EdgeS001G001082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G001082F04AtanDown = N3.frac (11600883803) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11600883803 : Int) * (11600883803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134580505010707742809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanDown) = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F04AtanDown ^ 2) = (q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanDown) := pow_two q11EdgeS001G001082F04AtanDown
  have hBridge8 : (q11EdgeS001G001082F04AtanDown ^ 2) = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F04AtanDown ^ 2)) = N3.frac (-134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-134580505010707742809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F04AtanDown ^ 2)) * q11EdgeS001G001082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082F04AtanDown ^ 2)) * q11EdgeS001G001082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082F04AtanDown ^ 2)) * q11EdgeS001G001082F04AtanH6)) = q11EdgeS001G001082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F04AtanDown ^ 2) 5 0 q11EdgeS001G001082F04AtanH6 q11EdgeS001G001082F04AtanH5 q11EdgeS001G001082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d3b64acba7b9421d : q11EdgeS001G001082F04AtanH4 = N3.frac (13296972791215824552082655) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G001082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F04AtanH4_exact : hsum (-q11EdgeS001G001082F04AtanDown ^ 2) 4 2 = q11EdgeS001G001082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G001082F04AtanDown = N3.frac (11600883803) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11600883803 : Int) * (11600883803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134580505010707742809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanDown) = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F04AtanDown ^ 2) = (q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanDown) := pow_two q11EdgeS001G001082F04AtanDown
  have hBridge8 : (q11EdgeS001G001082F04AtanDown ^ 2) = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F04AtanDown ^ 2)) = N3.frac (-134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F04AtanH4 = N3.frac (13296972791215824552082655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d3b64acba7b9421d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-134580505010707742809 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-134580505010707742809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F04AtanDown ^ 2)) * q11EdgeS001G001082F04AtanH5) = N3.frac (-134580505010707742809) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-134580505010707742809 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296972791215824552082655 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082F04AtanDown ^ 2)) * q11EdgeS001G001082F04AtanH5)) = N3.frac (13296972791215824552082655) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296972791215824552082655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296972791215824552082655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082F04AtanDown ^ 2)) * q11EdgeS001G001082F04AtanH5)) = q11EdgeS001G001082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F04AtanDown ^ 2) 4 1 q11EdgeS001G001082F04AtanH5 q11EdgeS001G001082F04AtanH4 q11EdgeS001G001082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6815fff7c4d6f3c9 : q11EdgeS001G001082F04AtanH3 = N3.frac (144676135502565900641585817392004531540071972609359) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G001082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F04AtanH3_exact : hsum (-q11EdgeS001G001082F04AtanDown ^ 2) 3 3 = q11EdgeS001G001082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G001082F04AtanDown = N3.frac (11600883803) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11600883803 : Int) * (11600883803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134580505010707742809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanDown) = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F04AtanDown ^ 2) = (q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanDown) := pow_two q11EdgeS001G001082F04AtanDown
  have hBridge8 : (q11EdgeS001G001082F04AtanDown ^ 2) = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F04AtanDown ^ 2)) = N3.frac (-134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F04AtanH3 = N3.frac (144676135502565900641585817392004531540071972609359) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6815fff7c4d6f3c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F04AtanH4 = N3.frac (13296972791215824552082655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d3b64acba7b9421d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-134580505010707742809 : Int) * (13296972791215824552082655 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1789513313355465796997292415355343695049877895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F04AtanDown ^ 2)) * q11EdgeS001G001082F04AtanH4) = N3.frac (-1789513313355465796997292415355343695049877895) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1789513313355465796997292415355343695049877895 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144676135502565900641585817392004531540071972609359 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082F04AtanDown ^ 2)) * q11EdgeS001G001082F04AtanH4)) = N3.frac (144676135502565900641585817392004531540071972609359) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144676135502565900641585817392004531540071972609359 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144676135502565900641585817392004531540071972609359 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082F04AtanDown ^ 2)) * q11EdgeS001G001082F04AtanH4)) = q11EdgeS001G001082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F04AtanDown ^ 2) 3 2 q11EdgeS001G001082F04AtanH4 q11EdgeS001G001082F04AtanH3 q11EdgeS001G001082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bdf8375dc3ca27fa : q11EdgeS001G001082F04AtanH2 = N3.frac (1224327662954525675888456738250197044959248905847469901371741370951793757613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G001082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F04AtanH2_exact : hsum (-q11EdgeS001G001082F04AtanDown ^ 2) 2 4 = q11EdgeS001G001082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G001082F04AtanDown = N3.frac (11600883803) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11600883803 : Int) * (11600883803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134580505010707742809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanDown) = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F04AtanDown ^ 2) = (q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanDown) := pow_two q11EdgeS001G001082F04AtanDown
  have hBridge8 : (q11EdgeS001G001082F04AtanDown ^ 2) = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F04AtanDown ^ 2)) = N3.frac (-134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F04AtanH2 = N3.frac (1224327662954525675888456738250197044959248905847469901371741370951793757613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bdf8375dc3ca27fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F04AtanH3 = N3.frac (144676135502565900641585817392004531540071972609359) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6815fff7c4d6f3c9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-134580505010707742809 : Int) * (144676135502565900641585817392004531540071972609359 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-19470587378932902553685952929097301839486937466807321306345308798349431 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F04AtanDown ^ 2)) * q11EdgeS001G001082F04AtanH3) = N3.frac (-19470587378932902553685952929097301839486937466807321306345308798349431) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-19470587378932902553685952929097301839486937466807321306345308798349431 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224327662954525675888456738250197044959248905847469901371741370951793757613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082F04AtanDown ^ 2)) * q11EdgeS001G001082F04AtanH3)) = N3.frac (1224327662954525675888456738250197044959248905847469901371741370951793757613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224327662954525675888456738250197044959248905847469901371741370951793757613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224327662954525675888456738250197044959248905847469901371741370951793757613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082F04AtanDown ^ 2)) * q11EdgeS001G001082F04AtanH3)) = q11EdgeS001G001082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F04AtanDown ^ 2) 2 3 q11EdgeS001G001082F04AtanH3 q11EdgeS001G001082F04AtanH2 q11EdgeS001G001082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e3d72d4f91736fea : q11EdgeS001G001082F04AtanH1 = N3.frac (2466900255853472145523024674696328327544138493757113303889364518524344441339183813270862478721990363) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G001082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F04AtanH1_exact : hsum (-q11EdgeS001G001082F04AtanDown ^ 2) 1 5 = q11EdgeS001G001082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G001082F04AtanDown = N3.frac (11600883803) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11600883803 : Int) * (11600883803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134580505010707742809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanDown) = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F04AtanDown ^ 2) = (q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanDown) := pow_two q11EdgeS001G001082F04AtanDown
  have hBridge8 : (q11EdgeS001G001082F04AtanDown ^ 2) = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F04AtanDown ^ 2)) = N3.frac (-134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F04AtanH1 = N3.frac (2466900255853472145523024674696328327544138493757113303889364518524344441339183813270862478721990363) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e3d72d4f91736fea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F04AtanH2 = N3.frac (1224327662954525675888456738250197044959248905847469901371741370951793757613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bdf8375dc3ca27fa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-134580505010707742809 : Int) * (1224327662954525675888456738250197044959248905847469901371741370951793757613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-164770635178999643225395929504364821985229564820645399468538510319341937456022005658731689754917 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F04AtanDown ^ 2)) * q11EdgeS001G001082F04AtanH2) = N3.frac (-164770635178999643225395929504364821985229564820645399468538510319341937456022005658731689754917) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-164770635178999643225395929504364821985229564820645399468538510319341937456022005658731689754917 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466900255853472145523024674696328327544138493757113303889364518524344441339183813270862478721990363 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082F04AtanDown ^ 2)) * q11EdgeS001G001082F04AtanH2)) = N3.frac (2466900255853472145523024674696328327544138493757113303889364518524344441339183813270862478721990363) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466900255853472145523024674696328327544138493757113303889364518524344441339183813270862478721990363 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466900255853472145523024674696328327544138493757113303889364518524344441339183813270862478721990363 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082F04AtanDown ^ 2)) * q11EdgeS001G001082F04AtanH2)) = q11EdgeS001G001082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F04AtanDown ^ 2) 1 4 q11EdgeS001G001082F04AtanH2 q11EdgeS001G001082F04AtanH1 q11EdgeS001G001082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8bda055ca7c3bb27 : q11EdgeS001G001082F04AtanH0 = N3.frac (8947163830888894458736936873564064145995459467411071736556868393450939602583990560361360141973699148431271054262750483998173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G001082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F04AtanH0_exact : hsum (-q11EdgeS001G001082F04AtanDown ^ 2) 0 6 = q11EdgeS001G001082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G001082F04AtanDown = N3.frac (11600883803) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11600883803 : Int) * (11600883803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134580505010707742809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanDown) = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F04AtanDown ^ 2) = (q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanDown) := pow_two q11EdgeS001G001082F04AtanDown
  have hBridge8 : (q11EdgeS001G001082F04AtanDown ^ 2) = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F04AtanDown ^ 2)) = N3.frac (-134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F04AtanH0 = N3.frac (8947163830888894458736936873564064145995459467411071736556868393450939602583990560361360141973699148431271054262750483998173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8bda055ca7c3bb27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F04AtanH1 = N3.frac (2466900255853472145523024674696328327544138493757113303889364518524344441339183813270862478721990363) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e3d72d4f91736fea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-134580505010707742809 : Int) * (2466900255853472145523024674696328327544138493757113303889364518524344441339183813270862478721990363 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-331996682243804420823057426371998556971104742187735401366276962404407704364179030361007141978437494133436622819580549667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F04AtanDown ^ 2)) * q11EdgeS001G001082F04AtanH1) = N3.frac (-331996682243804420823057426371998556971104742187735401366276962404407704364179030361007141978437494133436622819580549667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-331996682243804420823057426371998556971104742187735401366276962404407704364179030361007141978437494133436622819580549667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947163830888894458736936873564064145995459467411071736556868393450939602583990560361360141973699148431271054262750483998173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082F04AtanDown ^ 2)) * q11EdgeS001G001082F04AtanH1)) = N3.frac (8947163830888894458736936873564064145995459467411071736556868393450939602583990560361360141973699148431271054262750483998173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947163830888894458736936873564064145995459467411071736556868393450939602583990560361360141973699148431271054262750483998173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947163830888894458736936873564064145995459467411071736556868393450939602583990560361360141973699148431271054262750483998173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082F04AtanDown ^ 2)) * q11EdgeS001G001082F04AtanH1)) = q11EdgeS001G001082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F04AtanDown ^ 2) 0 5 q11EdgeS001G001082F04AtanH1 q11EdgeS001G001082F04AtanH0 q11EdgeS001G001082F04AtanH1_exact hBridge33
theorem q11EdgeS001G001082F04AtanP0_exact : (q11EdgeS001G001082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G001082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G001082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2fd26145b4a559e2 : q11EdgeS001G001082F04AtanP1 = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G001082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F04AtanP1_exact : (q11EdgeS001G001082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G001082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G001082F04AtanP1 = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2fd26145b4a559e2
  have hBridge2 : q11EdgeS001G001082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082F04AtanDown = N3.frac (11600883803) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11600883803 : Int) * (11600883803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134580505010707742809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanDown) = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F04AtanDown ^ 2) = (q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanDown) := pow_two q11EdgeS001G001082F04AtanDown
  have hBridge10 : (q11EdgeS001G001082F04AtanDown ^ 2) = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (134580505010707742809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134580505010707742809 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F04AtanP0 * (q11EdgeS001G001082F04AtanDown ^ 2)) = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (134580505010707742809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (134580505010707742809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F04AtanP0 * (q11EdgeS001G001082F04AtanDown ^ 2)) = q11EdgeS001G001082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F04AtanDown ^ 2) 0 q11EdgeS001G001082F04AtanP0 q11EdgeS001G001082F04AtanP1 q11EdgeS001G001082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_277caf1b4ad5705e : q11EdgeS001G001082F04AtanP2 = N3.frac (18111912328937131869405332846063691210481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G001082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F04AtanP2_exact : (q11EdgeS001G001082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G001082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G001082F04AtanP2 = N3.frac (18111912328937131869405332846063691210481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_277caf1b4ad5705e
  have hBridge2 : q11EdgeS001G001082F04AtanP1 = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2fd26145b4a559e2
  have hBridge3 : q11EdgeS001G001082F04AtanDown = N3.frac (11600883803) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11600883803 : Int) * (11600883803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134580505010707742809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanDown) = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F04AtanDown ^ 2) = (q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanDown) := pow_two q11EdgeS001G001082F04AtanDown
  have hBridge10 : (q11EdgeS001G001082F04AtanDown ^ 2) = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (134580505010707742809 : Int) * (134580505010707742809 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (18111912328937131869405332846063691210481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F04AtanP1 * (q11EdgeS001G001082F04AtanDown ^ 2)) = N3.frac (18111912328937131869405332846063691210481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18111912328937131869405332846063691210481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (18111912328937131869405332846063691210481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F04AtanP1 * (q11EdgeS001G001082F04AtanDown ^ 2)) = q11EdgeS001G001082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F04AtanDown ^ 2) 1 q11EdgeS001G001082F04AtanP1 q11EdgeS001G001082F04AtanP2 q11EdgeS001G001082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b738290fc5aab569 : q11EdgeS001G001082F04AtanP3 = N3.frac (2437510307938023019233578760504048505159284266420024433181129) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G001082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F04AtanP3_exact : (q11EdgeS001G001082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G001082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G001082F04AtanP3 = N3.frac (2437510307938023019233578760504048505159284266420024433181129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b738290fc5aab569
  have hBridge2 : q11EdgeS001G001082F04AtanP2 = N3.frac (18111912328937131869405332846063691210481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_277caf1b4ad5705e
  have hBridge3 : q11EdgeS001G001082F04AtanDown = N3.frac (11600883803) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11600883803 : Int) * (11600883803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134580505010707742809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanDown) = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F04AtanDown ^ 2) = (q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanDown) := pow_two q11EdgeS001G001082F04AtanDown
  have hBridge10 : (q11EdgeS001G001082F04AtanDown ^ 2) = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18111912328937131869405332846063691210481 : Int) * (134580505010707742809 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2437510307938023019233578760504048505159284266420024433181129 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F04AtanP2 * (q11EdgeS001G001082F04AtanDown ^ 2)) = N3.frac (2437510307938023019233578760504048505159284266420024433181129) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2437510307938023019233578760504048505159284266420024433181129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2437510307938023019233578760504048505159284266420024433181129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F04AtanP2 * (q11EdgeS001G001082F04AtanDown ^ 2)) = q11EdgeS001G001082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F04AtanDown ^ 2) 2 q11EdgeS001G001082F04AtanP2 q11EdgeS001G001082F04AtanP3 q11EdgeS001G001082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e47f0653e9ba4c6b : q11EdgeS001G001082F04AtanP4 = N3.frac (328041368211104880101766484147783724032953940609867955833200954088144535044251361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G001082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F04AtanP4_exact : (q11EdgeS001G001082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G001082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G001082F04AtanP4 = N3.frac (328041368211104880101766484147783724032953940609867955833200954088144535044251361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e47f0653e9ba4c6b
  have hBridge2 : q11EdgeS001G001082F04AtanP3 = N3.frac (2437510307938023019233578760504048505159284266420024433181129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b738290fc5aab569
  have hBridge3 : q11EdgeS001G001082F04AtanDown = N3.frac (11600883803) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11600883803 : Int) * (11600883803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134580505010707742809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanDown) = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F04AtanDown ^ 2) = (q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanDown) := pow_two q11EdgeS001G001082F04AtanDown
  have hBridge10 : (q11EdgeS001G001082F04AtanDown ^ 2) = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2437510307938023019233578760504048505159284266420024433181129 : Int) * (134580505010707742809 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (328041368211104880101766484147783724032953940609867955833200954088144535044251361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F04AtanP3 * (q11EdgeS001G001082F04AtanDown ^ 2)) = N3.frac (328041368211104880101766484147783724032953940609867955833200954088144535044251361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (328041368211104880101766484147783724032953940609867955833200954088144535044251361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (328041368211104880101766484147783724032953940609867955833200954088144535044251361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F04AtanP3 * (q11EdgeS001G001082F04AtanDown ^ 2)) = q11EdgeS001G001082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F04AtanDown ^ 2) 3 q11EdgeS001G001082F04AtanP3 q11EdgeS001G001082F04AtanP4 q11EdgeS001G001082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0f502e921985bcfb : q11EdgeS001G001082F04AtanP5 = N3.frac (44147972998254023973577164302537725469966221633317140515943406846176793158834814307590036007536213049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G001082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F04AtanP5_exact : (q11EdgeS001G001082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G001082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G001082F04AtanP5 = N3.frac (44147972998254023973577164302537725469966221633317140515943406846176793158834814307590036007536213049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0f502e921985bcfb
  have hBridge2 : q11EdgeS001G001082F04AtanP4 = N3.frac (328041368211104880101766484147783724032953940609867955833200954088144535044251361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e47f0653e9ba4c6b
  have hBridge3 : q11EdgeS001G001082F04AtanDown = N3.frac (11600883803) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11600883803 : Int) * (11600883803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134580505010707742809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanDown) = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F04AtanDown ^ 2) = (q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanDown) := pow_two q11EdgeS001G001082F04AtanDown
  have hBridge10 : (q11EdgeS001G001082F04AtanDown ^ 2) = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (328041368211104880101766484147783724032953940609867955833200954088144535044251361 : Int) * (134580505010707742809 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (44147972998254023973577164302537725469966221633317140515943406846176793158834814307590036007536213049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F04AtanP4 * (q11EdgeS001G001082F04AtanDown ^ 2)) = N3.frac (44147972998254023973577164302537725469966221633317140515943406846176793158834814307590036007536213049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44147972998254023973577164302537725469966221633317140515943406846176793158834814307590036007536213049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (44147972998254023973577164302537725469966221633317140515943406846176793158834814307590036007536213049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F04AtanP4 * (q11EdgeS001G001082F04AtanDown ^ 2)) = q11EdgeS001G001082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F04AtanDown ^ 2) 4 q11EdgeS001G001082F04AtanP4 q11EdgeS001G001082F04AtanP5 q11EdgeS001G001082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_79a5f49757ace9bd : q11EdgeS001G001082F04AtanP6 = N3.frac (5941456501304115805050102123061884362366526270705992550958676090954965707104645447185886256583354880101756700082521714641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G001082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F04AtanP6_exact : (q11EdgeS001G001082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G001082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G001082F04AtanP6 = N3.frac (5941456501304115805050102123061884362366526270705992550958676090954965707104645447185886256583354880101756700082521714641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_79a5f49757ace9bd
  have hBridge2 : q11EdgeS001G001082F04AtanP5 = N3.frac (44147972998254023973577164302537725469966221633317140515943406846176793158834814307590036007536213049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0f502e921985bcfb
  have hBridge3 : q11EdgeS001G001082F04AtanDown = N3.frac (11600883803) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11600883803 : Int) * (11600883803 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134580505010707742809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanDown) = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F04AtanDown ^ 2) = (q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanDown) := pow_two q11EdgeS001G001082F04AtanDown
  have hBridge10 : (q11EdgeS001G001082F04AtanDown ^ 2) = N3.frac (134580505010707742809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44147972998254023973577164302537725469966221633317140515943406846176793158834814307590036007536213049 : Int) * (134580505010707742809 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5941456501304115805050102123061884362366526270705992550958676090954965707104645447185886256583354880101756700082521714641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F04AtanP5 * (q11EdgeS001G001082F04AtanDown ^ 2)) = N3.frac (5941456501304115805050102123061884362366526270705992550958676090954965707104645447185886256583354880101756700082521714641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5941456501304115805050102123061884362366526270705992550958676090954965707104645447185886256583354880101756700082521714641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5941456501304115805050102123061884362366526270705992550958676090954965707104645447185886256583354880101756700082521714641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F04AtanP5 * (q11EdgeS001G001082F04AtanDown ^ 2)) = q11EdgeS001G001082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F04AtanDown ^ 2) 5 q11EdgeS001G001082F04AtanP5 q11EdgeS001G001082F04AtanP6 q11EdgeS001G001082F04AtanP5_exact hBridge19
def q11EdgeS001G001082F04AtanSeries : QI := ⟨((1631246046043665105462462144719415337091119550926278830726651394894879502131987875543053630035294318774207291592433046828767291426574562868611213313417495552477 : Rat) / (45045 * 2 ^ 520)), ((1631246046184284268911446492440194575308353088060029221929967588020474554403809296542432042561531671803815410046255294034267226211090733203085368952773814410787 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G001082F04AtanShifted : QI := ⟨((1631246046043665105462462144719415337091119550926278830726651394894879502131987875543053630035294318774207291592433046828767291426574562868611213313417495552477 : Rat) / (45045 * 2 ^ 520)), ((1631246046184284268911446492440194575308353088060029221929967588020474554403809296542432042561531671803815410046255294034267226211090733203085368952773814410787 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G001082F04AtanPositive : QI := ⟨((4601161046532395477667272739923204153984527899455162220033787247118190526890944822393699338142243177851126117418842177757429845277556413336427823621935036130737331999407718057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4601161046535077575373534305593641728843110068813802963001069932891333971575684038955911526753590488779456727045379697179539081339627055969106419269994392999665354245977030999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G001082F04AtanValue : QI := ⟨((1715508372825 : Rat) / 1099511627776), ((1715508372827 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f45c8362c280f3e8 : q11EdgeS001G001082F04AtanSeries.lo = N3.frac (1631246046043665105462462144719415337091119550926278830726651394894879502131987875543053630035294318774207291592433046828767291426574562868611213313417495552477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_912a09b706a875d7 : q11EdgeS001G001082F04AtanSeries.hi = N3.frac (1631246046184284268911446492440194575308353088060029221929967588020474554403809296542432042561531671803815410046255294034267226211090733203085368952773814410787) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F04AtanSeries_exact : atser q11EdgeS001G001082F04AtanRatio = q11EdgeS001G001082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G001082F04AtanRatio q11EdgeS001G001082F04AtanDown q11EdgeS001G001082F04AtanUp q11EdgeS001G001082F04AtanH0 q11EdgeS001G001082F04AtanP6 q11EdgeS001G001082F04AtanSeries
    q11EdgeS001G001082F04AtanDown_exact q11EdgeS001G001082F04AtanUp_exact q11EdgeS001G001082F04AtanH0_exact q11EdgeS001G001082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F04AtanDown = N3.frac (11600883803) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G001082F04AtanUp = N3.frac (2900220951) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G001082F04AtanH0 = N3.frac (8947163830888894458736936873564064145995459467411071736556868393450939602583990560361360141973699148431271054262750483998173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8bda055ca7c3bb27
  have hBridge7 : q11EdgeS001G001082F04AtanP6 = N3.frac (5941456501304115805050102123061884362366526270705992550958676090954965707104645447185886256583354880101756700082521714641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_79a5f49757ace9bd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (11600883803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11600883803 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G001082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11600883803 : Int) * (8947163830888894458736936873564064145995459467411071736556868393450939602583990560361360141973699148431271054262750483998173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (103795007968546406818937782814362810634131753047032108451493657533987636510747873038800996698072466903031225232099476196044815837291919 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanH0) = N3.frac (103795007968546406818937782814362810634131753047032108451493657533987636510747873038800996698072466903031225232099476196044815837291919) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11600883803 : Int) * (5941456501304115805050102123061884362366526270705992550958676090954965707104645447185886256583354880101756700082521714641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (68926146492207965420042035322924527066036817363207142359455157585882816473970723394316439804198143747973476293834054922774564859723 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanP6) = N3.frac (68926146492207965420042035322924527066036817363207142359455157585882816473970723394316439804198143747973476293834054922774564859723) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68926146492207965420042035322924527066036817363207142359455157585882816473970723394316439804198143747973476293834054922774564859723 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (68926146492207965420042035322924527066036817363207142359455157585882816473970723394316439804198143747973476293834054922774564859723 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanP6) / (13 : Rat)) = N3.frac (68926146492207965420042035322924527066036817363207142359455157585882816473970723394316439804198143747973476293834054922774564859723) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((103795007968546406818937782814362810634131753047032108451493657533987636510747873038800996698072466903031225232099476196044815837291919 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (68926146492207965420042035322924527066036817363207142359455157585882816473970723394316439804198143747973476293834054922774564859723 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1631246046043665105462462144719415337091119550926278830726651394894879502131987875543053630035294318774207291592433046828767291426574562868611213313417495552477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanH0) - ((q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanP6) / (13 : Rat))) = N3.frac (1631246046043665105462462144719415337091119550926278830726651394894879502131987875543053630035294318774207291592433046828767291426574562868611213313417495552477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((103795007968546406818937782814362810634131753047032108451493657533987636510747873038800996698072466903031225232099476196044815837291919 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (68926146492207965420042035322924527066036817363207142359455157585882816473970723394316439804198143747973476293834054922774564859723 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1631246046043665105462462622377610528092319911817583618593623962530023829157484426567295700203212483391320414205360889921903464882765279138611828141151973432867 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanH0) + ((q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanP6) / (13 : Rat))) = N3.frac (1631246046043665105462462622377610528092319911817583618593623962530023829157484426567295700203212483391320414205360889921903464882765279138611828141151973432867) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2900220951 : Int) * 1099511627776 - (11600883803 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G001082F04AtanUp - q11EdgeS001G001082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1631246046043665105462462622377610528092319911817583618593623962530023829157484426567295700203212483391320414205360889921903464882765279138611828141151973432867 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1631246046184284268911446492440194575308353088060029221929967588020474554403809296542432042561531671803815410046255294034267226211090733203085368952773814410787 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanH0) + ((q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G001082F04AtanUp - q11EdgeS001G001082F04AtanDown)) = N3.frac (1631246046184284268911446492440194575308353088060029221929967588020474554403809296542432042561531671803815410046255294034267226211090733203085368952773814410787) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G001082F04AtanSeries.lo = N3.frac (1631246046043665105462462144719415337091119550926278830726651394894879502131987875543053630035294318774207291592433046828767291426574562868611213313417495552477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f45c8362c280f3e8
  have hBridge52 : q11EdgeS001G001082F04AtanSeries.hi = N3.frac (1631246046184284268911446492440194575308353088060029221929967588020474554403809296542432042561531671803815410046255294034267226211090733203085368952773814410787) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_912a09b706a875d7
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1631246046043665105462462144719415337091119550926278830726651394894879502131987875543053630035294318774207291592433046828767291426574562868611213313417495552477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1631246046043665105462462144719415337091119550926278830726651394894879502131987875543053630035294318774207291592433046828767291426574562868611213313417495552477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanH0) - ((q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanP6) / (13 : Rat))) = q11EdgeS001G001082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1631246046184284268911446492440194575308353088060029221929967588020474554403809296542432042561531671803815410046255294034267226211090733203085368952773814410787 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1631246046184284268911446492440194575308353088060029221929967588020474554403809296542432042561531671803815410046255294034267226211090733203085368952773814410787 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanH0) + ((q11EdgeS001G001082F04AtanDown * q11EdgeS001G001082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G001082F04AtanUp - q11EdgeS001G001082F04AtanDown)) = q11EdgeS001G001082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5d0bcdf4eb8ef224 : q11EdgeS001G001082F04AtanShifted.lo = N3.frac (1631246046043665105462462144719415337091119550926278830726651394894879502131987875543053630035294318774207291592433046828767291426574562868611213313417495552477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc9dc6aa3ef9385b : q11EdgeS001G001082F04AtanShifted.hi = N3.frac (1631246046184284268911446492440194575308353088060029221929967588020474554403809296542432042561531671803815410046255294034267226211090733203085368952773814410787) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F04AtanShifted_exact : atanS q11EdgeS001G001082F04AtanReduced = q11EdgeS001G001082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G001082F04AtanReduced q11EdgeS001G001082F04AtanRatio q11EdgeS001G001082F04AtanIndex q11EdgeS001G001082F04AtanSeries q11EdgeS001G001082F04AtanShifted
    q11EdgeS001G001082F04AtanIndex_exact q11EdgeS001G001082F04AtanRatio_exact q11EdgeS001G001082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F04AtanSeries.lo = N3.frac (1631246046043665105462462144719415337091119550926278830726651394894879502131987875543053630035294318774207291592433046828767291426574562868611213313417495552477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f45c8362c280f3e8
  have hBridge5 : q11EdgeS001G001082F04AtanSeries.hi = N3.frac (1631246046184284268911446492440194575308353088060029221929967588020474554403809296542432042561531671803815410046255294034267226211090733203085368952773814410787) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_912a09b706a875d7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1631246046043665105462462144719415337091119550926278830726651394894879502131987875543053630035294318774207291592433046828767291426574562868611213313417495552477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1631246046043665105462462144719415337091119550926278830726651394894879502131987875543053630035294318774207291592433046828767291426574562868611213313417495552477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G001082F04AtanSeries.lo) = N3.frac (1631246046043665105462462144719415337091119550926278830726651394894879502131987875543053630035294318774207291592433046828767291426574562868611213313417495552477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1631246046184284268911446492440194575308353088060029221929967588020474554403809296542432042561531671803815410046255294034267226211090733203085368952773814410787 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1631246046184284268911446492440194575308353088060029221929967588020474554403809296542432042561531671803815410046255294034267226211090733203085368952773814410787 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G001082F04AtanSeries.hi) = N3.frac (1631246046184284268911446492440194575308353088060029221929967588020474554403809296542432042561531671803815410046255294034267226211090733203085368952773814410787) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G001082F04AtanShifted.lo = N3.frac (1631246046043665105462462144719415337091119550926278830726651394894879502131987875543053630035294318774207291592433046828767291426574562868611213313417495552477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d0bcdf4eb8ef224
  have hBridge17 : q11EdgeS001G001082F04AtanShifted.hi = N3.frac (1631246046184284268911446492440194575308353088060029221929967588020474554403809296542432042561531671803815410046255294034267226211090733203085368952773814410787) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc9dc6aa3ef9385b
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1631246046043665105462462144719415337091119550926278830726651394894879502131987875543053630035294318774207291592433046828767291426574562868611213313417495552477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1631246046043665105462462144719415337091119550926278830726651394894879502131987875543053630035294318774207291592433046828767291426574562868611213313417495552477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G001082F04AtanSeries.lo) = q11EdgeS001G001082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1631246046184284268911446492440194575308353088060029221929967588020474554403809296542432042561531671803815410046255294034267226211090733203085368952773814410787 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1631246046184284268911446492440194575308353088060029221929967588020474554403809296542432042561531671803815410046255294034267226211090733203085368952773814410787 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G001082F04AtanSeries.hi) = q11EdgeS001G001082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G001082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8078c59dbf4f5ddb : q11EdgeS001G001082F04AtanPositive.lo = N3.frac (4601161046532395477667272739923204153984527899455162220033787247118190526890944822393699338142243177851126117418842177757429845277556413336427823621935036130737331999407718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ece71d9e732181df : q11EdgeS001G001082F04AtanPositive.hi = N3.frac (4601161046535077575373534305593641728843110068813802963001069932891333971575684038955911526753590488779456727045379697179539081339627055969106419269994392999665354245977030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F04AtanPositive_exact : atanP q11EdgeS001G001082F04AtanMagnitude = q11EdgeS001G001082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G001082F04AtanMagnitude q11EdgeS001G001082F04AtanReduced q11EdgeS001G001082F04AtanShifted q11EdgeS001G001082F04AtanPositive
    q11EdgeS001G001082F04AtanReduced_exact q11EdgeS001G001082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F04AtanMagnitude = N3.frac (1382162000287402106509) (14583111590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt7 : (1 : Int) * 14583111590000000000 < (1382162000287402106509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1367578888697402106508 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G001082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G001082F04AtanShifted.lo = N3.frac (1631246046043665105462462144719415337091119550926278830726651394894879502131987875543053630035294318774207291592433046828767291426574562868611213313417495552477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d0bcdf4eb8ef224
  have hBridge24 : q11EdgeS001G001082F04AtanShifted.hi = N3.frac (1631246046184284268911446492440194575308353088060029221929967588020474554403809296542432042561531671803815410046255294034267226211090733203085368952773814410787) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc9dc6aa3ef9385b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1631246046184284268911446492440194575308353088060029221929967588020474554403809296542432042561531671803815410046255294034267226211090733203085368952773814410787 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4601161046532395477667272739923204153984527899455162220033787247118190526890944822393699338142243177851126117418842177757429845277556413336427823621935036130737331999407718057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082F04AtanShifted.hi) = N3.frac (4601161046532395477667272739923204153984527899455162220033787247118190526890944822393699338142243177851126117418842177757429845277556413336427823621935036130737331999407718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1631246046043665105462462144719415337091119550926278830726651394894879502131987875543053630035294318774207291592433046828767291426574562868611213313417495552477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4601161046535077575373534305593641728843110068813802963001069932891333971575684038955911526753590488779456727045379697179539081339627055969106419269994392999665354245977030999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082F04AtanShifted.lo) = N3.frac (4601161046535077575373534305593641728843110068813802963001069932891333971575684038955911526753590488779456727045379697179539081339627055969106419269994392999665354245977030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G001082F04AtanPositive.lo = N3.frac (4601161046532395477667272739923204153984527899455162220033787247118190526890944822393699338142243177851126117418842177757429845277556413336427823621935036130737331999407718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8078c59dbf4f5ddb
  have hBridge46 : q11EdgeS001G001082F04AtanPositive.hi = N3.frac (4601161046535077575373534305593641728843110068813802963001069932891333971575684038955911526753590488779456727045379697179539081339627055969106419269994392999665354245977030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ece71d9e732181df
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4601161046532395477667272739923204153984527899455162220033787247118190526890944822393699338142243177851126117418842177757429845277556413336427823621935036130737331999407718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4601161046532395477667272739923204153984527899455162220033787247118190526890944822393699338142243177851126117418842177757429845277556413336427823621935036130737331999407718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082F04AtanShifted.hi) = q11EdgeS001G001082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4601161046535077575373534305593641728843110068813802963001069932891333971575684038955911526753590488779456727045379697179539081339627055969106419269994392999665354245977030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4601161046535077575373534305593641728843110068813802963001069932891333971575684038955911526753590488779456727045379697179539081339627055969106419269994392999665354245977030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082F04AtanShifted.lo) = q11EdgeS001G001082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G001082F04AtanValue_exact : atanI q11EdgeS001G001082F04AtanArgument = q11EdgeS001G001082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G001082F04AtanArgument q11EdgeS001G001082F04AtanMagnitude q11EdgeS001G001082F04AtanPositive q11EdgeS001G001082F04AtanValue
    q11EdgeS001G001082F04AtanMagnitude_exact q11EdgeS001G001082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F04AtanArgument = N3.frac (1382162000287402106509) (14583111590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14583111590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14583111589999999999 rfl
  have hInt7 : (0 : Int) * 14583111590000000000 ≤ (1382162000287402106509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1382162000287402106509 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G001082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082F04AtanPositive.lo = N3.frac (4601161046532395477667272739923204153984527899455162220033787247118190526890944822393699338142243177851126117418842177757429845277556413336427823621935036130737331999407718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8078c59dbf4f5ddb
  have hBridge10 : q11EdgeS001G001082F04AtanPositive.hi = N3.frac (4601161046535077575373534305593641728843110068813802963001069932891333971575684038955911526753590488779456727045379697179539081339627055969106419269994392999665354245977030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ece71d9e732181df
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1715508372825 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4601161046532395477667272739923204153984527899455162220033787247118190526890944822393699338142243177851126117418842177757429845277556413336427823621935036130737331999407718057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1229396404592847565737490310070778605832814755013902017154514815740763547579393645701316675176375380446504201360036864483142832410702671454125042270500173760112748749737951232 rfl
  have hInt13 : (4601161046532395477667272739923204153984527899455162220033787247118190526890944822393699338142243177851126117418842177757429845277556413336427823621935036130737331999407718057 : Int) * 1099511627776 < ((1715508372825 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1719601194060786644957392287801205470399158064266295051690982377777043389601577660793021351000031674730729612370482003489060994011485479147618628234768664639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G001082F04AtanPositive.lo) = N3.frac (1715508372825) 1099511627776 := root129_rdn_cert (1715508372825 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1715508372827 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4601161046535077575373534305593641728843110068813802963001069932891333971575684038955911526753590488779456727045379697179539081339627055969106419269994392999665354245977030999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1229396420805143332971746407152328564569235166484715094279083551884387758779324610776989512289150590029953814170058982402071460147339272883834458187967751865878453218101428223 rfl
  have hInt17 : (4601161046535077575373534305593641728843110068813802963001069932891333971575684038955911526753590488779456727045379697179539081339627055969106419269994392999665354245977030999 : Int) * 1099511627776 ≤ (1715508372827 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1719601177848490877723136190719655511662737652795481974566413641633419178401646695717348513887256465147279999560459885570132366274848877717909212317301086534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G001082F04AtanPositive.hi) = N3.frac (1715508372827) 1099511627776 := root129_rup_cert (1715508372827 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G001082F04AtanValue.lo = N3.frac (1715508372825) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G001082F04AtanValue.hi = N3.frac (1715508372827) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1715508372825 : Int) * 1099511627776 = (1715508372825 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G001082F04AtanPositive.lo) = q11EdgeS001G001082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1715508372827 : Int) * 1099511627776 = (1715508372827 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G001082F04AtanPositive.hi) = q11EdgeS001G001082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G001082F04 : EV := ⟨⟨((7200585485193 : Rat) / 1099511627776), ((3600292742709 : Rat) / 549755813888)⟩, ⟨((2124398504347 : Rat) / 1099511627776), ((4248797008759 : Rat) / 2199023255552)⟩, ⟨((1715508372825 : Rat) / 1099511627776), ((1715508372827 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G001082F04AtU_exact : edge q11EdgeS001G001082F04U q11EdgeS001G001082Y = q11EdgeS001G001082F04 := by
  refine q11Edge082_exact q11EdgeS001G001082F04U q11EdgeS001G001082Y q11EdgeS001G001082F04LogArgument q11EdgeS001G001082F04AtanArgument q11EdgeS001G001082F04LogValue q11EdgeS001G001082F04AtanValue q11EdgeS001G001082F04
    q11EdgeS001G001082F04LogArgument_exact q11EdgeS001G001082F04AtanArgument_exact q11EdgeS001G001082F04LogValue_exact q11EdgeS001G001082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F04U = N3.frac (1382162000287402106509) (200202768009426205000) := rfl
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
  have hInt18 : (0 : Int) * 200202768009426205000 ≤ (1382162000287402106509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1382162000287402106509 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G001082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40040553601885241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40040553601885240 rfl
  have hInt22 : (0 : Int) * 40040553601885241 ≤ (2916622318000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2916622318000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G001082F04LogValue.lo = N3.frac (2124398504347) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G001082F04LogValue.hi = N3.frac (4248797008759) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2124398504347 : Int) * (1099511627776 : Int) = (2124398504347 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F04LogValue.lo) = N3.frac (2124398504347) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4248797008759 : Int) * (2199023255552 : Int) = (4248797008759 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F04LogValue.hi) = N3.frac (4248797008759) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G001082F04AtanValue.lo = N3.frac (1715508372825) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G001082F04AtanValue.hi = N3.frac (1715508372827) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2124398504347 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1024886876571 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F04LogValue.lo) - (1 : Rat)) = N3.frac (1024886876571) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220125271339305105971300270080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1382162000287402106509 : Int) * (1024886876571 : Int) * (220125271339305105971300270080000 : Int) = (1416559695389681149259934878700639 : Int) * 200202768009426205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F04LogValue.lo) - (1 : Rat))) = N3.frac (1416559695389681149259934878700639) (220125271339305105971300270080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2916622318000000 : Int) * (1715508372825 : Int) * (343945736467664228080156672 : Int) = (39089765678884841471484375 : Int) * 40040553601885241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G001082Y * q11EdgeS001G001082F04AtanValue.lo) = N3.frac (39089765678884841471484375) (343945736467664228080156672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220125271339305105971300270080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (220125271339305105971300270080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1416559695389681149259934878700639 : Int) * 343945736467664228080156672 + (39089765678884841471484375 : Int) * 220125271339305105971300270080000) * (220125271339305105971300270080000 : Int) = (1441577145424167447801684878700639 : Int) * 220125271339305105971300270080000 * 343945736467664228080156672 := rfl
  have hBridge57 : ((q11EdgeS001G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F04AtanValue.lo)) = N3.frac (1441577145424167447801684878700639) (220125271339305105971300270080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4248797008759 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2049773753207 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F04LogValue.hi) - (1 : Rat)) = N3.frac (2049773753207) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1382162000287402106509 : Int) * (2049773753207 : Int) * (440250542678610211942600540160000 : Int) = (2833119390869202828538550894324363 : Int) * 200202768009426205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F04LogValue.hi) - (1 : Rat))) = N3.frac (2833119390869202828538550894324363) (440250542678610211942600540160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2916622318000000 : Int) * (1715508372827 : Int) * (343945736467664228080156672 : Int) = (39089765678930413695203125 : Int) * 40040553601885241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G001082Y * q11EdgeS001G001082F04AtanValue.hi) = N3.frac (39089765678930413695203125) (343945736467664228080156672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2833119390869202828538550894324363 : Int) * 343945736467664228080156672 + (39089765678930413695203125 : Int) * 440250542678610211942600540160000) * (440250542678610211942600540160000 : Int) = (2883154290938233758068410894324363 : Int) * 440250542678610211942600540160000 * 343945736467664228080156672 := rfl
  have hBridge77 : ((q11EdgeS001G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F04AtanValue.hi)) = N3.frac (2883154290938233758068410894324363) (440250542678610211942600540160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (220125271339305105971300270080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7200585485193 : Int) * 220125271339305105971300270080000 ≤ (1441577145424167447801684878700639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34787090204617048455957775908864 rfl
  have hInt80 : (1441577145424167447801684878700639 : Int) * 1099511627776 < ((7200585485193 : Int)+1) * 220125271339305105971300270080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185338181134688057515342494171135 rfl
  have hBridge81 : (rdn ((q11EdgeS001G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F04AtanValue.lo))) = N3.frac (7200585485193) 1099511627776 := root129_rdn_cert (7200585485193 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (440250542678610211942600540160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7200585485418 : Int)-1) * 440250542678610211942600540160000 < (2883154290938233758068410894324363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298297224548674974872279017586687 rfl
  have hInt84 : (2883154290938233758068410894324363 : Int) * 1099511627776 ≤ (7200585485418 : Int) * 440250542678610211942600540160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141953318129935237070321522573312 rfl
  have hBridge85 : (rup ((q11EdgeS001G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F04AtanValue.hi))) = N3.frac (7200585485418) 1099511627776 := root129_rup_cert (7200585485418 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G001082F04.g.lo = N3.frac (7200585485193) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7200585485193 : Int) * 1099511627776 = (7200585485193 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F04AtanValue.lo))) = q11EdgeS001G001082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G001082F04.g.hi = N3.frac (3600292742709) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7200585485418 : Int) * 549755813888 = (3600292742709 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F04AtanValue.hi))) = q11EdgeS001G001082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G001082F04.l.lo = N3.frac (2124398504347) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2124398504347 : Int) * 1099511627776 = (2124398504347 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F04LogValue.lo) = q11EdgeS001G001082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G001082F04.l.hi = N3.frac (4248797008759) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4248797008759 : Int) * 2199023255552 = (4248797008759 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F04LogValue.hi) = q11EdgeS001G001082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G001082F04.a.lo = N3.frac (1715508372825) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1715508372825 : Int) * 1099511627776 = (1715508372825 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G001082F04AtanValue.lo = q11EdgeS001G001082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G001082F04.a.hi = N3.frac (1715508372827) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1715508372827 : Int) * 1099511627776 = (1715508372827 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G001082F04AtanValue.hi = q11EdgeS001G001082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G001082F04_exact : edge (q11EdgeS001G001082X + frequencyEdge 4) q11EdgeS001G001082Y = q11EdgeS001G001082F04 := by
  rw [q11EdgeS001G001082F04U_exact]
  exact q11EdgeS001G001082F04AtU_exact

end Li2Lean.P0.Q11Data
end
