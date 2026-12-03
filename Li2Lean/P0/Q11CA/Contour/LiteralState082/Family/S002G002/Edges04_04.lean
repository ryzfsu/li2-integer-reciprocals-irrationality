/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G002.Coordinates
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
def q11EdgeS002G002082P04U : Rat := ((330557201747117972419 : Rat) / 200802930740815405000)
def q11EdgeS002G002082P04LogArgument : Rat := ((110110193446466866189524943149477644711561 : Rat) / 40321816994100708375080764285314025000000)
def q11EdgeS002G002082P04AtanArgument : Rat := ((330557201747117972419 : Rat) / 29019473110000000000)
theorem q11EdgeS002G002082P04U_exact : q11EdgeS002G002082X - pinnedEdge 4 = q11EdgeS002G002082P04U := by
  have hBridge1 : q11EdgeS002G002082X = N3.frac (481159399802729526169) (200802930740815405000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481159399802729526169 : Int) * 32 - (24 : Int) * 200802930740815405000) * (200802930740815405000 : Int) = (330557201747117972419 : Int) * 200802930740815405000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G002082X - pinnedEdge 4) = N3.frac (330557201747117972419) (200802930740815405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G002082P04U = N3.frac (330557201747117972419) (200802930740815405000) := rfl
  have hInt9 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (330557201747117972419 : Int) * 200802930740815405000 = (330557201747117972419 : Int) * 200802930740815405000 := rfl
  have hBridge12 : (q11EdgeS002G002082X - pinnedEdge 4) = q11EdgeS002G002082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G002082P04LogArgument_exact : q11EdgeS002G002082P04U ^ 2 + q11EdgeS002G002082Y ^ 2 = q11EdgeS002G002082P04LogArgument := by
  have hBridge1 : q11EdgeS002G002082P04U = N3.frac (330557201747117972419) (200802930740815405000) := rfl
  have hInt2 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (330557201747117972419 : Int) * (330557201747117972419 : Int) * (40321816994100708375080764285314025000000 : Int) = (109268063626884853117424943149477644711561 : Int) * 200802930740815405000 * 200802930740815405000 := rfl
  have hBridge6 : (q11EdgeS002G002082P04U * q11EdgeS002G002082P04U) = N3.frac (109268063626884853117424943149477644711561) (40321816994100708375080764285314025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P04U ^ 2) = (q11EdgeS002G002082P04U * q11EdgeS002G002082P04U) := pow_two q11EdgeS002G002082P04U
  have hBridge8 : (q11EdgeS002G002082P04U ^ 2) = N3.frac (109268063626884853117424943149477644711561) (40321816994100708375080764285314025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
  have hInt10 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1612872679764028335003230571412561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5803894622000000 : Int) * (5803894622000000 : Int) * (1612872679764028335003230571412561 : Int) = (33685192783280522884000000000000 : Int) * 40160586148163081 * 40160586148163081 := rfl
  have hBridge14 : (q11EdgeS002G002082Y * q11EdgeS002G002082Y) = N3.frac (33685192783280522884000000000000) (1612872679764028335003230571412561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G002082Y ^ 2) = (q11EdgeS002G002082Y * q11EdgeS002G002082Y) := pow_two q11EdgeS002G002082Y
  have hBridge16 : (q11EdgeS002G002082Y ^ 2) = N3.frac (33685192783280522884000000000000) (1612872679764028335003230571412561) := hBridge15.trans hBridge14
  have hInt17 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1612872679764028335003230571412561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((109268063626884853117424943149477644711561 : Int) * 1612872679764028335003230571412561 + (33685192783280522884000000000000 : Int) * 40321816994100708375080764285314025000000) * (40321816994100708375080764285314025000000 : Int) = (110110193446466866189524943149477644711561 : Int) * 40321816994100708375080764285314025000000 * 1612872679764028335003230571412561 := rfl
  have hBridge21 : ((q11EdgeS002G002082P04U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = N3.frac (110110193446466866189524943149477644711561) (40321816994100708375080764285314025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G002082P04LogArgument = N3.frac (110110193446466866189524943149477644711561) (40321816994100708375080764285314025000000) := rfl
  have hInt23 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (110110193446466866189524943149477644711561 : Int) * 40321816994100708375080764285314025000000 = (110110193446466866189524943149477644711561 : Int) * 40321816994100708375080764285314025000000 := rfl
  have hBridge26 : ((q11EdgeS002G002082P04U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = q11EdgeS002G002082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G002082P04AtanArgument_exact : q11EdgeS002G002082P04U / q11EdgeS002G002082Y = q11EdgeS002G002082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G002082P04U = N3.frac (330557201747117972419) (200802930740815405000) := rfl
  have hBridge2 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5803894622000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (330557201747117972419 : Int) * 40160586148163081 * (29019473110000000000 : Int) = (330557201747117972419 : Int) * 200802930740815405000 * (5803894622000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G002082P04U / q11EdgeS002G002082Y) = N3.frac (330557201747117972419) (29019473110000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G002082P04AtanArgument = N3.frac (330557201747117972419) (29019473110000000000) := rfl
  have hInt10 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (330557201747117972419 : Int) * 29019473110000000000 = (330557201747117972419 : Int) * 29019473110000000000 := rfl
  have hBridge13 : (q11EdgeS002G002082P04U / q11EdgeS002G002082Y) = q11EdgeS002G002082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G002082P04LogK : Int := 2
def q11EdgeS002G002082P04LogDown : Rat := ((750632331677 : Rat) / 1099511627776)
def q11EdgeS002G002082P04LogUp : Rat := ((375316165839 : Rat) / 549755813888)
def q11EdgeS002G002082P04LogY : Rat := ((-348879296099 : Rat) / 1850143959453)
theorem q11EdgeS002G002082P04LogK_exact : logRed q11EdgeS002G002082P04LogArgument = q11EdgeS002G002082P04LogK := by
  have hBridge1 : q11EdgeS002G002082P04LogArgument = N3.frac (110110193446466866189524943149477644711561) (40321816994100708375080764285314025000000) := rfl
  have hInt2 : (40321816994100708375080764285314025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2163674206495907803740361576681194133959 : Int) * 110110193446466866189524943149477644711561 + (5908528017654840164061659664720460532470 : Int) * 40321816994100708375080764285314025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G002082P04LogArgument.num = (110110193446466866189524943149477644711561 : Int) ∧ q11EdgeS002G002082P04LogArgument.den = (40321816994100708375080764285314025000000 : Nat) := N3.canonical hInt2 (-2163674206495907803740361576681194133959) (5908528017654840164061659664720460532470) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 110110193446466866189524943149477644711561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (110110193446466866189524943149477644711561 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 110110193446466866189524943149477644711561 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40321816994100708375080764285314025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40321816994100708375080764285314025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40321816994100708375080764285314025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (161287267976402833500323057141256100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (110110193446466866189524943149477644711561 : Int) * 1 * (161287267976402833500323057141256100000000 : Int) = (110110193446466866189524943149477644711561 : Int) * 40321816994100708375080764285314025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G002082P04LogArgument / pow2z (2 : Int)) = N3.frac (110110193446466866189524943149477644711561) (161287267976402833500323057141256100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (161287267976402833500323057141256100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161287267976402833500323057141256099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (110110193446466866189524943149477644711561 : Int) * 3 ≤ (4 : Int) * 161287267976402833500323057141256100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314818491566210735432717399116591465865317 rfl
  have hBridge42 : (q11EdgeS002G002082P04LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (161287267976402833500323057141256100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161287267976402833500323057141256099999999 rfl
  have hInt45 : (2 : Int) * 161287267976402833500323057141256100000000 ≤ (110110193446466866189524943149477644711561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7756044386594931567928715165920734134683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G002082P04LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G002082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G002082P04LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 110110193446466866189524943149477644711561 : Int) - (Nat.log2 40321816994100708375080764285314025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G002082P04LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G002082P04LogDown_exact : rdn (q11EdgeS002G002082P04LogArgument / pow2z q11EdgeS002G002082P04LogK) = q11EdgeS002G002082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G002082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G002082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G002082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P04LogArgument = N3.frac (110110193446466866189524943149477644711561) (40321816994100708375080764285314025000000) := rfl
  have hInt10 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (161287267976402833500323057141256100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (110110193446466866189524943149477644711561 : Int) * 1 * (161287267976402833500323057141256100000000 : Int) = (110110193446466866189524943149477644711561 : Int) * 40321816994100708375080764285314025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P04LogArgument / pow2z q11EdgeS002G002082P04LogK) = N3.frac (110110193446466866189524943149477644711561) (161287267976402833500323057141256100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (161287267976402833500323057141256100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (750632331677 : Int) * 161287267976402833500323057141256100000000 ≤ (110110193446466866189524943149477644711561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114639234717044847730052925331553415918336 rfl
  have hInt18 : (110110193446466866189524943149477644711561 : Int) * 1099511627776 < ((750632331677 : Int)+1) * 161287267976402833500323057141256100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46648033259357985770270131809702684081663 rfl
  have hBridge19 : (rdn (q11EdgeS002G002082P04LogArgument / pow2z q11EdgeS002G002082P04LogK)) = N3.frac (750632331677) 1099511627776 := root129_rdn_cert (750632331677 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G002082P04LogDown = N3.frac (750632331677) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750632331677 : Int) * 1099511627776 = (750632331677 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G002082P04LogArgument / pow2z q11EdgeS002G002082P04LogK)) = q11EdgeS002G002082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G002082P04LogUp_exact : rup (q11EdgeS002G002082P04LogArgument / pow2z q11EdgeS002G002082P04LogK) = q11EdgeS002G002082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G002082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G002082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G002082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P04LogArgument = N3.frac (110110193446466866189524943149477644711561) (40321816994100708375080764285314025000000) := rfl
  have hInt10 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (161287267976402833500323057141256100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (110110193446466866189524943149477644711561 : Int) * 1 * (161287267976402833500323057141256100000000 : Int) = (110110193446466866189524943149477644711561 : Int) * 40321816994100708375080764285314025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P04LogArgument / pow2z q11EdgeS002G002082P04LogK) = N3.frac (110110193446466866189524943149477644711561) (161287267976402833500323057141256100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (161287267976402833500323057141256100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((750632331678 : Int)-1) * 161287267976402833500323057141256100000000 < (110110193446466866189524943149477644711561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114639234717044847730052925331553415918335 rfl
  have hInt18 : (110110193446466866189524943149477644711561 : Int) * 1099511627776 ≤ (750632331678 : Int) * 161287267976402833500323057141256100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46648033259357985770270131809702684081664 rfl
  have hBridge19 : (rup (q11EdgeS002G002082P04LogArgument / pow2z q11EdgeS002G002082P04LogK)) = N3.frac (750632331678) 1099511627776 := root129_rup_cert (750632331678 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G002082P04LogUp = N3.frac (375316165839) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750632331678 : Int) * 549755813888 = (375316165839 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G002082P04LogArgument / pow2z q11EdgeS002G002082P04LogK)) = q11EdgeS002G002082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G002082P04LogY_exact : logCoordinate q11EdgeS002G002082P04LogDown = q11EdgeS002G002082P04LogY := by
  have hBridge1 : q11EdgeS002G002082P04LogDown = N3.frac (750632331677) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((750632331677 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-348879296099 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G002082P04LogDown - (1 : Rat)) = N3.frac (-348879296099) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((750632331677 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1850143959453 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G002082P04LogDown + (1 : Rat)) = N3.frac (1850143959453) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-348879296099 : Int) * 1099511627776 * (1850143959453 : Int) = (-348879296099 : Int) * 1099511627776 * (1850143959453 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G002082P04LogDown - (1 : Rat)) / (q11EdgeS002G002082P04LogDown + (1 : Rat))) = N3.frac (-348879296099) (1850143959453) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G002082P04LogDown = ((q11EdgeS002G002082P04LogDown - (1 : Rat)) / (q11EdgeS002G002082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G002082P04LogDown = N3.frac (-348879296099) (1850143959453) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G002082P04LogY = N3.frac (-348879296099) (1850143959453) := rfl
  have hInt23 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-348879296099 : Int) * 1850143959453 = (-348879296099 : Int) * 1850143959453 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G002082P04LogDown = q11EdgeS002G002082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G002082P04LogH0 : Rat := ((61041241433578703410422060840046748232675594785155428777404365637781232160595102317248921192805882251566576184544845779425956 : Rat) / 60310745376340236265508460340189441518562330279817951785953387517371208218407651873585148528700926345873105686621710090097955)
def q11EdgeS002G002082P04LogH1 : Rat := ((6001606005237494779307327272105830677915948413858202872771588766896120555387524932641464899779150201 : Rat) / 17619097209492714487513502912637192262302257246033253813892274311000873693375179694093343856871465995)
def q11EdgeS002G002082P04LogH2 : Rat := ((1056334383562554775072155965693516755235418433224198505963453319090769960736 : Rat) / 5147218535278390590398691108439317773101826901593748664731699173386363845555)
def q11EdgeS002G002082P04LogH3 : Rat := ((44185658227553068055555942672851282877109495253325 : Rat) / 300740251726850271489362422902576027807966009112479)
def q11EdgeS002G002082P04LogH4 : Rat := ((1435141120256424764378204 : Rat) / 12551119792568221729550433)
def q11EdgeS002G002082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082P04LogP1 : Rat := ((121716763246533716617801 : Rat) / 3423032670700424108059209)
def q11EdgeS002G002082P04LogP2 : Rat := ((14814970455212740974934965225712208938710075601 : Rat) / 11717152664682478109975159333866598486024649705681)
def q11EdgeS002G002082P04LogP3 : Rat := ((1803230251401521035733060268088320864080861865277839142099486732373401 : Rat) / 40108196378792653951158632013812865764429820012418820764143110441971666329)
def q11EdgeS002G002082P04LogP4 : Rat := ((219483349588826409541504069453173843021975801999179194290704146408490482673880050835135511201 : Rat) / 137291666567475697305300022695874225420537069449609769978381358267539275532793608005922159923673761)
def q11EdgeS002G002082P04LogP5 : Rat := ((26714802898459377448161669167698899361468823610117637707770137860787720150056789437465234846796592588939706871489001 : Rat) / 469953860075378464406559431222255388456329846336243780150286136498996427675903780833131027496370854643167057298350987715049)
def q11EdgeS002G002082P04LogP6 : Rat := ((3251639339569592757254631614582209704467916337407976938162158244871406780965172952794951518059970708204444943241646324842220714570492306801 : Rat) / 1608667416759796159550364367165975448231441489875999113407678406738179125228904921174377823780881625619999913507687934411131036387640217632912336241)
theorem q11EdgeS002G002082P04LogH6_exact : hsum (q11EdgeS002G002082P04LogY ^ 2) 6 0 = q11EdgeS002G002082P04LogH6 := by
  have hBridge1 : q11EdgeS002G002082P04LogY = N3.frac (-348879296099) (1850143959453) := rfl
  have hInt2 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348879296099 : Int) * (-348879296099 : Int) * (3423032670700424108059209 : Int) = (121716763246533716617801 : Int) * 1850143959453 * 1850143959453 := rfl
  have hBridge6 : (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogY) = N3.frac (121716763246533716617801) (3423032670700424108059209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P04LogY ^ 2) = (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogY) := pow_two q11EdgeS002G002082P04LogY
  have hBridge8 : (q11EdgeS002G002082P04LogY ^ 2) = N3.frac (121716763246533716617801) (3423032670700424108059209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G002082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G002082P04LogH5_exact : hsum (q11EdgeS002G002082P04LogY ^ 2) 5 1 = q11EdgeS002G002082P04LogH5 := by
  have hBridge1 : q11EdgeS002G002082P04LogY = N3.frac (-348879296099) (1850143959453) := rfl
  have hInt2 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348879296099 : Int) * (-348879296099 : Int) * (3423032670700424108059209 : Int) = (121716763246533716617801 : Int) * 1850143959453 * 1850143959453 := rfl
  have hBridge6 : (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogY) = N3.frac (121716763246533716617801) (3423032670700424108059209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P04LogY ^ 2) = (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogY) := pow_two q11EdgeS002G002082P04LogY
  have hBridge8 : (q11EdgeS002G002082P04LogY ^ 2) = N3.frac (121716763246533716617801) (3423032670700424108059209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121716763246533716617801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3423032670700424108059209 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G002082P04LogY ^ 2) * q11EdgeS002G002082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082P04LogY ^ 2) * q11EdgeS002G002082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082P04LogY ^ 2) * q11EdgeS002G002082P04LogH6)) = q11EdgeS002G002082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P04LogY ^ 2) 5 0 q11EdgeS002G002082P04LogH6 q11EdgeS002G002082P04LogH5 q11EdgeS002G002082P04LogH6_exact hBridge32
theorem q11EdgeS002G002082P04LogH4_exact : hsum (q11EdgeS002G002082P04LogY ^ 2) 4 2 = q11EdgeS002G002082P04LogH4 := by
  have hBridge1 : q11EdgeS002G002082P04LogY = N3.frac (-348879296099) (1850143959453) := rfl
  have hInt2 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348879296099 : Int) * (-348879296099 : Int) * (3423032670700424108059209 : Int) = (121716763246533716617801 : Int) * 1850143959453 * 1850143959453 := rfl
  have hBridge6 : (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogY) = N3.frac (121716763246533716617801) (3423032670700424108059209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P04LogY ^ 2) = (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogY) := pow_two q11EdgeS002G002082P04LogY
  have hBridge8 : (q11EdgeS002G002082P04LogY ^ 2) = N3.frac (121716763246533716617801) (3423032670700424108059209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P04LogH4 = N3.frac (1435141120256424764378204) (12551119792568221729550433) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37653359377704665188651299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121716763246533716617801 : Int) * (1 : Int) * (37653359377704665188651299 : Int) = (121716763246533716617801 : Int) * 3423032670700424108059209 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G002082P04LogY ^ 2) * q11EdgeS002G002082P04LogH5) = N3.frac (121716763246533716617801) (37653359377704665188651299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37653359377704665188651299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12551119792568221729550433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37653359377704665188651299 + (121716763246533716617801 : Int) * 9) * (12551119792568221729550433 : Int) = (1435141120256424764378204 : Int) * 9 * 37653359377704665188651299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082P04LogY ^ 2) * q11EdgeS002G002082P04LogH5)) = N3.frac (1435141120256424764378204) (12551119792568221729550433) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12551119792568221729550433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12551119792568221729550433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1435141120256424764378204 : Int) * 12551119792568221729550433 = (1435141120256424764378204 : Int) * 12551119792568221729550433 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082P04LogY ^ 2) * q11EdgeS002G002082P04LogH5)) = q11EdgeS002G002082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P04LogY ^ 2) 4 1 q11EdgeS002G002082P04LogH5 q11EdgeS002G002082P04LogH4 q11EdgeS002G002082P04LogH5_exact hBridge32
theorem q11EdgeS002G002082P04LogH3_exact : hsum (q11EdgeS002G002082P04LogY ^ 2) 3 3 = q11EdgeS002G002082P04LogH3 := by
  have hBridge1 : q11EdgeS002G002082P04LogY = N3.frac (-348879296099) (1850143959453) := rfl
  have hInt2 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348879296099 : Int) * (-348879296099 : Int) * (3423032670700424108059209 : Int) = (121716763246533716617801 : Int) * 1850143959453 * 1850143959453 := rfl
  have hBridge6 : (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogY) = N3.frac (121716763246533716617801) (3423032670700424108059209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P04LogY ^ 2) = (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogY) := pow_two q11EdgeS002G002082P04LogY
  have hBridge8 : (q11EdgeS002G002082P04LogY ^ 2) = N3.frac (121716763246533716617801) (3423032670700424108059209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P04LogH3 = N3.frac (44185658227553068055555942672851282877109495253325) (300740251726850271489362422902576027807966009112479) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P04LogH4 = N3.frac (1435141120256424764378204) (12551119792568221729550433) := rfl
  have hInt19 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12551119792568221729550433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42962893103835753069908917557510861115423715587497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121716763246533716617801 : Int) * (1435141120256424764378204 : Int) * (42962893103835753069908917557510861115423715587497 : Int) = (174680731959616426521003587905774537383682809404 : Int) * 3423032670700424108059209 * 12551119792568221729550433 := rfl
  have hBridge23 : ((q11EdgeS002G002082P04LogY ^ 2) * q11EdgeS002G002082P04LogH4) = N3.frac (174680731959616426521003587905774537383682809404) (42962893103835753069908917557510861115423715587497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42962893103835753069908917557510861115423715587497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (300740251726850271489362422902576027807966009112479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42962893103835753069908917557510861115423715587497 + (174680731959616426521003587905774537383682809404 : Int) * 7) * (300740251726850271489362422902576027807966009112479 : Int) = (44185658227553068055555942672851282877109495253325 : Int) * 7 * 42962893103835753069908917557510861115423715587497 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082P04LogY ^ 2) * q11EdgeS002G002082P04LogH4)) = N3.frac (44185658227553068055555942672851282877109495253325) (300740251726850271489362422902576027807966009112479) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (300740251726850271489362422902576027807966009112479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (300740251726850271489362422902576027807966009112479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44185658227553068055555942672851282877109495253325 : Int) * 300740251726850271489362422902576027807966009112479 = (44185658227553068055555942672851282877109495253325 : Int) * 300740251726850271489362422902576027807966009112479 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082P04LogY ^ 2) * q11EdgeS002G002082P04LogH4)) = q11EdgeS002G002082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P04LogY ^ 2) 3 2 q11EdgeS002G002082P04LogH4 q11EdgeS002G002082P04LogH3 q11EdgeS002G002082P04LogH4_exact hBridge32
theorem q11EdgeS002G002082P04LogH2_exact : hsum (q11EdgeS002G002082P04LogY ^ 2) 2 4 = q11EdgeS002G002082P04LogH2 := by
  have hBridge1 : q11EdgeS002G002082P04LogY = N3.frac (-348879296099) (1850143959453) := rfl
  have hInt2 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348879296099 : Int) * (-348879296099 : Int) * (3423032670700424108059209 : Int) = (121716763246533716617801 : Int) * 1850143959453 * 1850143959453 := rfl
  have hBridge6 : (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogY) = N3.frac (121716763246533716617801) (3423032670700424108059209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P04LogY ^ 2) = (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogY) := pow_two q11EdgeS002G002082P04LogY
  have hBridge8 : (q11EdgeS002G002082P04LogY ^ 2) = N3.frac (121716763246533716617801) (3423032670700424108059209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P04LogH2 = N3.frac (1056334383562554775072155965693516755235418433224198505963453319090769960736) (5147218535278390590398691108439317773101826901593748664731699173386363845555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P04LogH3 = N3.frac (44185658227553068055555942672851282877109495253325) (300740251726850271489362422902576027807966009112479) := rfl
  have hInt19 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (300740251726850271489362422902576027807966009112479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1029443707055678118079738221687863554620365380318749732946339834677272769111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121716763246533716617801 : Int) * (44185658227553068055555942672851282877109495253325 : Int) * (1029443707055678118079738221687863554620365380318749732946339834677272769111 : Int) = (5378135301375331398483548801130640123010610581089754603422696882699438325 : Int) * 3423032670700424108059209 * 300740251726850271489362422902576027807966009112479 := rfl
  have hBridge23 : ((q11EdgeS002G002082P04LogY ^ 2) * q11EdgeS002G002082P04LogH3) = N3.frac (5378135301375331398483548801130640123010610581089754603422696882699438325) (1029443707055678118079738221687863554620365380318749732946339834677272769111) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1029443707055678118079738221687863554620365380318749732946339834677272769111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5147218535278390590398691108439317773101826901593748664731699173386363845555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1029443707055678118079738221687863554620365380318749732946339834677272769111 + (5378135301375331398483548801130640123010610581089754603422696882699438325 : Int) * 5) * (5147218535278390590398691108439317773101826901593748664731699173386363845555 : Int) = (1056334383562554775072155965693516755235418433224198505963453319090769960736 : Int) * 5 * 1029443707055678118079738221687863554620365380318749732946339834677272769111 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082P04LogY ^ 2) * q11EdgeS002G002082P04LogH3)) = N3.frac (1056334383562554775072155965693516755235418433224198505963453319090769960736) (5147218535278390590398691108439317773101826901593748664731699173386363845555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5147218535278390590398691108439317773101826901593748664731699173386363845555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5147218535278390590398691108439317773101826901593748664731699173386363845555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1056334383562554775072155965693516755235418433224198505963453319090769960736 : Int) * 5147218535278390590398691108439317773101826901593748664731699173386363845555 = (1056334383562554775072155965693516755235418433224198505963453319090769960736 : Int) * 5147218535278390590398691108439317773101826901593748664731699173386363845555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082P04LogY ^ 2) * q11EdgeS002G002082P04LogH3)) = q11EdgeS002G002082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P04LogY ^ 2) 2 3 q11EdgeS002G002082P04LogH3 q11EdgeS002G002082P04LogH2 q11EdgeS002G002082P04LogH3_exact hBridge32
theorem q11EdgeS002G002082P04LogH1_exact : hsum (q11EdgeS002G002082P04LogY ^ 2) 1 5 = q11EdgeS002G002082P04LogH1 := by
  have hBridge1 : q11EdgeS002G002082P04LogY = N3.frac (-348879296099) (1850143959453) := rfl
  have hInt2 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348879296099 : Int) * (-348879296099 : Int) * (3423032670700424108059209 : Int) = (121716763246533716617801 : Int) * 1850143959453 * 1850143959453 := rfl
  have hBridge6 : (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogY) = N3.frac (121716763246533716617801) (3423032670700424108059209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P04LogY ^ 2) = (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogY) := pow_two q11EdgeS002G002082P04LogY
  have hBridge8 : (q11EdgeS002G002082P04LogY ^ 2) = N3.frac (121716763246533716617801) (3423032670700424108059209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P04LogH1 = N3.frac (6001606005237494779307327272105830677915948413858202872771588766896120555387524932641464899779150201) (17619097209492714487513502912637192262302257246033253813892274311000873693375179694093343856871465995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P04LogH2 = N3.frac (1056334383562554775072155965693516755235418433224198505963453319090769960736) (5147218535278390590398691108439317773101826901593748664731699173386363845555) := rfl
  have hInt19 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5147218535278390590398691108439317773101826901593748664731699173386363845555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17619097209492714487513502912637192262302257246033253813892274311000873693375179694093343856871465995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121716763246533716617801 : Int) * (1056334383562554775072155965693516755235418433224198505963453319090769960736 : Int) * (17619097209492714487513502912637192262302257246033253813892274311000873693375179694093343856871465995 : Int) = (128573602073256616802826301226766590481862665180451601474163996562495990929131701277016947488661536 : Int) * 3423032670700424108059209 * 5147218535278390590398691108439317773101826901593748664731699173386363845555 := rfl
  have hBridge23 : ((q11EdgeS002G002082P04LogY ^ 2) * q11EdgeS002G002082P04LogH2) = N3.frac (128573602073256616802826301226766590481862665180451601474163996562495990929131701277016947488661536) (17619097209492714487513502912637192262302257246033253813892274311000873693375179694093343856871465995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17619097209492714487513502912637192262302257246033253813892274311000873693375179694093343856871465995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17619097209492714487513502912637192262302257246033253813892274311000873693375179694093343856871465995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17619097209492714487513502912637192262302257246033253813892274311000873693375179694093343856871465995 + (128573602073256616802826301226766590481862665180451601474163996562495990929131701277016947488661536 : Int) * 3) * (17619097209492714487513502912637192262302257246033253813892274311000873693375179694093343856871465995 : Int) = (6001606005237494779307327272105830677915948413858202872771588766896120555387524932641464899779150201 : Int) * 3 * 17619097209492714487513502912637192262302257246033253813892274311000873693375179694093343856871465995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082P04LogY ^ 2) * q11EdgeS002G002082P04LogH2)) = N3.frac (6001606005237494779307327272105830677915948413858202872771588766896120555387524932641464899779150201) (17619097209492714487513502912637192262302257246033253813892274311000873693375179694093343856871465995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17619097209492714487513502912637192262302257246033253813892274311000873693375179694093343856871465995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17619097209492714487513502912637192262302257246033253813892274311000873693375179694093343856871465995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6001606005237494779307327272105830677915948413858202872771588766896120555387524932641464899779150201 : Int) * 17619097209492714487513502912637192262302257246033253813892274311000873693375179694093343856871465995 = (6001606005237494779307327272105830677915948413858202872771588766896120555387524932641464899779150201 : Int) * 17619097209492714487513502912637192262302257246033253813892274311000873693375179694093343856871465995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082P04LogY ^ 2) * q11EdgeS002G002082P04LogH2)) = q11EdgeS002G002082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P04LogY ^ 2) 1 4 q11EdgeS002G002082P04LogH2 q11EdgeS002G002082P04LogH1 q11EdgeS002G002082P04LogH2_exact hBridge32
theorem q11EdgeS002G002082P04LogH0_exact : hsum (q11EdgeS002G002082P04LogY ^ 2) 0 6 = q11EdgeS002G002082P04LogH0 := by
  have hBridge1 : q11EdgeS002G002082P04LogY = N3.frac (-348879296099) (1850143959453) := rfl
  have hInt2 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348879296099 : Int) * (-348879296099 : Int) * (3423032670700424108059209 : Int) = (121716763246533716617801 : Int) * 1850143959453 * 1850143959453 := rfl
  have hBridge6 : (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogY) = N3.frac (121716763246533716617801) (3423032670700424108059209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P04LogY ^ 2) = (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogY) := pow_two q11EdgeS002G002082P04LogY
  have hBridge8 : (q11EdgeS002G002082P04LogY ^ 2) = N3.frac (121716763246533716617801) (3423032670700424108059209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P04LogH0 = N3.frac (61041241433578703410422060840046748232675594785155428777404365637781232160595102317248921192805882251566576184544845779425956) (60310745376340236265508460340189441518562330279817951785953387517371208218407651873585148528700926345873105686621710090097955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P04LogH1 = N3.frac (6001606005237494779307327272105830677915948413858202872771588766896120555387524932641464899779150201) (17619097209492714487513502912637192262302257246033253813892274311000873693375179694093343856871465995) := rfl
  have hInt19 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17619097209492714487513502912637192262302257246033253813892274311000873693375179694093343856871465995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60310745376340236265508460340189441518562330279817951785953387517371208218407651873585148528700926345873105686621710090097955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121716763246533716617801 : Int) * (6001606005237494779307327272105830677915948413858202872771588766896120555387524932641464899779150201 : Int) * (60310745376340236265508460340189441518562330279817951785953387517371208218407651873585148528700926345873105686621710090097955 : Int) = (730496057238467144913600499857306714113264505337476991450978120410023942187450443663772664104955905693470497923135689328001 : Int) * 3423032670700424108059209 * 17619097209492714487513502912637192262302257246033253813892274311000873693375179694093343856871465995 := rfl
  have hBridge23 : ((q11EdgeS002G002082P04LogY ^ 2) * q11EdgeS002G002082P04LogH1) = N3.frac (730496057238467144913600499857306714113264505337476991450978120410023942187450443663772664104955905693470497923135689328001) (60310745376340236265508460340189441518562330279817951785953387517371208218407651873585148528700926345873105686621710090097955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60310745376340236265508460340189441518562330279817951785953387517371208218407651873585148528700926345873105686621710090097955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (60310745376340236265508460340189441518562330279817951785953387517371208218407651873585148528700926345873105686621710090097955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60310745376340236265508460340189441518562330279817951785953387517371208218407651873585148528700926345873105686621710090097955 + (730496057238467144913600499857306714113264505337476991450978120410023942187450443663772664104955905693470497923135689328001 : Int) * 1) * (60310745376340236265508460340189441518562330279817951785953387517371208218407651873585148528700926345873105686621710090097955 : Int) = (61041241433578703410422060840046748232675594785155428777404365637781232160595102317248921192805882251566576184544845779425956 : Int) * 1 * 60310745376340236265508460340189441518562330279817951785953387517371208218407651873585148528700926345873105686621710090097955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082P04LogY ^ 2) * q11EdgeS002G002082P04LogH1)) = N3.frac (61041241433578703410422060840046748232675594785155428777404365637781232160595102317248921192805882251566576184544845779425956) (60310745376340236265508460340189441518562330279817951785953387517371208218407651873585148528700926345873105686621710090097955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (60310745376340236265508460340189441518562330279817951785953387517371208218407651873585148528700926345873105686621710090097955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60310745376340236265508460340189441518562330279817951785953387517371208218407651873585148528700926345873105686621710090097955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61041241433578703410422060840046748232675594785155428777404365637781232160595102317248921192805882251566576184544845779425956 : Int) * 60310745376340236265508460340189441518562330279817951785953387517371208218407651873585148528700926345873105686621710090097955 = (61041241433578703410422060840046748232675594785155428777404365637781232160595102317248921192805882251566576184544845779425956 : Int) * 60310745376340236265508460340189441518562330279817951785953387517371208218407651873585148528700926345873105686621710090097955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082P04LogY ^ 2) * q11EdgeS002G002082P04LogH1)) = q11EdgeS002G002082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P04LogY ^ 2) 0 5 q11EdgeS002G002082P04LogH1 q11EdgeS002G002082P04LogH0 q11EdgeS002G002082P04LogH1_exact hBridge32
theorem q11EdgeS002G002082P04LogP0_exact : (q11EdgeS002G002082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G002082P04LogP0 := by
  have hBridge1 : q11EdgeS002G002082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G002082P04LogP1_exact : (q11EdgeS002G002082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G002082P04LogP1 := by
  have hBridge1 : q11EdgeS002G002082P04LogP1 = N3.frac (121716763246533716617801) (3423032670700424108059209) := rfl
  have hBridge2 : q11EdgeS002G002082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082P04LogY = N3.frac (-348879296099) (1850143959453) := rfl
  have hInt4 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348879296099 : Int) * (-348879296099 : Int) * (3423032670700424108059209 : Int) = (121716763246533716617801 : Int) * 1850143959453 * 1850143959453 := rfl
  have hBridge8 : (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogY) = N3.frac (121716763246533716617801) (3423032670700424108059209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P04LogY ^ 2) = (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogY) := pow_two q11EdgeS002G002082P04LogY
  have hBridge10 : (q11EdgeS002G002082P04LogY ^ 2) = N3.frac (121716763246533716617801) (3423032670700424108059209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (121716763246533716617801 : Int) * (3423032670700424108059209 : Int) = (121716763246533716617801 : Int) * 1 * 3423032670700424108059209 := rfl
  have hBridge15 : (q11EdgeS002G002082P04LogP0 * (q11EdgeS002G002082P04LogY ^ 2)) = N3.frac (121716763246533716617801) (3423032670700424108059209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121716763246533716617801 : Int) * 3423032670700424108059209 = (121716763246533716617801 : Int) * 3423032670700424108059209 := rfl
  have hBridge19 : (q11EdgeS002G002082P04LogP0 * (q11EdgeS002G002082P04LogY ^ 2)) = q11EdgeS002G002082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P04LogY ^ 2) 0 q11EdgeS002G002082P04LogP0 q11EdgeS002G002082P04LogP1 q11EdgeS002G002082P04LogP0_exact hBridge19
theorem q11EdgeS002G002082P04LogP2_exact : (q11EdgeS002G002082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G002082P04LogP2 := by
  have hBridge1 : q11EdgeS002G002082P04LogP2 = N3.frac (14814970455212740974934965225712208938710075601) (11717152664682478109975159333866598486024649705681) := rfl
  have hBridge2 : q11EdgeS002G002082P04LogP1 = N3.frac (121716763246533716617801) (3423032670700424108059209) := rfl
  have hBridge3 : q11EdgeS002G002082P04LogY = N3.frac (-348879296099) (1850143959453) := rfl
  have hInt4 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348879296099 : Int) * (-348879296099 : Int) * (3423032670700424108059209 : Int) = (121716763246533716617801 : Int) * 1850143959453 * 1850143959453 := rfl
  have hBridge8 : (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogY) = N3.frac (121716763246533716617801) (3423032670700424108059209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P04LogY ^ 2) = (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogY) := pow_two q11EdgeS002G002082P04LogY
  have hBridge10 : (q11EdgeS002G002082P04LogY ^ 2) = N3.frac (121716763246533716617801) (3423032670700424108059209) := hBridge9.trans hBridge8
  have hInt11 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11717152664682478109975159333866598486024649705681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121716763246533716617801 : Int) * (121716763246533716617801 : Int) * (11717152664682478109975159333866598486024649705681 : Int) = (14814970455212740974934965225712208938710075601 : Int) * 3423032670700424108059209 * 3423032670700424108059209 := rfl
  have hBridge15 : (q11EdgeS002G002082P04LogP1 * (q11EdgeS002G002082P04LogY ^ 2)) = N3.frac (14814970455212740974934965225712208938710075601) (11717152664682478109975159333866598486024649705681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11717152664682478109975159333866598486024649705681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11717152664682478109975159333866598486024649705681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14814970455212740974934965225712208938710075601 : Int) * 11717152664682478109975159333866598486024649705681 = (14814970455212740974934965225712208938710075601 : Int) * 11717152664682478109975159333866598486024649705681 := rfl
  have hBridge19 : (q11EdgeS002G002082P04LogP1 * (q11EdgeS002G002082P04LogY ^ 2)) = q11EdgeS002G002082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P04LogY ^ 2) 1 q11EdgeS002G002082P04LogP1 q11EdgeS002G002082P04LogP2 q11EdgeS002G002082P04LogP1_exact hBridge19
theorem q11EdgeS002G002082P04LogP3_exact : (q11EdgeS002G002082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G002082P04LogP3 := by
  have hBridge1 : q11EdgeS002G002082P04LogP3 = N3.frac (1803230251401521035733060268088320864080861865277839142099486732373401) (40108196378792653951158632013812865764429820012418820764143110441971666329) := rfl
  have hBridge2 : q11EdgeS002G002082P04LogP2 = N3.frac (14814970455212740974934965225712208938710075601) (11717152664682478109975159333866598486024649705681) := rfl
  have hBridge3 : q11EdgeS002G002082P04LogY = N3.frac (-348879296099) (1850143959453) := rfl
  have hInt4 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348879296099 : Int) * (-348879296099 : Int) * (3423032670700424108059209 : Int) = (121716763246533716617801 : Int) * 1850143959453 * 1850143959453 := rfl
  have hBridge8 : (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogY) = N3.frac (121716763246533716617801) (3423032670700424108059209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P04LogY ^ 2) = (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogY) := pow_two q11EdgeS002G002082P04LogY
  have hBridge10 : (q11EdgeS002G002082P04LogY ^ 2) = N3.frac (121716763246533716617801) (3423032670700424108059209) := hBridge9.trans hBridge8
  have hInt11 : (11717152664682478109975159333866598486024649705681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40108196378792653951158632013812865764429820012418820764143110441971666329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14814970455212740974934965225712208938710075601 : Int) * (121716763246533716617801 : Int) * (40108196378792653951158632013812865764429820012418820764143110441971666329 : Int) = (1803230251401521035733060268088320864080861865277839142099486732373401 : Int) * 11717152664682478109975159333866598486024649705681 * 3423032670700424108059209 := rfl
  have hBridge15 : (q11EdgeS002G002082P04LogP2 * (q11EdgeS002G002082P04LogY ^ 2)) = N3.frac (1803230251401521035733060268088320864080861865277839142099486732373401) (40108196378792653951158632013812865764429820012418820764143110441971666329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40108196378792653951158632013812865764429820012418820764143110441971666329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40108196378792653951158632013812865764429820012418820764143110441971666329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1803230251401521035733060268088320864080861865277839142099486732373401 : Int) * 40108196378792653951158632013812865764429820012418820764143110441971666329 = (1803230251401521035733060268088320864080861865277839142099486732373401 : Int) * 40108196378792653951158632013812865764429820012418820764143110441971666329 := rfl
  have hBridge19 : (q11EdgeS002G002082P04LogP2 * (q11EdgeS002G002082P04LogY ^ 2)) = q11EdgeS002G002082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P04LogY ^ 2) 2 q11EdgeS002G002082P04LogP2 q11EdgeS002G002082P04LogP3 q11EdgeS002G002082P04LogP2_exact hBridge19
theorem q11EdgeS002G002082P04LogP4_exact : (q11EdgeS002G002082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G002082P04LogP4 := by
  have hBridge1 : q11EdgeS002G002082P04LogP4 = N3.frac (219483349588826409541504069453173843021975801999179194290704146408490482673880050835135511201) (137291666567475697305300022695874225420537069449609769978381358267539275532793608005922159923673761) := rfl
  have hBridge2 : q11EdgeS002G002082P04LogP3 = N3.frac (1803230251401521035733060268088320864080861865277839142099486732373401) (40108196378792653951158632013812865764429820012418820764143110441971666329) := rfl
  have hBridge3 : q11EdgeS002G002082P04LogY = N3.frac (-348879296099) (1850143959453) := rfl
  have hInt4 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348879296099 : Int) * (-348879296099 : Int) * (3423032670700424108059209 : Int) = (121716763246533716617801 : Int) * 1850143959453 * 1850143959453 := rfl
  have hBridge8 : (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogY) = N3.frac (121716763246533716617801) (3423032670700424108059209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P04LogY ^ 2) = (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogY) := pow_two q11EdgeS002G002082P04LogY
  have hBridge10 : (q11EdgeS002G002082P04LogY ^ 2) = N3.frac (121716763246533716617801) (3423032670700424108059209) := hBridge9.trans hBridge8
  have hInt11 : (40108196378792653951158632013812865764429820012418820764143110441971666329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (137291666567475697305300022695874225420537069449609769978381358267539275532793608005922159923673761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1803230251401521035733060268088320864080861865277839142099486732373401 : Int) * (121716763246533716617801 : Int) * (137291666567475697305300022695874225420537069449609769978381358267539275532793608005922159923673761 : Int) = (219483349588826409541504069453173843021975801999179194290704146408490482673880050835135511201 : Int) * 40108196378792653951158632013812865764429820012418820764143110441971666329 * 3423032670700424108059209 := rfl
  have hBridge15 : (q11EdgeS002G002082P04LogP3 * (q11EdgeS002G002082P04LogY ^ 2)) = N3.frac (219483349588826409541504069453173843021975801999179194290704146408490482673880050835135511201) (137291666567475697305300022695874225420537069449609769978381358267539275532793608005922159923673761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (137291666567475697305300022695874225420537069449609769978381358267539275532793608005922159923673761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (137291666567475697305300022695874225420537069449609769978381358267539275532793608005922159923673761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (219483349588826409541504069453173843021975801999179194290704146408490482673880050835135511201 : Int) * 137291666567475697305300022695874225420537069449609769978381358267539275532793608005922159923673761 = (219483349588826409541504069453173843021975801999179194290704146408490482673880050835135511201 : Int) * 137291666567475697305300022695874225420537069449609769978381358267539275532793608005922159923673761 := rfl
  have hBridge19 : (q11EdgeS002G002082P04LogP3 * (q11EdgeS002G002082P04LogY ^ 2)) = q11EdgeS002G002082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P04LogY ^ 2) 3 q11EdgeS002G002082P04LogP3 q11EdgeS002G002082P04LogP4 q11EdgeS002G002082P04LogP3_exact hBridge19
theorem q11EdgeS002G002082P04LogP5_exact : (q11EdgeS002G002082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G002082P04LogP5 := by
  have hBridge1 : q11EdgeS002G002082P04LogP5 = N3.frac (26714802898459377448161669167698899361468823610117637707770137860787720150056789437465234846796592588939706871489001) (469953860075378464406559431222255388456329846336243780150286136498996427675903780833131027496370854643167057298350987715049) := rfl
  have hBridge2 : q11EdgeS002G002082P04LogP4 = N3.frac (219483349588826409541504069453173843021975801999179194290704146408490482673880050835135511201) (137291666567475697305300022695874225420537069449609769978381358267539275532793608005922159923673761) := rfl
  have hBridge3 : q11EdgeS002G002082P04LogY = N3.frac (-348879296099) (1850143959453) := rfl
  have hInt4 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348879296099 : Int) * (-348879296099 : Int) * (3423032670700424108059209 : Int) = (121716763246533716617801 : Int) * 1850143959453 * 1850143959453 := rfl
  have hBridge8 : (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogY) = N3.frac (121716763246533716617801) (3423032670700424108059209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P04LogY ^ 2) = (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogY) := pow_two q11EdgeS002G002082P04LogY
  have hBridge10 : (q11EdgeS002G002082P04LogY ^ 2) = N3.frac (121716763246533716617801) (3423032670700424108059209) := hBridge9.trans hBridge8
  have hInt11 : (137291666567475697305300022695874225420537069449609769978381358267539275532793608005922159923673761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (469953860075378464406559431222255388456329846336243780150286136498996427675903780833131027496370854643167057298350987715049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (219483349588826409541504069453173843021975801999179194290704146408490482673880050835135511201 : Int) * (121716763246533716617801 : Int) * (469953860075378464406559431222255388456329846336243780150286136498996427675903780833131027496370854643167057298350987715049 : Int) = (26714802898459377448161669167698899361468823610117637707770137860787720150056789437465234846796592588939706871489001 : Int) * 137291666567475697305300022695874225420537069449609769978381358267539275532793608005922159923673761 * 3423032670700424108059209 := rfl
  have hBridge15 : (q11EdgeS002G002082P04LogP4 * (q11EdgeS002G002082P04LogY ^ 2)) = N3.frac (26714802898459377448161669167698899361468823610117637707770137860787720150056789437465234846796592588939706871489001) (469953860075378464406559431222255388456329846336243780150286136498996427675903780833131027496370854643167057298350987715049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (469953860075378464406559431222255388456329846336243780150286136498996427675903780833131027496370854643167057298350987715049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (469953860075378464406559431222255388456329846336243780150286136498996427675903780833131027496370854643167057298350987715049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26714802898459377448161669167698899361468823610117637707770137860787720150056789437465234846796592588939706871489001 : Int) * 469953860075378464406559431222255388456329846336243780150286136498996427675903780833131027496370854643167057298350987715049 = (26714802898459377448161669167698899361468823610117637707770137860787720150056789437465234846796592588939706871489001 : Int) * 469953860075378464406559431222255388456329846336243780150286136498996427675903780833131027496370854643167057298350987715049 := rfl
  have hBridge19 : (q11EdgeS002G002082P04LogP4 * (q11EdgeS002G002082P04LogY ^ 2)) = q11EdgeS002G002082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P04LogY ^ 2) 4 q11EdgeS002G002082P04LogP4 q11EdgeS002G002082P04LogP5 q11EdgeS002G002082P04LogP4_exact hBridge19
theorem q11EdgeS002G002082P04LogP6_exact : (q11EdgeS002G002082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G002082P04LogP6 := by
  have hBridge1 : q11EdgeS002G002082P04LogP6 = N3.frac (3251639339569592757254631614582209704467916337407976938162158244871406780965172952794951518059970708204444943241646324842220714570492306801) (1608667416759796159550364367165975448231441489875999113407678406738179125228904921174377823780881625619999913507687934411131036387640217632912336241) := rfl
  have hBridge2 : q11EdgeS002G002082P04LogP5 = N3.frac (26714802898459377448161669167698899361468823610117637707770137860787720150056789437465234846796592588939706871489001) (469953860075378464406559431222255388456329846336243780150286136498996427675903780833131027496370854643167057298350987715049) := rfl
  have hBridge3 : q11EdgeS002G002082P04LogY = N3.frac (-348879296099) (1850143959453) := rfl
  have hInt4 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348879296099 : Int) * (-348879296099 : Int) * (3423032670700424108059209 : Int) = (121716763246533716617801 : Int) * 1850143959453 * 1850143959453 := rfl
  have hBridge8 : (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogY) = N3.frac (121716763246533716617801) (3423032670700424108059209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P04LogY ^ 2) = (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogY) := pow_two q11EdgeS002G002082P04LogY
  have hBridge10 : (q11EdgeS002G002082P04LogY ^ 2) = N3.frac (121716763246533716617801) (3423032670700424108059209) := hBridge9.trans hBridge8
  have hInt11 : (469953860075378464406559431222255388456329846336243780150286136498996427675903780833131027496370854643167057298350987715049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1608667416759796159550364367165975448231441489875999113407678406738179125228904921174377823780881625619999913507687934411131036387640217632912336241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26714802898459377448161669167698899361468823610117637707770137860787720150056789437465234846796592588939706871489001 : Int) * (121716763246533716617801 : Int) * (1608667416759796159550364367165975448231441489875999113407678406738179125228904921174377823780881625619999913507687934411131036387640217632912336241 : Int) = (3251639339569592757254631614582209704467916337407976938162158244871406780965172952794951518059970708204444943241646324842220714570492306801 : Int) * 469953860075378464406559431222255388456329846336243780150286136498996427675903780833131027496370854643167057298350987715049 * 3423032670700424108059209 := rfl
  have hBridge15 : (q11EdgeS002G002082P04LogP5 * (q11EdgeS002G002082P04LogY ^ 2)) = N3.frac (3251639339569592757254631614582209704467916337407976938162158244871406780965172952794951518059970708204444943241646324842220714570492306801) (1608667416759796159550364367165975448231441489875999113407678406738179125228904921174377823780881625619999913507687934411131036387640217632912336241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1608667416759796159550364367165975448231441489875999113407678406738179125228904921174377823780881625619999913507687934411131036387640217632912336241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1608667416759796159550364367165975448231441489875999113407678406738179125228904921174377823780881625619999913507687934411131036387640217632912336241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3251639339569592757254631614582209704467916337407976938162158244871406780965172952794951518059970708204444943241646324842220714570492306801 : Int) * 1608667416759796159550364367165975448231441489875999113407678406738179125228904921174377823780881625619999913507687934411131036387640217632912336241 = (3251639339569592757254631614582209704467916337407976938162158244871406780965172952794951518059970708204444943241646324842220714570492306801 : Int) * 1608667416759796159550364367165975448231441489875999113407678406738179125228904921174377823780881625619999913507687934411131036387640217632912336241 := rfl
  have hBridge19 : (q11EdgeS002G002082P04LogP5 * (q11EdgeS002G002082P04LogY ^ 2)) = q11EdgeS002G002082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P04LogY ^ 2) 5 q11EdgeS002G002082P04LogP5 q11EdgeS002G002082P04LogP6 q11EdgeS002G002082P04LogP5_exact hBridge19
def q11EdgeS002G002082P04LogPositive : QI := ⟨((1104557215337 : Rat) / 1099511627776), ((552278608539 : Rat) / 549755813888)⟩
theorem q11EdgeS002G002082P04LogPositive_exact : logPos q11EdgeS002G002082P04LogArgument q11EdgeS002G002082P04LogK = q11EdgeS002G002082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G002082P04LogArgument q11EdgeS002G002082P04LogK q11EdgeS002G002082P04LogDown q11EdgeS002G002082P04LogUp q11EdgeS002G002082P04LogY q11EdgeS002G002082P04LogH0 q11EdgeS002G002082P04LogP6 q11EdgeS002G002082P04LogPositive
    q11EdgeS002G002082P04LogDown_exact q11EdgeS002G002082P04LogUp_exact q11EdgeS002G002082P04LogY_exact q11EdgeS002G002082P04LogH0_exact q11EdgeS002G002082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P04LogDown = N3.frac (750632331677) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G002082P04LogUp = N3.frac (375316165839) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G002082P04LogY = N3.frac (-348879296099) (1850143959453) := rfl
  have hBridge7 : q11EdgeS002G002082P04LogH0 = N3.frac (61041241433578703410422060840046748232675594785155428777404365637781232160595102317248921192805882251566576184544845779425956) (60310745376340236265508460340189441518562330279817951785953387517371208218407651873585148528700926345873105686621710090097955) := rfl
  have hBridge8 : q11EdgeS002G002082P04LogP6 = N3.frac (3251639339569592757254631614582209704467916337407976938162158244871406780965172952794951518059970708204444943241646324842220714570492306801) (1608667416759796159550364367165975448231441489875999113407678406738179125228904921174377823780881625619999913507687934411131036387640217632912336241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (750632331677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750632331676 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G002082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1850143959453 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1850143959452 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-348879296099 : Int) * 1 < (0 : Int) * 1850143959453 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348879296098 rfl
  have hBridge16 : q11EdgeS002G002082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G002082P04LogY) = N3.frac (348879296099) (1850143959453) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-348879296099) (1850143959453))
  have hInt18 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (60310745376340236265508460340189441518562330279817951785953387517371208218407651873585148528700926345873105686621710090097955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (111583561248143837310745324990067912675257698740076698733292453129887232991187227036227260521227829280022590701352220917483711832318218615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-348879296099 : Int) * (61041241433578703410422060840046748232675594785155428777404365637781232160595102317248921192805882251566576184544845779425956 : Int) * (111583561248143837310745324990067912675257698740076698733292453129887232991187227036227260521227829280022590701352220917483711832318218615 : Int) = (-21296025344356051708345139286376462153669733780061181126169363239998739476341320221388687411913239662673224339299462918224638545570145644 : Int) * 1850143959453 * 60310745376340236265508460340189441518562330279817951785953387517371208218407651873585148528700926345873105686621710090097955 := rfl
  have hBridge22 : (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogH0) = N3.frac (-21296025344356051708345139286376462153669733780061181126169363239998739476341320221388687411913239662673224339299462918224638545570145644) (111583561248143837310745324990067912675257698740076698733292453129887232991187227036227260521227829280022590701352220917483711832318218615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (111583561248143837310745324990067912675257698740076698733292453129887232991187227036227260521227829280022590701352220917483711832318218615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (111583561248143837310745324990067912675257698740076698733292453129887232991187227036227260521227829280022590701352220917483711832318218615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-21296025344356051708345139286376462153669733780061181126169363239998739476341320221388687411913239662673224339299462918224638545570145644 : Int) * (111583561248143837310745324990067912675257698740076698733292453129887232991187227036227260521227829280022590701352220917483711832318218615 : Int) = (-42592050688712103416690278572752924307339467560122362252338726479997478952682640442777374823826479325346448678598925836449277091140291288 : Int) * 1 * 111583561248143837310745324990067912675257698740076698733292453129887232991187227036227260521227829280022590701352220917483711832318218615 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogH0)) = N3.frac (-42592050688712103416690278572752924307339467560122362252338726479997478952682640442777374823826479325346448678598925836449277091140291288) (111583561248143837310745324990067912675257698740076698733292453129887232991187227036227260521227829280022590701352220917483711832318218615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1608667416759796159550364367165975448231441489875999113407678406738179125228904921174377823780881625619999913507687934411131036387640217632912336241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2976266303886998558455694450437302484213905584404882413674399706815065321454558075824840245543757833507681845962631292726924943618244090402579057060572206436173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (348879296099 : Int) * (3251639339569592757254631614582209704467916337407976938162158244871406780965172952794951518059970708204444943241646324842220714570492306801 : Int) * (2976266303886998558455694450437302484213905584404882413674399706815065321454558075824840245543757833507681845962631292726924943618244090402579057060572206436173 : Int) = (1134429643956856758775084453402993185662773467124117176373639019189385674515025011604896040301594066746925275981145577072864260135350149112627630469299 : Int) * 1850143959453 * 1608667416759796159550364367165975448231441489875999113407678406738179125228904921174377823780881625619999913507687934411131036387640217632912336241 := rfl
  have hBridge32 : ((-q11EdgeS002G002082P04LogY) * q11EdgeS002G002082P04LogP6) = N3.frac (1134429643956856758775084453402993185662773467124117176373639019189385674515025011604896040301594066746925275981145577072864260135350149112627630469299) (2976266303886998558455694450437302484213905584404882413674399706815065321454558075824840245543757833507681845962631292726924943618244090402579057060572206436173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1850143959453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-348879296099 : Int) * (-348879296099 : Int) * (3423032670700424108059209 : Int) = (121716763246533716617801 : Int) * 1850143959453 * 1850143959453 := rfl
  have hBridge37 : (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogY) = N3.frac (121716763246533716617801) (3423032670700424108059209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G002082P04LogY ^ 2) = (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogY) := pow_two q11EdgeS002G002082P04LogY
  have hBridge39 : (q11EdgeS002G002082P04LogY ^ 2) = N3.frac (121716763246533716617801) (3423032670700424108059209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3423032670700424108059209 - (121716763246533716617801 : Int) * 1) * (3423032670700424108059209 : Int) = (3301315907453890391441408 : Int) * 1 * 3423032670700424108059209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G002082P04LogY ^ 2)) = N3.frac (3301315907453890391441408) (3423032670700424108059209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2976266303886998558455694450437302484213905584404882413674399706815065321454558075824840245543757833507681845962631292726924943618244090402579057060572206436173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3423032670700424108059209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2870435733185865433490882917092709684098238711081336628831056335929234424100990352332619643113886840994791442954825006548880891813198391922466766969343496421376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3301315907453890391441408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1134429643956856758775084453402993185662773467124117176373639019189385674515025011604896040301594066746925275981145577072864260135350149112627630469299 : Int) * 3423032670700424108059209 * (2870435733185865433490882917092709684098238711081336628831056335929234424100990352332619643113886840994791442954825006548880891813198391922466766969343496421376 : Int) = (1134429643956856758775084453402993185662773467124117176373639019189385674515025011604896040301594066746925275981145577072864260135350149112627630469299 : Int) * 2976266303886998558455694450437302484213905584404882413674399706815065321454558075824840245543757833507681845962631292726924943618244090402579057060572206436173 * (3301315907453890391441408 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G002082P04LogY) * q11EdgeS002G002082P04LogP6) / ((1 : Rat) - (q11EdgeS002G002082P04LogY ^ 2))) = N3.frac (1134429643956856758775084453402993185662773467124117176373639019189385674515025011604896040301594066746925275981145577072864260135350149112627630469299) (2870435733185865433490882917092709684098238711081336628831056335929234424100990352332619643113886840994791442954825006548880891813198391922466766969343496421376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2870435733185865433490882917092709684098238711081336628831056335929234424100990352332619643113886840994791442954825006548880891813198391922466766969343496421376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1435217866592932716745441458546354842049119355540668314415528167964617212050495176166309821556943420497395721477412503274440445906599195961233383484671748210688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1134429643956856758775084453402993185662773467124117176373639019189385674515025011604896040301594066746925275981145577072864260135350149112627630469299 : Int) * (1435217866592932716745441458546354842049119355540668314415528167964617212050495176166309821556943420497395721477412503274440445906599195961233383484671748210688 : Int) = (1134429643956856758775084453402993185662773467124117176373639019189385674515025011604896040301594066746925275981145577072864260135350149112627630469299 : Int) * 1 * 2870435733185865433490882917092709684098238711081336628831056335929234424100990352332619643113886840994791442954825006548880891813198391922466766969343496421376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G002082P04LogY) * q11EdgeS002G002082P04LogP6) / ((1 : Rat) - (q11EdgeS002G002082P04LogY ^ 2)))) = N3.frac (1134429643956856758775084453402993185662773467124117176373639019189385674515025011604896040301594066746925275981145577072864260135350149112627630469299) (1435217866592932716745441458546354842049119355540668314415528167964617212050495176166309821556943420497395721477412503274440445906599195961233383484671748210688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G002082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G002082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G002082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G002082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((375316165839 : Int) * 1099511627776 - (750632331677 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G002082P04LogUp - q11EdgeS002G002082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (750632331677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (750632331677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (750632331677 : Int) = (1 : Int) * 1099511627776 * (750632331677 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G002082P04LogUp - q11EdgeS002G002082P04LogDown) / q11EdgeS002G002082P04LogDown) = N3.frac (1) (750632331677) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (111583561248143837310745324990067912675257698740076698733292453129887232991187227036227260521227829280022590701352220917483711832318218615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1435217866592932716745441458546354842049119355540668314415528167964617212050495176166309821556943420497395721477412503274440445906599195961233383484671748210688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (552558878638279095946994961540346614188910951883157301049978344666377626639440642824029281299423216891497352768803813760659571674040690445074852641598623061114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-42592050688712103416690278572752924307339467560122362252338726479997478952682640442777374823826479325346448678598925836449277091140291288 : Int) * 1435217866592932716745441458546354842049119355540668314415528167964617212050495176166309821556943420497395721477412503274440445906599195961233383484671748210688 - (1134429643956856758775084453402993185662773467124117176373639019189385674515025011604896040301594066746925275981145577072864260135350149112627630469299 : Int) * 111583561248143837310745324990067912675257698740076698733292453129887232991187227036227260521227829280022590701352220917483711832318218615) * (552558878638279095946994961540346614188910951883157301049978344666377626639440642824029281299423216891497352768803813760659571674040690445074852641598623061114880 : Int) = (-210914722141346955291900592770098771173392742004621591767753173485661949622789499481433517654830055828931453085548649339065802960114377377912302658577038687960371 : Int) * 111583561248143837310745324990067912675257698740076698733292453129887232991187227036227260521227829280022590701352220917483711832318218615 * 1435217866592932716745441458546354842049119355540668314415528167964617212050495176166309821556943420497395721477412503274440445906599195961233383484671748210688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082P04LogY) * q11EdgeS002G002082P04LogP6) / ((1 : Rat) - (q11EdgeS002G002082P04LogY ^ 2))))) = N3.frac (-210914722141346955291900592770098771173392742004621591767753173485661949622789499481433517654830055828931453085548649339065802960114377377912302658577038687960371) (552558878638279095946994961540346614188910951883157301049978344666377626639440642824029281299423216891497352768803813760659571674040690445074852641598623061114880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G002082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (552558878638279095946994961540346614188910951883157301049978344666377626639440642824029281299423216891497352768803813760659571674040690445074852641598623061114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (52696121085956487269114967493090306681529135883632402520177683321607363380378784449007919435446092309140906597977048278871495406536168140895352615508901888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-210914722141346955291900592770098771173392742004621591767753173485661949622789499481433517654830055828931453085548649339065802960114377377912302658577038687960371 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 552558878638279095946994961540346614188910951883157301049978344666377626639440642824029281299423216891497352768803813760659571674040690445074852641598623061114880) * (52696121085956487269114967493090306681529135883632402520177683321607363380378784449007919435446092309140906597977048278871495406536168140895352615508901888000000000000000000000 : Int) = (52937940168536123282028280388125124098195007777796448188362399233064548701131954268519223477289842052512682821718257317443414445303756969704404973233579774635349659636597286717 : Int) * 552558878638279095946994961540346614188910951883157301049978344666377626639440642824029281299423216891497352768803813760659571674040690445074852641598623061114880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082P04LogY) * q11EdgeS002G002082P04LogP6) / ((1 : Rat) - (q11EdgeS002G002082P04LogY ^ 2))))) + ((q11EdgeS002G002082P04LogK : Rat) * L2.lo)) = N3.frac (52937940168536123282028280388125124098195007777796448188362399233064548701131954268519223477289842052512682821718257317443414445303756969704404973233579774635349659636597286717) (52696121085956487269114967493090306681529135883632402520177683321607363380378784449007919435446092309140906597977048278871495406536168140895352615508901888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (111583561248143837310745324990067912675257698740076698733292453129887232991187227036227260521227829280022590701352220917483711832318218615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1435217866592932716745441458546354842049119355540668314415528167964617212050495176166309821556943420497395721477412503274440445906599195961233383484671748210688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (552558878638279095946994961540346614188910951883157301049978344666377626639440642824029281299423216891497352768803813760659571674040690445074852641598623061114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-42592050688712103416690278572752924307339467560122362252338726479997478952682640442777374823826479325346448678598925836449277091140291288 : Int) * 1435217866592932716745441458546354842049119355540668314415528167964617212050495176166309821556943420497395721477412503274440445906599195961233383484671748210688 + (1134429643956856758775084453402993185662773467124117176373639019189385674515025011604896040301594066746925275981145577072864260135350149112627630469299 : Int) * 111583561248143837310745324990067912675257698740076698733292453129887232991187227036227260521227829280022590701352220917483711832318218615) * (552558878638279095946994961540346614188910951883157301049978344666377626639440642824029281299423216891497352768803813760659571674040690445074852641598623061114880 : Int) = (-210914721267836129445120888513283742053087989044286022082182947677959904846962530104864258719060104796704021690416186833583708614008897073692687841853763226600141 : Int) * 111583561248143837310745324990067912675257698740076698733292453129887232991187227036227260521227829280022590701352220917483711832318218615 * 1435217866592932716745441458546354842049119355540668314415528167964617212050495176166309821556943420497395721477412503274440445906599195961233383484671748210688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P04LogY) * q11EdgeS002G002082P04LogP6) / ((1 : Rat) - (q11EdgeS002G002082P04LogY ^ 2))))) = N3.frac (-210914721267836129445120888513283742053087989044286022082182947677959904846962530104864258719060104796704021690416186833583708614008897073692687841853763226600141) (552558878638279095946994961540346614188910951883157301049978344666377626639440642824029281299423216891497352768803813760659571674040690445074852641598623061114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (552558878638279095946994961540346614188910951883157301049978344666377626639440642824029281299423216891497352768803813760659571674040690445074852641598623061114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (750632331677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (552558878638279095946994961540346614188910951883157301049978344666377626639440642824029281299423216891497352768803813760659571674040690445074852641598623061114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-210914721267836129445120888513283742053087989044286022082182947677959904846962530104864258719060104796704021690416186833583708614008897073692687841853763226600141 : Int) * 750632331677 + (1 : Int) * 552558878638279095946994961540346614188910951883157301049978344666377626639440642824029281299423216891497352768803813760659571674040690445074852641598623061114880) * (552558878638279095946994961540346614188910951883157301049978344666377626639440642824029281299423216891497352768803813760659571674040690445074852641598623061114880 : Int) = (-210914721267100004906754950764363018965394318834095866790851082345851920392414339119855493694291813328678659093773214796663130322577125440644375545175767581098701 : Int) * 552558878638279095946994961540346614188910951883157301049978344666377626639440642824029281299423216891497352768803813760659571674040690445074852641598623061114880 * 750632331677 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P04LogY) * q11EdgeS002G002082P04LogP6) / ((1 : Rat) - (q11EdgeS002G002082P04LogY ^ 2))))) + ((q11EdgeS002G002082P04LogUp - q11EdgeS002G002082P04LogDown) / q11EdgeS002G002082P04LogDown)) = N3.frac (-210914721267100004906754950764363018965394318834095866790851082345851920392414339119855493694291813328678659093773214796663130322577125440644375545175767581098701) (552558878638279095946994961540346614188910951883157301049978344666377626639440642824029281299423216891497352768803813760659571674040690445074852641598623061114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G002082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (552558878638279095946994961540346614188910951883157301049978344666377626639440642824029281299423216891497352768803813760659571674040690445074852641598623061114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (52696121085956487269114967493090306681529135883632402520177683321607363380378784449007919435446092309140906597977048278871495406536168140895352615508901888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-210914721267100004906754950764363018965394318834095866790851082345851920392414339119855493694291813328678659093773214796663130322577125440644375545175767581098701 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 552558878638279095946994961540346614188910951883157301049978344666377626639440642824029281299423216891497352768803813760659571674040690445074852641598623061114880) * (52696121085956487269114967493090306681529135883632402520177683321607363380378784449007919435446092309140906597977048278871495406536168140895352615508901888000000000000000000000 : Int) = (52937940251910809560013925659713669935587091240855531955803186838691259958348895820768252561859498785634636075881453974260437469202345108741465353859242815535753607970642434243 : Int) * 552558878638279095946994961540346614188910951883157301049978344666377626639440642824029281299423216891497352768803813760659571674040690445074852641598623061114880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P04LogY) * q11EdgeS002G002082P04LogP6) / ((1 : Rat) - (q11EdgeS002G002082P04LogY ^ 2))))) + ((q11EdgeS002G002082P04LogUp - q11EdgeS002G002082P04LogDown) / q11EdgeS002G002082P04LogDown)) + ((q11EdgeS002G002082P04LogK : Rat) * L2.hi)) = N3.frac (52937940251910809560013925659713669935587091240855531955803186838691259958348895820768252561859498785634636075881453974260437469202345108741465353859242815535753607970642434243) (52696121085956487269114967493090306681529135883632402520177683321607363380378784449007919435446092309140906597977048278871495406536168140895352615508901888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (52696121085956487269114967493090306681529135883632402520177683321607363380378784449007919435446092309140906597977048278871495406536168140895352615508901888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1104557215337 : Int) * 52696121085956487269114967493090306681529135883632402520177683321607363380378784449007919435446092309140906597977048278871495406536168140895352615508901888000000000000000000000 ≤ (52937940168536123282028280388125124098195007777796448188362399233064548701131954268519223477289842052512682821718257317443414445303756969704404973233579774635349659636597286717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50182693755605877738487321151249440585063853747024996373118044954564316278415434786092350745224817575095304011124196418749314046208474766350699728842684841962647339993653051392 rfl
  have hInt115 : (52937940168536123282028280388125124098195007777796448188362399233064548701131954268519223477289842052512682821718257317443414445303756969704404973233579774635349659636597286717 : Int) * 1099511627776 < ((1104557215337 : Int)+1) * 52696121085956487269114967493090306681529135883632402520177683321607363380378784449007919435446092309140906597977048278871495406536168140895352615508901888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2513427330350609530627646341840866096465282136607406147059638367043047101963349662915568690221274734045602586852851860122181360327693374544652886666217046037352660006346948607 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082P04LogY) * q11EdgeS002G002082P04LogP6) / ((1 : Rat) - (q11EdgeS002G002082P04LogY ^ 2))))) + ((q11EdgeS002G002082P04LogK : Rat) * L2.lo))) = N3.frac (1104557215337) 1099511627776 := root129_rdn_cert (1104557215337 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (52696121085956487269114967493090306681529135883632402520177683321607363380378784449007919435446092309140906597977048278871495406536168140895352615508901888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1104557217078 : Int)-1) * 52696121085956487269114967493090306681529135883632402520177683321607363380378784449007919435446092309140906597977048278871495406536168140895352615508901888000000000000000000000 < (52937940251910809560013925659713669935587091240855531955803186838691259958348895820768252561859498785634636075881453974260437469202345108741465353859242815535753607970642434243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30369029012645696404483522161874509928511773828603621222059896405894868096912616003062972161501436475474428419546423175553700974120777900158052163038609650666030894979972333567 rfl
  have hInt119 : (52937940251910809560013925659713669935587091240855531955803186838691259958348895820768252561859498785634636075881453974260437469202345108741465353859242815535753607970642434243 : Int) * 1099511627776 ≤ (1104557217078 : Int) * 52696121085956487269114967493090306681529135883632402520177683321607363380378784449007919435446092309140906597977048278871495406536168140895352615508901888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22327092073310790864631445331215796753017362055028781298117786915712495283466168445944947273944655833666478178430625103317794432415390240737300452470292237333969105020027666432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P04LogY) * q11EdgeS002G002082P04LogP6) / ((1 : Rat) - (q11EdgeS002G002082P04LogY ^ 2))))) + ((q11EdgeS002G002082P04LogUp - q11EdgeS002G002082P04LogDown) / q11EdgeS002G002082P04LogDown)) + ((q11EdgeS002G002082P04LogK : Rat) * L2.hi))) = N3.frac (1104557217078) 1099511627776 := root129_rup_cert (1104557217078 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G002082P04LogPositive.lo = N3.frac (1104557215337) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G002082P04LogPositive.hi = N3.frac (552278608539) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1104557215337 : Int) * 1099511627776 = (1104557215337 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082P04LogY) * q11EdgeS002G002082P04LogP6) / ((1 : Rat) - (q11EdgeS002G002082P04LogY ^ 2))))) + ((q11EdgeS002G002082P04LogK : Rat) * L2.lo))) = q11EdgeS002G002082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1104557217078 : Int) * 549755813888 = (552278608539 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G002082P04LogY * q11EdgeS002G002082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P04LogY) * q11EdgeS002G002082P04LogP6) / ((1 : Rat) - (q11EdgeS002G002082P04LogY ^ 2))))) + ((q11EdgeS002G002082P04LogUp - q11EdgeS002G002082P04LogDown) / q11EdgeS002G002082P04LogDown)) + ((q11EdgeS002G002082P04LogK : Rat) * L2.hi))) = q11EdgeS002G002082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G002082P04LogValue : QI := ⟨((1104557215337 : Rat) / 1099511627776), ((552278608539 : Rat) / 549755813888)⟩
theorem q11EdgeS002G002082P04LogValue_exact : logI q11EdgeS002G002082P04LogArgument = q11EdgeS002G002082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G002082P04LogArgument q11EdgeS002G002082P04LogK q11EdgeS002G002082P04LogPositive q11EdgeS002G002082P04LogValue q11EdgeS002G002082P04LogK_exact q11EdgeS002G002082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P04LogArgument = N3.frac (110110193446466866189524943149477644711561) (40321816994100708375080764285314025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40321816994100708375080764285314025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40321816994100708375080764285314024999999 rfl
  have hInt7 : (0 : Int) * 40321816994100708375080764285314025000000 < (110110193446466866189524943149477644711561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110110193446466866189524943149477644711560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G002082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082P04LogPositive.lo = N3.frac (1104557215337) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G002082P04LogPositive.hi = N3.frac (552278608539) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G002082P04LogValue.lo = N3.frac (1104557215337) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G002082P04LogValue.hi = N3.frac (552278608539) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1104557215337 : Int) * 1099511627776 = (1104557215337 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G002082P04LogPositive.lo = q11EdgeS002G002082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (552278608539 : Int) * 549755813888 = (552278608539 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G002082P04LogPositive.hi = q11EdgeS002G002082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G002082P04AtanMagnitude : Rat := ((330557201747117972419 : Rat) / 29019473110000000000)
def q11EdgeS002G002082P04AtanReduced : Rat := ((29019473110000000000 : Rat) / 330557201747117972419)
def q11EdgeS002G002082P04AtanRatio : Rat := ((29019473110000000000 : Rat) / 330557201747117972419)
def q11EdgeS002G002082P04AtanDown : Rat := ((48262824025 : Rat) / 549755813888)
def q11EdgeS002G002082P04AtanUp : Rat := ((96525648051 : Rat) / 1099511627776)
def q11EdgeS002G002082P04AtanIndex : Nat := 0
theorem q11EdgeS002G002082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G002082P04AtanArgument = q11EdgeS002G002082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G002082P04AtanArgument = N3.frac (330557201747117972419) (29019473110000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt5 : (0 : Int) * 29019473110000000000 ≤ (330557201747117972419 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 330557201747117972419 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G002082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G002082P04AtanMagnitude = N3.frac (330557201747117972419) (29019473110000000000) := rfl
  have hInt8 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (330557201747117972419 : Int) * 29019473110000000000 = (330557201747117972419 : Int) * 29019473110000000000 := rfl
  have hBridge11 : q11EdgeS002G002082P04AtanArgument = q11EdgeS002G002082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G002082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G002082P04AtanMagnitude = q11EdgeS002G002082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G002082P04AtanMagnitude = N3.frac (330557201747117972419) (29019473110000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt5 : (1 : Int) * 29019473110000000000 < (330557201747117972419 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 301537728637117972418 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G002082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (330557201747117972419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (330557201747117972419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 29019473110000000000 * (330557201747117972419 : Int) = (29019473110000000000 : Int) * 1 * (330557201747117972419 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G002082P04AtanMagnitude) = N3.frac (29019473110000000000) (330557201747117972419) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G002082P04AtanReduced = N3.frac (29019473110000000000) (330557201747117972419) := rfl
  have hInt14 : (330557201747117972419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (330557201747117972419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29019473110000000000 : Int) * 330557201747117972419 = (29019473110000000000 : Int) * 330557201747117972419 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G002082P04AtanMagnitude) = q11EdgeS002G002082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G002082P04AtanIndex_exact : atIdx q11EdgeS002G002082P04AtanReduced = q11EdgeS002G002082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G002082P04AtanReduced = N3.frac (29019473110000000000) (330557201747117972419) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (330557201747117972419 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330557201747117972418 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (29019473110000000000 : Int) * 8 < (1 : Int) * 330557201747117972419 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98401416867117972418 rfl
  have hBridge13 : q11EdgeS002G002082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G002082P04AtanIndex]
theorem q11EdgeS002G002082P04AtanRatio_exact : (q11EdgeS002G002082P04AtanReduced - (q11EdgeS002G002082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G002082P04AtanReduced * ((q11EdgeS002G002082P04AtanIndex : Rat) / 4)) = q11EdgeS002G002082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G002082P04AtanReduced = N3.frac (29019473110000000000) (330557201747117972419) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G002082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G002082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G002082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G002082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (330557201747117972419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (330557201747117972419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((29019473110000000000 : Int) * 1 - (0 : Int) * 330557201747117972419) * (330557201747117972419 : Int) = (29019473110000000000 : Int) * 330557201747117972419 * 1 := rfl
  have hBridge16 : (q11EdgeS002G002082P04AtanReduced - ((q11EdgeS002G002082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (29019473110000000000) (330557201747117972419) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (330557201747117972419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29019473110000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 330557201747117972419 * 1 := rfl
  have hBridge22 : (q11EdgeS002G002082P04AtanReduced * ((q11EdgeS002G002082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G002082P04AtanReduced * ((q11EdgeS002G002082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (330557201747117972419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (330557201747117972419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (29019473110000000000 : Int) * 1 * (330557201747117972419 : Int) = (29019473110000000000 : Int) * 330557201747117972419 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G002082P04AtanReduced - ((q11EdgeS002G002082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082P04AtanReduced * ((q11EdgeS002G002082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (29019473110000000000) (330557201747117972419) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G002082P04AtanRatio = N3.frac (29019473110000000000) (330557201747117972419) := rfl
  have hInt35 : (330557201747117972419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (330557201747117972419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (29019473110000000000 : Int) * 330557201747117972419 = (29019473110000000000 : Int) * 330557201747117972419 := rfl
  have hBridge38 : ((q11EdgeS002G002082P04AtanReduced - ((q11EdgeS002G002082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082P04AtanReduced * ((q11EdgeS002G002082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G002082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G002082P04AtanDown_exact : rdn q11EdgeS002G002082P04AtanRatio = q11EdgeS002G002082P04AtanDown := by
  have hBridge1 : q11EdgeS002G002082P04AtanRatio = N3.frac (29019473110000000000) (330557201747117972419) := rfl
  have hInt2 : 0 < (330557201747117972419 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (96525648050 : Int) * 330557201747117972419 ≤ (29019473110000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142806595813998867050 rfl
  have hInt4 : (29019473110000000000 : Int) * 1099511627776 < ((96525648050 : Int)+1) * 330557201747117972419 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187750605933119105368 rfl
  have hBridge5 : (rdn q11EdgeS002G002082P04AtanRatio) = N3.frac (96525648050) 1099511627776 := root129_rdn_cert (96525648050 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082P04AtanDown = N3.frac (48262824025) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96525648050 : Int) * 549755813888 = (48262824025 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G002082P04AtanRatio) = q11EdgeS002G002082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G002082P04AtanUp_exact : rup q11EdgeS002G002082P04AtanRatio = q11EdgeS002G002082P04AtanUp := by
  have hBridge1 : q11EdgeS002G002082P04AtanRatio = N3.frac (29019473110000000000) (330557201747117972419) := rfl
  have hInt2 : 0 < (330557201747117972419 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((96525648051 : Int)-1) * 330557201747117972419 < (29019473110000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142806595813998867049 rfl
  have hInt4 : (29019473110000000000 : Int) * 1099511627776 ≤ (96525648051 : Int) * 330557201747117972419 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187750605933119105369 rfl
  have hBridge5 : (rup q11EdgeS002G002082P04AtanRatio) = N3.frac (96525648051) 1099511627776 := root129_rup_cert (96525648051 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082P04AtanUp = N3.frac (96525648051) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96525648051 : Int) * 1099511627776 = (96525648051 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G002082P04AtanRatio) = q11EdgeS002G002082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G002082P04AtanH0 : Rat := ((1743088945012171622435022314360242570178996876889287069611102571679734986357856191575883154140367288645957525871085983857 : Rat) / (693 * 2 ^ 390))
def q11EdgeS002G002082P04AtanH1 : Rat := ((1918530657055008174408770367031532653022327938216508596999239828756017027690858431126229855399551 : Rat) / (693 * 2 ^ 312))
def q11EdgeS002G002082P04AtanH2 : Rat := ((19026948425205181458439919061299275735979141445197940378003556267958151637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G002082P04AtanH3 : Rat := ((8989176136958981975429629169868824333624749939039 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G002082P04AtanH4 : Rat := ((3303582302294417175636359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G002082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082P04AtanP1 : Rat := ((2329300182868117200625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G002082P04AtanP2 : Rat := ((5425639341909444231579913501520986500390625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G002082P04AtanP3 : Rat := ((12637942711286119513237236635205799862099466364001274843994140625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G002082P04AtanP4 : Rat := ((29437562268475547084438075368812634725509415200820847517570707356245520703277587890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G002082P04AtanP5 : Rat := ((68568919175151678836064294945512749680364989758025465473289113191864893181434209513278629455661773681640625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G002082P04AtanP6 : Rat := ((159717595973749953554664669871217721934407477627561671124560910710563832262335772832187359193060717935774084396421909332275390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G002082P04AtanH6_exact : hsum (-q11EdgeS002G002082P04AtanDown ^ 2) 6 0 = q11EdgeS002G002082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G002082P04AtanDown = N3.frac (48262824025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48262824025 : Int) * (48262824025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2329300182868117200625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanDown) = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P04AtanDown ^ 2) = (q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanDown) := pow_two q11EdgeS002G002082P04AtanDown
  have hBridge8 : (q11EdgeS002G002082P04AtanDown ^ 2) = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P04AtanDown ^ 2)) = N3.frac (-2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G002082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G002082P04AtanH5_exact : hsum (-q11EdgeS002G002082P04AtanDown ^ 2) 5 1 = q11EdgeS002G002082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G002082P04AtanDown = N3.frac (48262824025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48262824025 : Int) * (48262824025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2329300182868117200625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanDown) = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P04AtanDown ^ 2) = (q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanDown) := pow_two q11EdgeS002G002082P04AtanDown
  have hBridge8 : (q11EdgeS002G002082P04AtanDown ^ 2) = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P04AtanDown ^ 2)) = N3.frac (-2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2329300182868117200625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P04AtanDown ^ 2)) * q11EdgeS002G002082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082P04AtanDown ^ 2)) * q11EdgeS002G002082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082P04AtanDown ^ 2)) * q11EdgeS002G002082P04AtanH6)) = q11EdgeS002G002082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P04AtanDown ^ 2) 5 0 q11EdgeS002G002082P04AtanH6 q11EdgeS002G002082P04AtanH5 q11EdgeS002G002082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_379db32f9d32e311 : q11EdgeS002G002082P04AtanH4 = N3.frac (3303582302294417175636359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G002082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P04AtanH4_exact : hsum (-q11EdgeS002G002082P04AtanDown ^ 2) 4 2 = q11EdgeS002G002082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G002082P04AtanDown = N3.frac (48262824025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48262824025 : Int) * (48262824025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2329300182868117200625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanDown) = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P04AtanDown ^ 2) = (q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanDown) := pow_two q11EdgeS002G002082P04AtanDown
  have hBridge8 : (q11EdgeS002G002082P04AtanDown ^ 2) = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P04AtanDown ^ 2)) = N3.frac (-2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P04AtanH4 = N3.frac (3303582302294417175636359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_379db32f9d32e311
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2329300182868117200625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2329300182868117200625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P04AtanDown ^ 2)) * q11EdgeS002G002082P04AtanH5) = N3.frac (-2329300182868117200625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2329300182868117200625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3303582302294417175636359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082P04AtanDown ^ 2)) * q11EdgeS002G002082P04AtanH5)) = N3.frac (3303582302294417175636359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3303582302294417175636359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3303582302294417175636359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082P04AtanDown ^ 2)) * q11EdgeS002G002082P04AtanH5)) = q11EdgeS002G002082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P04AtanDown ^ 2) 4 1 q11EdgeS002G002082P04AtanH5 q11EdgeS002G002082P04AtanH4 q11EdgeS002G002082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5e797079a1428c14 : q11EdgeS002G002082P04AtanH3 = N3.frac (8989176136958981975429629169868824333624749939039) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G002082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P04AtanH3_exact : hsum (-q11EdgeS002G002082P04AtanDown ^ 2) 3 3 = q11EdgeS002G002082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G002082P04AtanDown = N3.frac (48262824025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48262824025 : Int) * (48262824025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2329300182868117200625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanDown) = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P04AtanDown ^ 2) = (q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanDown) := pow_two q11EdgeS002G002082P04AtanDown
  have hBridge8 : (q11EdgeS002G002082P04AtanDown ^ 2) = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P04AtanDown ^ 2)) = N3.frac (-2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P04AtanH3 = N3.frac (8989176136958981975429629169868824333624749939039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5e797079a1428c14
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P04AtanH4 = N3.frac (3303582302294417175636359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_379db32f9d32e311
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2329300182868117200625 : Int) * (3303582302294417175636359 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-7695034860854261565095818937596692928047524375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P04AtanDown ^ 2)) * q11EdgeS002G002082P04AtanH4) = N3.frac (-7695034860854261565095818937596692928047524375) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-7695034860854261565095818937596692928047524375 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8989176136958981975429629169868824333624749939039 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082P04AtanDown ^ 2)) * q11EdgeS002G002082P04AtanH4)) = N3.frac (8989176136958981975429629169868824333624749939039) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8989176136958981975429629169868824333624749939039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8989176136958981975429629169868824333624749939039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082P04AtanDown ^ 2)) * q11EdgeS002G002082P04AtanH4)) = q11EdgeS002G002082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P04AtanDown ^ 2) 3 2 q11EdgeS002G002082P04AtanH4 q11EdgeS002G002082P04AtanH3 q11EdgeS002G002082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8f6b1e4462b6524f : q11EdgeS002G002082P04AtanH2 = N3.frac (19026948425205181458439919061299275735979141445197940378003556267958151637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G002082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P04AtanH2_exact : hsum (-q11EdgeS002G002082P04AtanDown ^ 2) 2 4 = q11EdgeS002G002082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G002082P04AtanDown = N3.frac (48262824025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48262824025 : Int) * (48262824025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2329300182868117200625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanDown) = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P04AtanDown ^ 2) = (q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanDown) := pow_two q11EdgeS002G002082P04AtanDown
  have hBridge8 : (q11EdgeS002G002082P04AtanDown ^ 2) = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P04AtanDown ^ 2)) = N3.frac (-2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P04AtanH2 = N3.frac (19026948425205181458439919061299275735979141445197940378003556267958151637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8f6b1e4462b6524f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P04AtanH3 = N3.frac (8989176136958981975429629169868824333624749939039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5e797079a1428c14
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2329300182868117200625 : Int) * (8989176136958981975429629169868824333624749939039 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-20938489619652272065844837786527763643066525131674230581392176082699375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P04AtanDown ^ 2)) * q11EdgeS002G002082P04AtanH3) = N3.frac (-20938489619652272065844837786527763643066525131674230581392176082699375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-20938489619652272065844837786527763643066525131674230581392176082699375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19026948425205181458439919061299275735979141445197940378003556267958151637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082P04AtanDown ^ 2)) * q11EdgeS002G002082P04AtanH3)) = N3.frac (19026948425205181458439919061299275735979141445197940378003556267958151637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19026948425205181458439919061299275735979141445197940378003556267958151637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19026948425205181458439919061299275735979141445197940378003556267958151637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082P04AtanDown ^ 2)) * q11EdgeS002G002082P04AtanH3)) = q11EdgeS002G002082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P04AtanDown ^ 2) 2 3 q11EdgeS002G002082P04AtanH3 q11EdgeS002G002082P04AtanH2 q11EdgeS002G002082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f76cf2eedf20df35 : q11EdgeS002G002082P04AtanH1 = N3.frac (1918530657055008174408770367031532653022327938216508596999239828756017027690858431126229855399551) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G002082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P04AtanH1_exact : hsum (-q11EdgeS002G002082P04AtanDown ^ 2) 1 5 = q11EdgeS002G002082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G002082P04AtanDown = N3.frac (48262824025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48262824025 : Int) * (48262824025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2329300182868117200625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanDown) = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P04AtanDown ^ 2) = (q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanDown) := pow_two q11EdgeS002G002082P04AtanDown
  have hBridge8 : (q11EdgeS002G002082P04AtanDown ^ 2) = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P04AtanDown ^ 2)) = N3.frac (-2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P04AtanH1 = N3.frac (1918530657055008174408770367031532653022327938216508596999239828756017027690858431126229855399551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f76cf2eedf20df35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P04AtanH2 = N3.frac (19026948425205181458439919061299275735979141445197940378003556267958151637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8f6b1e4462b6524f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2329300182868117200625 : Int) * (19026948425205181458439919061299275735979141445197940378003556267958151637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-8863894889250532752362500644899137888706220628752300882660997052314052994016440183552340234625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P04AtanDown ^ 2)) * q11EdgeS002G002082P04AtanH2) = N3.frac (-8863894889250532752362500644899137888706220628752300882660997052314052994016440183552340234625) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-8863894889250532752362500644899137888706220628752300882660997052314052994016440183552340234625 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1918530657055008174408770367031532653022327938216508596999239828756017027690858431126229855399551 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082P04AtanDown ^ 2)) * q11EdgeS002G002082P04AtanH2)) = N3.frac (1918530657055008174408770367031532653022327938216508596999239828756017027690858431126229855399551) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1918530657055008174408770367031532653022327938216508596999239828756017027690858431126229855399551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1918530657055008174408770367031532653022327938216508596999239828756017027690858431126229855399551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082P04AtanDown ^ 2)) * q11EdgeS002G002082P04AtanH2)) = q11EdgeS002G002082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P04AtanDown ^ 2) 1 4 q11EdgeS002G002082P04AtanH2 q11EdgeS002G002082P04AtanH1 q11EdgeS002G002082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9cb805297e845677 : q11EdgeS002G002082P04AtanH0 = N3.frac (1743088945012171622435022314360242570178996876889287069611102571679734986357856191575883154140367288645957525871085983857) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G002082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P04AtanH0_exact : hsum (-q11EdgeS002G002082P04AtanDown ^ 2) 0 6 = q11EdgeS002G002082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G002082P04AtanDown = N3.frac (48262824025) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48262824025 : Int) * (48262824025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2329300182868117200625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanDown) = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P04AtanDown ^ 2) = (q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanDown) := pow_two q11EdgeS002G002082P04AtanDown
  have hBridge8 : (q11EdgeS002G002082P04AtanDown ^ 2) = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P04AtanDown ^ 2)) = N3.frac (-2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P04AtanH0 = N3.frac (1743088945012171622435022314360242570178996876889287069611102571679734986357856191575883154140367288645957525871085983857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9cb805297e845677
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P04AtanH1 = N3.frac (1918530657055008174408770367031532653022327938216508596999239828756017027690858431126229855399551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f76cf2eedf20df35
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2329300182868117200625 : Int) * (1918530657055008174408770367031532653022327938216508596999239828756017027690858431126229855399551 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-4468833810316319587977672161326989303899719234396421005740137385371265651588093461562382796288489855098038755001919375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P04AtanDown ^ 2)) * q11EdgeS002G002082P04AtanH1) = N3.frac (-4468833810316319587977672161326989303899719234396421005740137385371265651588093461562382796288489855098038755001919375) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-4468833810316319587977672161326989303899719234396421005740137385371265651588093461562382796288489855098038755001919375 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1743088945012171622435022314360242570178996876889287069611102571679734986357856191575883154140367288645957525871085983857 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082P04AtanDown ^ 2)) * q11EdgeS002G002082P04AtanH1)) = N3.frac (1743088945012171622435022314360242570178996876889287069611102571679734986357856191575883154140367288645957525871085983857) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1743088945012171622435022314360242570178996876889287069611102571679734986357856191575883154140367288645957525871085983857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1743088945012171622435022314360242570178996876889287069611102571679734986357856191575883154140367288645957525871085983857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082P04AtanDown ^ 2)) * q11EdgeS002G002082P04AtanH1)) = q11EdgeS002G002082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P04AtanDown ^ 2) 0 5 q11EdgeS002G002082P04AtanH1 q11EdgeS002G002082P04AtanH0 q11EdgeS002G002082P04AtanH1_exact hBridge33
theorem q11EdgeS002G002082P04AtanP0_exact : (q11EdgeS002G002082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G002082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G002082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0116634aa26e7522 : q11EdgeS002G002082P04AtanP1 = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G002082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P04AtanP1_exact : (q11EdgeS002G002082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G002082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G002082P04AtanP1 = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0116634aa26e7522
  have hBridge2 : q11EdgeS002G002082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082P04AtanDown = N3.frac (48262824025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48262824025 : Int) * (48262824025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2329300182868117200625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanDown) = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P04AtanDown ^ 2) = (q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanDown) := pow_two q11EdgeS002G002082P04AtanDown
  have hBridge10 : (q11EdgeS002G002082P04AtanDown ^ 2) = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2329300182868117200625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2329300182868117200625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P04AtanP0 * (q11EdgeS002G002082P04AtanDown ^ 2)) = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2329300182868117200625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2329300182868117200625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P04AtanP0 * (q11EdgeS002G002082P04AtanDown ^ 2)) = q11EdgeS002G002082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P04AtanDown ^ 2) 0 q11EdgeS002G002082P04AtanP0 q11EdgeS002G002082P04AtanP1 q11EdgeS002G002082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_94aca72b9b30c0e3 : q11EdgeS002G002082P04AtanP2 = N3.frac (5425639341909444231579913501520986500390625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G002082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P04AtanP2_exact : (q11EdgeS002G002082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G002082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G002082P04AtanP2 = N3.frac (5425639341909444231579913501520986500390625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_94aca72b9b30c0e3
  have hBridge2 : q11EdgeS002G002082P04AtanP1 = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0116634aa26e7522
  have hBridge3 : q11EdgeS002G002082P04AtanDown = N3.frac (48262824025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48262824025 : Int) * (48262824025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2329300182868117200625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanDown) = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P04AtanDown ^ 2) = (q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanDown) := pow_two q11EdgeS002G002082P04AtanDown
  have hBridge10 : (q11EdgeS002G002082P04AtanDown ^ 2) = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2329300182868117200625 : Int) * (2329300182868117200625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5425639341909444231579913501520986500390625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P04AtanP1 * (q11EdgeS002G002082P04AtanDown ^ 2)) = N3.frac (5425639341909444231579913501520986500390625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5425639341909444231579913501520986500390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5425639341909444231579913501520986500390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P04AtanP1 * (q11EdgeS002G002082P04AtanDown ^ 2)) = q11EdgeS002G002082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P04AtanDown ^ 2) 1 q11EdgeS002G002082P04AtanP1 q11EdgeS002G002082P04AtanP2 q11EdgeS002G002082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e76b820f35f00061 : q11EdgeS002G002082P04AtanP3 = N3.frac (12637942711286119513237236635205799862099466364001274843994140625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G002082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P04AtanP3_exact : (q11EdgeS002G002082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G002082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G002082P04AtanP3 = N3.frac (12637942711286119513237236635205799862099466364001274843994140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e76b820f35f00061
  have hBridge2 : q11EdgeS002G002082P04AtanP2 = N3.frac (5425639341909444231579913501520986500390625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_94aca72b9b30c0e3
  have hBridge3 : q11EdgeS002G002082P04AtanDown = N3.frac (48262824025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48262824025 : Int) * (48262824025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2329300182868117200625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanDown) = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P04AtanDown ^ 2) = (q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanDown) := pow_two q11EdgeS002G002082P04AtanDown
  have hBridge10 : (q11EdgeS002G002082P04AtanDown ^ 2) = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5425639341909444231579913501520986500390625 : Int) * (2329300182868117200625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (12637942711286119513237236635205799862099466364001274843994140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P04AtanP2 * (q11EdgeS002G002082P04AtanDown ^ 2)) = N3.frac (12637942711286119513237236635205799862099466364001274843994140625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12637942711286119513237236635205799862099466364001274843994140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (12637942711286119513237236635205799862099466364001274843994140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P04AtanP2 * (q11EdgeS002G002082P04AtanDown ^ 2)) = q11EdgeS002G002082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P04AtanDown ^ 2) 2 q11EdgeS002G002082P04AtanP2 q11EdgeS002G002082P04AtanP3 q11EdgeS002G002082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_071ed7a87588ef34 : q11EdgeS002G002082P04AtanP4 = N3.frac (29437562268475547084438075368812634725509415200820847517570707356245520703277587890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G002082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P04AtanP4_exact : (q11EdgeS002G002082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G002082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G002082P04AtanP4 = N3.frac (29437562268475547084438075368812634725509415200820847517570707356245520703277587890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_071ed7a87588ef34
  have hBridge2 : q11EdgeS002G002082P04AtanP3 = N3.frac (12637942711286119513237236635205799862099466364001274843994140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e76b820f35f00061
  have hBridge3 : q11EdgeS002G002082P04AtanDown = N3.frac (48262824025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48262824025 : Int) * (48262824025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2329300182868117200625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanDown) = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P04AtanDown ^ 2) = (q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanDown) := pow_two q11EdgeS002G002082P04AtanDown
  have hBridge10 : (q11EdgeS002G002082P04AtanDown ^ 2) = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12637942711286119513237236635205799862099466364001274843994140625 : Int) * (2329300182868117200625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (29437562268475547084438075368812634725509415200820847517570707356245520703277587890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P04AtanP3 * (q11EdgeS002G002082P04AtanDown ^ 2)) = N3.frac (29437562268475547084438075368812634725509415200820847517570707356245520703277587890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29437562268475547084438075368812634725509415200820847517570707356245520703277587890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (29437562268475547084438075368812634725509415200820847517570707356245520703277587890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P04AtanP3 * (q11EdgeS002G002082P04AtanDown ^ 2)) = q11EdgeS002G002082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P04AtanDown ^ 2) 3 q11EdgeS002G002082P04AtanP3 q11EdgeS002G002082P04AtanP4 q11EdgeS002G002082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2c2f87b1bfa42f4d : q11EdgeS002G002082P04AtanP5 = N3.frac (68568919175151678836064294945512749680364989758025465473289113191864893181434209513278629455661773681640625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G002082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P04AtanP5_exact : (q11EdgeS002G002082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G002082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G002082P04AtanP5 = N3.frac (68568919175151678836064294945512749680364989758025465473289113191864893181434209513278629455661773681640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2c2f87b1bfa42f4d
  have hBridge2 : q11EdgeS002G002082P04AtanP4 = N3.frac (29437562268475547084438075368812634725509415200820847517570707356245520703277587890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_071ed7a87588ef34
  have hBridge3 : q11EdgeS002G002082P04AtanDown = N3.frac (48262824025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48262824025 : Int) * (48262824025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2329300182868117200625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanDown) = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P04AtanDown ^ 2) = (q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanDown) := pow_two q11EdgeS002G002082P04AtanDown
  have hBridge10 : (q11EdgeS002G002082P04AtanDown ^ 2) = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29437562268475547084438075368812634725509415200820847517570707356245520703277587890625 : Int) * (2329300182868117200625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (68568919175151678836064294945512749680364989758025465473289113191864893181434209513278629455661773681640625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P04AtanP4 * (q11EdgeS002G002082P04AtanDown ^ 2)) = N3.frac (68568919175151678836064294945512749680364989758025465473289113191864893181434209513278629455661773681640625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68568919175151678836064294945512749680364989758025465473289113191864893181434209513278629455661773681640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (68568919175151678836064294945512749680364989758025465473289113191864893181434209513278629455661773681640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P04AtanP4 * (q11EdgeS002G002082P04AtanDown ^ 2)) = q11EdgeS002G002082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P04AtanDown ^ 2) 4 q11EdgeS002G002082P04AtanP4 q11EdgeS002G002082P04AtanP5 q11EdgeS002G002082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7456ccc23152f340 : q11EdgeS002G002082P04AtanP6 = N3.frac (159717595973749953554664669871217721934407477627561671124560910710563832262335772832187359193060717935774084396421909332275390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G002082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P04AtanP6_exact : (q11EdgeS002G002082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G002082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G002082P04AtanP6 = N3.frac (159717595973749953554664669871217721934407477627561671124560910710563832262335772832187359193060717935774084396421909332275390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7456ccc23152f340
  have hBridge2 : q11EdgeS002G002082P04AtanP5 = N3.frac (68568919175151678836064294945512749680364989758025465473289113191864893181434209513278629455661773681640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2c2f87b1bfa42f4d
  have hBridge3 : q11EdgeS002G002082P04AtanDown = N3.frac (48262824025) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48262824025 : Int) * (48262824025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2329300182868117200625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanDown) = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P04AtanDown ^ 2) = (q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanDown) := pow_two q11EdgeS002G002082P04AtanDown
  have hBridge10 : (q11EdgeS002G002082P04AtanDown ^ 2) = N3.frac (2329300182868117200625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68568919175151678836064294945512749680364989758025465473289113191864893181434209513278629455661773681640625 : Int) * (2329300182868117200625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (159717595973749953554664669871217721934407477627561671124560910710563832262335772832187359193060717935774084396421909332275390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P04AtanP5 * (q11EdgeS002G002082P04AtanDown ^ 2)) = N3.frac (159717595973749953554664669871217721934407477627561671124560910710563832262335772832187359193060717935774084396421909332275390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (159717595973749953554664669871217721934407477627561671124560910710563832262335772832187359193060717935774084396421909332275390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (159717595973749953554664669871217721934407477627561671124560910710563832262335772832187359193060717935774084396421909332275390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P04AtanP5 * (q11EdgeS002G002082P04AtanDown ^ 2)) = q11EdgeS002G002082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P04AtanDown ^ 2) 5 q11EdgeS002G002082P04AtanP5 q11EdgeS002G002082P04AtanP6 q11EdgeS002G002082P04AtanP5_exact hBridge19
def q11EdgeS002G002082P04AtanSeries : QI := ⟨((25425642760592061752288888683079788824573785022645473949085981863933574241844173758455681752583146058125916143081737033422142851550369334570248997243256575 : Rat) / (693 * 2 ^ 507)), ((25425642760856967053700385704983118222745207920884602405700877465250895636825672356554230324491328667179170183760508417435943973412614365316380501359132929 : Rat) / (693 * 2 ^ 507))⟩
def q11EdgeS002G002082P04AtanShifted : QI := ⟨((25425642760592061752288888683079788824573785022645473949085981863933574241844173758455681752583146058125916143081737033422142851550369334570248997243256575 : Rat) / (693 * 2 ^ 507)), ((25425642760856967053700385704983118222745207920884602405700877465250895636825672356554230324491328667179170183760508417435943973412614365316380501359132929 : Rat) / (693 * 2 ^ 507))⟩
def q11EdgeS002G002082P04AtanPositive : QI := ⟨((41072391558388538671456666759848678794847980626877075837539972661678082012708736437523167891816241112542226168313861133445970150165025488597470937206977680086958514370767 : Rat) / (66089630126953125 * 2 ^ 507)), ((41072391558413802009818722655112105217001422322336070248303333703851309465026272599487254980714860179508767648571577922290399393634883703303905143381743023135722959537969 : Rat) / (66089630126953125 * 2 ^ 507))⟩
def q11EdgeS002G002082P04AtanValue : QI := ⟨((815415006179 : Rat) / 549755813888), ((203853751545 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_039ccfc1084cb60c : q11EdgeS002G002082P04AtanSeries.lo = N3.frac (25425642760592061752288888683079788824573785022645473949085981863933574241844173758455681752583146058125916143081737033422142851550369334570248997243256575) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1296f76f1f5ae180 : q11EdgeS002G002082P04AtanSeries.hi = N3.frac (25425642760856967053700385704983118222745207920884602405700877465250895636825672356554230324491328667179170183760508417435943973412614365316380501359132929) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P04AtanSeries_exact : atser q11EdgeS002G002082P04AtanRatio = q11EdgeS002G002082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G002082P04AtanRatio q11EdgeS002G002082P04AtanDown q11EdgeS002G002082P04AtanUp q11EdgeS002G002082P04AtanH0 q11EdgeS002G002082P04AtanP6 q11EdgeS002G002082P04AtanSeries
    q11EdgeS002G002082P04AtanDown_exact q11EdgeS002G002082P04AtanUp_exact q11EdgeS002G002082P04AtanH0_exact q11EdgeS002G002082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P04AtanDown = N3.frac (48262824025) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G002082P04AtanUp = N3.frac (96525648051) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G002082P04AtanH0 = N3.frac (1743088945012171622435022314360242570178996876889287069611102571679734986357856191575883154140367288645957525871085983857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9cb805297e845677
  have hBridge7 : q11EdgeS002G002082P04AtanP6 = N3.frac (159717595973749953554664669871217721934407477627561671124560910710563832262335772832187359193060717935774084396421909332275390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7456ccc23152f340
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (48262824025 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48262824025 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G002082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (48262824025 : Int) * (1743088945012171622435022314360242570178996876889287069611102571679734986357856191575883154140367288645957525871085983857 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (84126395013045340496680223954916617620862639020332251248348568603203998305224989050283536102238496600786228598740607674534381764425 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanH0) = N3.frac (84126395013045340496680223954916617620862639020332251248348568603203998305224989050283536102238496600786228598740607674534381764425) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (48262824025 : Int) * (159717595973749953554664669871217721934407477627561671124560910710563832262335772832187359193060717935774084396421909332275390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (7708422228177142527760704179879300326181690685383133423319607089017679945006729039662234372564155430874425887380008949758112430572509765625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanP6) = N3.frac (7708422228177142527760704179879300326181690685383133423319607089017679945006729039662234372564155430874425887380008949758112430572509765625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7708422228177142527760704179879300326181690685383133423319607089017679945006729039662234372564155430874425887380008949758112430572509765625 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (592955556013626348289284936913792332783206975798702571024585160693667688077440695358633413274165802374955837490769919212162494659423828125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanP6) / (13 : Rat)) = N3.frac (592955556013626348289284936913792332783206975798702571024585160693667688077440695358633413274165802374955837490769919212162494659423828125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : ((84126395013045340496680223954916617620862639020332251248348568603203998305224989050283536102238496600786228598740607674534381764425 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (592955556013626348289284936913792332783206975798702571024585160693667688077440695358633413274165802374955837490769919212162494659423828125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (25425642760592061752288888683079788824573785022645473949085981863933574241844173758455681752583146058125916143081737033422142851550369334570248997243256575 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanH0) - ((q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanP6) / (13 : Rat))) = N3.frac (25425642760592061752288888683079788824573785022645473949085981863933574241844173758455681752583146058125916143081737033422142851550369334570248997243256575) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt37 : ((84126395013045340496680223954916617620862639020332251248348568603203998305224989050283536102238496600786228598740607674534381764425 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (592955556013626348289284936913792332783206975798702571024585160693667688077440695358633413274165802374955837490769919212162494659423828125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (25425642760592883588689523569198517773496347538818711473954438865697014316876895181871357085386913124036714136883828722212905058658397391787846958669037825 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanH0) + ((q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanP6) / (13 : Rat))) = N3.frac (25425642760592883588689523569198517773496347538818711473954438865697014316876895181871357085386913124036714136883828722212905058658397391787846958669037825) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((96525648051 : Int) * 549755813888 - (48262824025 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G002082P04AtanUp - q11EdgeS002G002082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt47 : ((25425642760592883588689523569198517773496347538818711473954438865697014316876895181871357085386913124036714136883828722212905058658397391787846958669037825 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 507 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (25425642760856967053700385704983118222745207920884602405700877465250895636825672356554230324491328667179170183760508417435943973412614365316380501359132929 : Int) * ((693 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanH0) + ((q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G002082P04AtanUp - q11EdgeS002G002082P04AtanDown)) = N3.frac (25425642760856967053700385704983118222745207920884602405700877465250895636825672356554230324491328667179170183760508417435943973412614365316380501359132929) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G002082P04AtanSeries.lo = N3.frac (25425642760592061752288888683079788824573785022645473949085981863933574241844173758455681752583146058125916143081737033422142851550369334570248997243256575) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_039ccfc1084cb60c
  have hBridge52 : q11EdgeS002G002082P04AtanSeries.hi = N3.frac (25425642760856967053700385704983118222745207920884602405700877465250895636825672356554230324491328667179170183760508417435943973412614365316380501359132929) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1296f76f1f5ae180
  have hInt53 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt54 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (25425642760592061752288888683079788824573785022645473949085981863933574241844173758455681752583146058125916143081737033422142851550369334570248997243256575 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (25425642760592061752288888683079788824573785022645473949085981863933574241844173758455681752583146058125916143081737033422142851550369334570248997243256575 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanH0) - ((q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanP6) / (13 : Rat))) = q11EdgeS002G002082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt58 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (25425642760856967053700385704983118222745207920884602405700877465250895636825672356554230324491328667179170183760508417435943973412614365316380501359132929 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (25425642760856967053700385704983118222745207920884602405700877465250895636825672356554230324491328667179170183760508417435943973412614365316380501359132929 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanH0) + ((q11EdgeS002G002082P04AtanDown * q11EdgeS002G002082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G002082P04AtanUp - q11EdgeS002G002082P04AtanDown)) = q11EdgeS002G002082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0775a8aa50e6c89d : q11EdgeS002G002082P04AtanShifted.lo = N3.frac (25425642760592061752288888683079788824573785022645473949085981863933574241844173758455681752583146058125916143081737033422142851550369334570248997243256575) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aa58b8af8c66e601 : q11EdgeS002G002082P04AtanShifted.hi = N3.frac (25425642760856967053700385704983118222745207920884602405700877465250895636825672356554230324491328667179170183760508417435943973412614365316380501359132929) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P04AtanShifted_exact : atanS q11EdgeS002G002082P04AtanReduced = q11EdgeS002G002082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G002082P04AtanReduced q11EdgeS002G002082P04AtanRatio q11EdgeS002G002082P04AtanIndex q11EdgeS002G002082P04AtanSeries q11EdgeS002G002082P04AtanShifted
    q11EdgeS002G002082P04AtanIndex_exact q11EdgeS002G002082P04AtanRatio_exact q11EdgeS002G002082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P04AtanSeries.lo = N3.frac (25425642760592061752288888683079788824573785022645473949085981863933574241844173758455681752583146058125916143081737033422142851550369334570248997243256575) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_039ccfc1084cb60c
  have hBridge5 : q11EdgeS002G002082P04AtanSeries.hi = N3.frac (25425642760856967053700385704983118222745207920884602405700877465250895636825672356554230324491328667179170183760508417435943973412614365316380501359132929) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1296f76f1f5ae180
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt8 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt9 : ((0 : Int) * ((693 * 2 ^ 507 : Nat) : Int) + (25425642760592061752288888683079788824573785022645473949085981863933574241844173758455681752583146058125916143081737033422142851550369334570248997243256575 : Int) * 1) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (25425642760592061752288888683079788824573785022645473949085981863933574241844173758455681752583146058125916143081737033422142851550369334570248997243256575 : Int) * 1 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G002082P04AtanSeries.lo) = N3.frac (25425642760592061752288888683079788824573785022645473949085981863933574241844173758455681752583146058125916143081737033422142851550369334570248997243256575) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : ((0 : Int) * ((693 * 2 ^ 507 : Nat) : Int) + (25425642760856967053700385704983118222745207920884602405700877465250895636825672356554230324491328667179170183760508417435943973412614365316380501359132929 : Int) * 1) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (25425642760856967053700385704983118222745207920884602405700877465250895636825672356554230324491328667179170183760508417435943973412614365316380501359132929 : Int) * 1 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G002082P04AtanSeries.hi) = N3.frac (25425642760856967053700385704983118222745207920884602405700877465250895636825672356554230324491328667179170183760508417435943973412614365316380501359132929) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G002082P04AtanShifted.lo = N3.frac (25425642760592061752288888683079788824573785022645473949085981863933574241844173758455681752583146058125916143081737033422142851550369334570248997243256575) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0775a8aa50e6c89d
  have hBridge17 : q11EdgeS002G002082P04AtanShifted.hi = N3.frac (25425642760856967053700385704983118222745207920884602405700877465250895636825672356554230324491328667179170183760508417435943973412614365316380501359132929) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa58b8af8c66e601
  have hInt18 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : (25425642760592061752288888683079788824573785022645473949085981863933574241844173758455681752583146058125916143081737033422142851550369334570248997243256575 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (25425642760592061752288888683079788824573785022645473949085981863933574241844173758455681752583146058125916143081737033422142851550369334570248997243256575 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G002082P04AtanSeries.lo) = q11EdgeS002G002082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (25425642760856967053700385704983118222745207920884602405700877465250895636825672356554230324491328667179170183760508417435943973412614365316380501359132929 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (25425642760856967053700385704983118222745207920884602405700877465250895636825672356554230324491328667179170183760508417435943973412614365316380501359132929 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G002082P04AtanSeries.hi) = q11EdgeS002G002082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G002082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_676daf4d9ee68dca : q11EdgeS002G002082P04AtanPositive.lo = N3.frac (41072391558388538671456666759848678794847980626877075837539972661678082012708736437523167891816241112542226168313861133445970150165025488597470937206977680086958514370767) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_429de6d1e77a2738 : q11EdgeS002G002082P04AtanPositive.hi = N3.frac (41072391558413802009818722655112105217001422322336070248303333703851309465026272599487254980714860179508767648571577922290399393634883703303905143381743023135722959537969) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G002082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P04AtanPositive_exact : atanP q11EdgeS002G002082P04AtanMagnitude = q11EdgeS002G002082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G002082P04AtanMagnitude q11EdgeS002G002082P04AtanReduced q11EdgeS002G002082P04AtanShifted q11EdgeS002G002082P04AtanPositive
    q11EdgeS002G002082P04AtanReduced_exact q11EdgeS002G002082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P04AtanMagnitude = N3.frac (330557201747117972419) (29019473110000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt7 : (1 : Int) * 29019473110000000000 < (330557201747117972419 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 301537728637117972418 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G002082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G002082P04AtanShifted.lo = N3.frac (25425642760592061752288888683079788824573785022645473949085981863933574241844173758455681752583146058125916143081737033422142851550369334570248997243256575) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0775a8aa50e6c89d
  have hBridge24 : q11EdgeS002G002082P04AtanShifted.hi = N3.frac (25425642760856967053700385704983118222745207920884602405700877465250895636825672356554230324491328667179170183760508417435943973412614365316380501359132929) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa58b8af8c66e601
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((693 * 2 ^ 507 : Nat) : Int) - (25425642760856967053700385704983118222745207920884602405700877465250895636825672356554230324491328667179170183760508417435943973412614365316380501359132929 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (41072391558388538671456666759848678794847980626877075837539972661678082012708736437523167891816241112542226168313861133445970150165025488597470937206977680086958514370767 : Int) * 100000000000000000000 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082P04AtanShifted.hi) = N3.frac (41072391558388538671456666759848678794847980626877075837539972661678082012708736437523167891816241112542226168313861133445970150165025488597470937206977680086958514370767) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt42 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((693 * 2 ^ 507 : Nat) : Int) - (25425642760592061752288888683079788824573785022645473949085981863933574241844173758455681752583146058125916143081737033422142851550369334570248997243256575 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (41072391558413802009818722655112105217001422322336070248303333703851309465026272599487254980714860179508767648571577922290399393634883703303905143381743023135722959537969 : Int) * 200000000000000000000 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082P04AtanShifted.lo) = N3.frac (41072391558413802009818722655112105217001422322336070248303333703851309465026272599487254980714860179508767648571577922290399393634883703303905143381743023135722959537969) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G002082P04AtanPositive.lo = N3.frac (41072391558388538671456666759848678794847980626877075837539972661678082012708736437523167891816241112542226168313861133445970150165025488597470937206977680086958514370767) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_676daf4d9ee68dca
  have hBridge46 : q11EdgeS002G002082P04AtanPositive.hi = N3.frac (41072391558413802009818722655112105217001422322336070248303333703851309465026272599487254980714860179508767648571577922290399393634883703303905143381743023135722959537969) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_429de6d1e77a2738
  have hInt47 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (41072391558388538671456666759848678794847980626877075837539972661678082012708736437523167891816241112542226168313861133445970150165025488597470937206977680086958514370767 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (41072391558388538671456666759848678794847980626877075837539972661678082012708736437523167891816241112542226168313861133445970150165025488597470937206977680086958514370767 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082P04AtanShifted.hi) = q11EdgeS002G002082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (41072391558413802009818722655112105217001422322336070248303333703851309465026272599487254980714860179508767648571577922290399393634883703303905143381743023135722959537969 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (41072391558413802009818722655112105217001422322336070248303333703851309465026272599487254980714860179508767648571577922290399393634883703303905143381743023135722959537969 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082P04AtanShifted.lo) = q11EdgeS002G002082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G002082P04AtanValue_exact : atanI q11EdgeS002G002082P04AtanArgument = q11EdgeS002G002082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G002082P04AtanArgument q11EdgeS002G002082P04AtanMagnitude q11EdgeS002G002082P04AtanPositive q11EdgeS002G002082P04AtanValue
    q11EdgeS002G002082P04AtanMagnitude_exact q11EdgeS002G002082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P04AtanArgument = N3.frac (330557201747117972419) (29019473110000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt7 : (0 : Int) * 29019473110000000000 ≤ (330557201747117972419 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 330557201747117972419 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G002082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082P04AtanPositive.lo = N3.frac (41072391558388538671456666759848678794847980626877075837539972661678082012708736437523167891816241112542226168313861133445970150165025488597470937206977680086958514370767) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_676daf4d9ee68dca
  have hBridge10 : q11EdgeS002G002082P04AtanPositive.hi = N3.frac (41072391558413802009818722655112105217001422322336070248303333703851309465026272599487254980714860179508767648571577922290399393634883703303905143381743023135722959537969) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_429de6d1e77a2738
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1630830012358 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) ≤ (41072391558388538671456666759848678794847980626877075837539972661678082012708736437523167891816241112542226168313861133445970150165025488597470937206977680086958514370767 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8435348671481340927887640670413945334186209580014102169563538970092076009672553572565393172951078436866684743355254926758523847101417679711690738748737364784712559624192 rfl
  have hInt13 : (41072391558388538671456666759848678794847980626877075837539972661678082012708736437523167891816241112542226168313861133445970150165025488597470937206977680086958514370767 : Int) * 1099511627776 < ((1630830012358 : Int)+1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19255809669241636561359679396743357064326155384681257927017526924568821462354295384149770083663320744109444066464070380973257876364141126269225638441662635215287440375807 rfl
  have hBridge14 : (rdn q11EdgeS002G002082P04AtanPositive.lo) = N3.frac (1630830012358) 1099511627776 := root129_rdn_cert (1630830012358 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1630830012360 : Int)-1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) < (41072391558413802009818722655112105217001422322336070248303333703851309465026272599487254980714860179508767648571577922290399393634883703303905143381743023135722959537969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8521524616278306473627274344395068750502056653827816293651573740574787608522676984596099275269052743077310421078005136226766167432634885593407031936379016168480067026943 rfl
  have hInt17 : (41072391558413802009818722655112105217001422322336070248303333703851309465026272599487254980714860179508767648571577922290399393634883703303905143381743023135722959537969 : Int) * 1099511627776 ≤ (1630830012360 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19169633724444671015620045722762233648010308310867543802929492154086109863504171972119063981345346437898818388741320171505015556032923920387509345254020983831519932973056 rfl
  have hBridge18 : (rup q11EdgeS002G002082P04AtanPositive.hi) = N3.frac (1630830012360) 1099511627776 := root129_rup_cert (1630830012360 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G002082P04AtanValue.lo = N3.frac (815415006179) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G002082P04AtanValue.hi = N3.frac (203853751545) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1630830012358 : Int) * 549755813888 = (815415006179 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G002082P04AtanPositive.lo) = q11EdgeS002G002082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1630830012360 : Int) * 137438953472 = (203853751545 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G002082P04AtanPositive.hi) = q11EdgeS002G002082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G002082P04 : EV := ⟨⟨((-332579777713 : Rat) / 549755813888), ((-83144944249 : Rat) / 137438953472)⟩, ⟨((1104557215337 : Rat) / 2199023255552), ((552278608539 : Rat) / 1099511627776)⟩, ⟨((815415006179 : Rat) / 549755813888), ((203853751545 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G002082P04AtU_exact : edge q11EdgeS002G002082P04U q11EdgeS002G002082Y = q11EdgeS002G002082P04 := by
  refine q11Edge082_exact q11EdgeS002G002082P04U q11EdgeS002G002082Y q11EdgeS002G002082P04LogArgument q11EdgeS002G002082P04AtanArgument q11EdgeS002G002082P04LogValue q11EdgeS002G002082P04AtanValue q11EdgeS002G002082P04
    q11EdgeS002G002082P04LogArgument_exact q11EdgeS002G002082P04AtanArgument_exact q11EdgeS002G002082P04LogValue_exact q11EdgeS002G002082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P04U = N3.frac (330557201747117972419) (200802930740815405000) := rfl
  have hBridge5 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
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
  have hInt17 : 0 < (200802930740815405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200802930740815404999 rfl
  have hInt18 : (0 : Int) * 200802930740815405000 ≤ (330557201747117972419 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 330557201747117972419 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G002082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40160586148163081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40160586148163080 rfl
  have hInt22 : (0 : Int) * 40160586148163081 ≤ (5803894622000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5803894622000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G002082P04LogValue.lo = N3.frac (1104557215337) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G002082P04LogValue.hi = N3.frac (552278608539) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1104557215337 : Int) * (2199023255552 : Int) = (1104557215337 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P04LogValue.lo) = N3.frac (1104557215337) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (552278608539 : Int) * (1099511627776 : Int) = (552278608539 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P04LogValue.hi) = N3.frac (552278608539) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G002082P04AtanValue.lo = N3.frac (815415006179) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G002082P04AtanValue.hi = N3.frac (203853751545) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1104557215337 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1094466040215 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1094466040215) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (88314062896410134205234675712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (330557201747117972419 : Int) * (-1094466040215 : Int) * (88314062896410134205234675712000 : Int) = (-72356726332143817412376502966017 : Int) * 200802930740815405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P04LogValue.lo) - (1 : Rat))) = N3.frac (-72356726332143817412376502966017) (88314062896410134205234675712000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (172488404094551043369598976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5803894622000000 : Int) * (815415006179 : Int) * (172488404094551043369598976 : Int) = (36973302883284334916703125 : Int) * 40160586148163081 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G002082Y * q11EdgeS002G002082P04AtanValue.lo) = N3.frac (36973302883284334916703125) (172488404094551043369598976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (88314062896410134205234675712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (172488404094551043369598976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (88314062896410134205234675712000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-72356726332143817412376502966017 : Int) * 172488404094551043369598976 + (36973302883284334916703125 : Int) * 88314062896410134205234675712000) * (88314062896410134205234675712000 : Int) = (-53426395255902237935024502966017 : Int) * 88314062896410134205234675712000 * 172488404094551043369598976 := rfl
  have hBridge57 : ((q11EdgeS002G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P04AtanValue.lo)) = N3.frac (-53426395255902237935024502966017) (88314062896410134205234675712000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((552278608539 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-547233019237 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P04LogValue.hi) - (1 : Rat)) = N3.frac (-547233019237) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (220785157241025335513086689280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (330557201747117972419 : Int) * (-547233019237 : Int) * (220785157241025335513086689280000 : Int) = (-180891815542609499410075062424303 : Int) * 200802930740815405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P04LogValue.hi) - (1 : Rat))) = N3.frac (-180891815542609499410075062424303) (220785157241025335513086689280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (43122101023637760842399744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5803894622000000 : Int) * (203853751545 : Int) * (43122101023637760842399744 : Int) = (9243325720832419460859375 : Int) * 40160586148163081 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G002082Y * q11EdgeS002G002082P04AtanValue.hi) = N3.frac (9243325720832419460859375) (43122101023637760842399744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (220785157241025335513086689280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (43122101023637760842399744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (220785157241025335513086689280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-180891815542609499410075062424303 : Int) * 43122101023637760842399744 + (9243325720832419460859375 : Int) * 220785157241025335513086689280000) * (220785157241025335513086689280000 : Int) = (-133565987851947511770475062424303 : Int) * 220785157241025335513086689280000 * 43122101023637760842399744 := rfl
  have hBridge77 : ((q11EdgeS002G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P04AtanValue.hi)) = N3.frac (-133565987851947511770475062424303) (220785157241025335513086689280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (88314062896410134205234675712000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-665159555426 : Int) * 88314062896410134205234675712000 ≤ (-53426395255902237935024502966017 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18933055854844559982508332023808 rfl
  have hInt80 : (-53426395255902237935024502966017 : Int) * 1099511627776 < ((-665159555426 : Int)+1) * 88314062896410134205234675712000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69381007041565574222726343688191 rfl
  have hBridge81 : (rdn ((q11EdgeS002G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P04AtanValue.lo))) = N3.frac (-665159555426) 1099511627776 := root129_rdn_cert (-665159555426 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (220785157241025335513086689280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-665159553992 : Int)-1) * 220785157241025335513086689280000 < (-133565987851947511770475062424303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110536213429970473269169982799871 rfl
  have hInt84 : (-133565987851947511770475062424303 : Int) * 1099511627776 ≤ (-665159553992 : Int) * 220785157241025335513086689280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110248943811054862243916706480128 rfl
  have hBridge85 : (rup ((q11EdgeS002G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P04AtanValue.hi))) = N3.frac (-665159553992) 1099511627776 := root129_rup_cert (-665159553992 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G002082P04.g.lo = N3.frac (-332579777713) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-665159555426 : Int) * 549755813888 = (-332579777713 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P04AtanValue.lo))) = q11EdgeS002G002082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G002082P04.g.hi = N3.frac (-83144944249) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-665159553992 : Int) * 137438953472 = (-83144944249 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P04AtanValue.hi))) = q11EdgeS002G002082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G002082P04.l.lo = N3.frac (1104557215337) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1104557215337 : Int) * 2199023255552 = (1104557215337 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P04LogValue.lo) = q11EdgeS002G002082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G002082P04.l.hi = N3.frac (552278608539) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (552278608539 : Int) * 1099511627776 = (552278608539 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P04LogValue.hi) = q11EdgeS002G002082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G002082P04.a.lo = N3.frac (815415006179) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (815415006179 : Int) * 549755813888 = (815415006179 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G002082P04AtanValue.lo = q11EdgeS002G002082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G002082P04.a.hi = N3.frac (203853751545) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (203853751545 : Int) * 137438953472 = (203853751545 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G002082P04AtanValue.hi = q11EdgeS002G002082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G002082P04_exact : edge (q11EdgeS002G002082X - pinnedEdge 4) q11EdgeS002G002082Y = q11EdgeS002G002082P04 := by
  rw [q11EdgeS002G002082P04U_exact]
  exact q11EdgeS002G002082P04AtU_exact

end Li2Lean.P0.Q11Data
end
