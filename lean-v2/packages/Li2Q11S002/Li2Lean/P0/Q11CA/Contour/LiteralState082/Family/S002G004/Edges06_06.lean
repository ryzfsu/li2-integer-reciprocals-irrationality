/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G004.Coordinates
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
def q11EdgeS002G004082P06U : Rat := ((280311021892202767761 : Rat) / 200842443147102445000)
def q11EdgeS002G004082P06LogArgument : Rat := ((79457840215794965701149366762388900953121 : Rat) / 40337686969297077871785399324978025000000)
def q11EdgeS002G004082P06AtanArgument : Rat := ((280311021892202767761 : Rat) / 29724925930000000000)
theorem q11EdgeS002G004082P06U_exact : q11EdgeS002G004082X - pinnedEdge 6 = q11EdgeS002G004082P06U := by
  have hBridge1 : q11EdgeS002G004082X = N3.frac (481153465039305212761) (200842443147102445000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481153465039305212761 : Int) * 32 - (32 : Int) * 200842443147102445000) * (200842443147102445000 : Int) = (280311021892202767761 : Int) * 200842443147102445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G004082X - pinnedEdge 6) = N3.frac (280311021892202767761) (200842443147102445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G004082P06U = N3.frac (280311021892202767761) (200842443147102445000) := rfl
  have hInt9 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (280311021892202767761 : Int) * 200842443147102445000 = (280311021892202767761 : Int) * 200842443147102445000 := rfl
  have hBridge12 : (q11EdgeS002G004082X - pinnedEdge 6) = q11EdgeS002G004082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G004082P06LogArgument_exact : q11EdgeS002G004082P06U ^ 2 + q11EdgeS002G004082Y ^ 2 = q11EdgeS002G004082P06LogArgument := by
  have hBridge1 : q11EdgeS002G004082P06U = N3.frac (280311021892202767761) (200842443147102445000) := rfl
  have hInt2 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (280311021892202767761 : Int) * (280311021892202767761 : Int) * (40337686969297077871785399324978025000000 : Int) = (78574268994250979336249366762388900953121 : Int) * 200842443147102445000 * 200842443147102445000 := rfl
  have hBridge6 : (q11EdgeS002G004082P06U * q11EdgeS002G004082P06U) = N3.frac (78574268994250979336249366762388900953121) (40337686969297077871785399324978025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P06U ^ 2) = (q11EdgeS002G004082P06U * q11EdgeS002G004082P06U) := pow_two q11EdgeS002G004082P06U
  have hBridge8 : (q11EdgeS002G004082P06U ^ 2) = N3.frac (78574268994250979336249366762388900953121) (40337686969297077871785399324978025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082Y = N3.frac (5944985186000000) (40168488629420489) := rfl
  have hInt10 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1613507478771883114871415972999121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5944985186000000 : Int) * (5944985186000000 : Int) * (1613507478771883114871415972999121 : Int) = (35342848861759454596000000000000 : Int) * 40168488629420489 * 40168488629420489 := rfl
  have hBridge14 : (q11EdgeS002G004082Y * q11EdgeS002G004082Y) = N3.frac (35342848861759454596000000000000) (1613507478771883114871415972999121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G004082Y ^ 2) = (q11EdgeS002G004082Y * q11EdgeS002G004082Y) := pow_two q11EdgeS002G004082Y
  have hBridge16 : (q11EdgeS002G004082Y ^ 2) = N3.frac (35342848861759454596000000000000) (1613507478771883114871415972999121) := hBridge15.trans hBridge14
  have hInt17 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1613507478771883114871415972999121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((78574268994250979336249366762388900953121 : Int) * 1613507478771883114871415972999121 + (35342848861759454596000000000000 : Int) * 40337686969297077871785399324978025000000) * (40337686969297077871785399324978025000000 : Int) = (79457840215794965701149366762388900953121 : Int) * 40337686969297077871785399324978025000000 * 1613507478771883114871415972999121 := rfl
  have hBridge21 : ((q11EdgeS002G004082P06U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = N3.frac (79457840215794965701149366762388900953121) (40337686969297077871785399324978025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G004082P06LogArgument = N3.frac (79457840215794965701149366762388900953121) (40337686969297077871785399324978025000000) := rfl
  have hInt23 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79457840215794965701149366762388900953121 : Int) * 40337686969297077871785399324978025000000 = (79457840215794965701149366762388900953121 : Int) * 40337686969297077871785399324978025000000 := rfl
  have hBridge26 : ((q11EdgeS002G004082P06U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = q11EdgeS002G004082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G004082P06AtanArgument_exact : q11EdgeS002G004082P06U / q11EdgeS002G004082Y = q11EdgeS002G004082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G004082P06U = N3.frac (280311021892202767761) (200842443147102445000) := rfl
  have hBridge2 : q11EdgeS002G004082Y = N3.frac (5944985186000000) (40168488629420489) := rfl
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5944985186000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (280311021892202767761 : Int) * 40168488629420489 * (29724925930000000000 : Int) = (280311021892202767761 : Int) * 200842443147102445000 * (5944985186000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G004082P06U / q11EdgeS002G004082Y) = N3.frac (280311021892202767761) (29724925930000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G004082P06AtanArgument = N3.frac (280311021892202767761) (29724925930000000000) := rfl
  have hInt10 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (280311021892202767761 : Int) * 29724925930000000000 = (280311021892202767761 : Int) * 29724925930000000000 := rfl
  have hBridge13 : (q11EdgeS002G004082P06U / q11EdgeS002G004082Y) = q11EdgeS002G004082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G004082P06LogK : Int := 1
def q11EdgeS002G004082P06LogDown : Rat := ((1082918057519 : Rat) / 1099511627776)
def q11EdgeS002G004082P06LogUp : Rat := ((67682378595 : Rat) / 68719476736)
def q11EdgeS002G004082P06LogY : Rat := ((-16593570257 : Rat) / 2182429685295)
theorem q11EdgeS002G004082P06LogK_exact : logRed q11EdgeS002G004082P06LogArgument = q11EdgeS002G004082P06LogK := by
  have hBridge1 : q11EdgeS002G004082P06LogArgument = N3.frac (79457840215794965701149366762388900953121) (40337686969297077871785399324978025000000) := rfl
  have hInt2 : (40337686969297077871785399324978025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5849434952715430951388967541563614613281 : Int) * 79457840215794965701149366762388900953121 + (-11522313319038783300345920441852075292109 : Int) * 40337686969297077871785399324978025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G004082P06LogArgument.num = (79457840215794965701149366762388900953121 : Int) ∧ q11EdgeS002G004082P06LogArgument.den = (40337686969297077871785399324978025000000 : Nat) := N3.canonical hInt2 (5849434952715430951388967541563614613281) (-11522313319038783300345920441852075292109) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 79457840215794965701149366762388900953121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (79457840215794965701149366762388900953121 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 79457840215794965701149366762388900953121 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40337686969297077871785399324978025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40337686969297077871785399324978025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40337686969297077871785399324978025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (80675373938594155743570798649956050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79457840215794965701149366762388900953121 : Int) * 1 * (80675373938594155743570798649956050000000 : Int) = (79457840215794965701149366762388900953121 : Int) * 40337686969297077871785399324978025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G004082P06LogArgument / pow2z (1 : Int)) = N3.frac (79457840215794965701149366762388900953121) (80675373938594155743570798649956050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (80675373938594155743570798649956050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80675373938594155743570798649956049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (79457840215794965701149366762388900953121 : Int) * 3 ≤ (4 : Int) * 80675373938594155743570798649956050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84327975106991725870835094312657497140637 rfl
  have hBridge42 : (q11EdgeS002G004082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (80675373938594155743570798649956050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80675373938594155743570798649956049999999 rfl
  have hInt45 : (2 : Int) * 80675373938594155743570798649956050000000 ≤ (79457840215794965701149366762388900953121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77022772770196585616306502987254602859363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G004082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G004082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G004082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 79457840215794965701149366762388900953121 : Int) - (Nat.log2 40337686969297077871785399324978025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G004082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G004082P06LogDown_exact : rdn (q11EdgeS002G004082P06LogArgument / pow2z q11EdgeS002G004082P06LogK) = q11EdgeS002G004082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G004082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G004082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P06LogArgument = N3.frac (79457840215794965701149366762388900953121) (40337686969297077871785399324978025000000) := rfl
  have hInt10 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80675373938594155743570798649956050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79457840215794965701149366762388900953121 : Int) * 1 * (80675373938594155743570798649956050000000 : Int) = (79457840215794965701149366762388900953121 : Int) * 40337686969297077871785399324978025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P06LogArgument / pow2z q11EdgeS002G004082P06LogK) = N3.frac (79457840215794965701149366762388900953121) (80675373938594155743570798649956050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80675373938594155743570798649956050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1082918057519 : Int) * 80675373938594155743570798649956050000000 ≤ (79457840215794965701149366762388900953121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32698320423383056163978200599668627488896 rfl
  have hInt18 : (79457840215794965701149366762388900953121 : Int) * 1099511627776 < ((1082918057519 : Int)+1) * 80675373938594155743570798649956050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47977053515211099579592598050287422511103 rfl
  have hBridge19 : (rdn (q11EdgeS002G004082P06LogArgument / pow2z q11EdgeS002G004082P06LogK)) = N3.frac (1082918057519) 1099511627776 := root129_rdn_cert (1082918057519 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082P06LogDown = N3.frac (1082918057519) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1082918057519 : Int) * 1099511627776 = (1082918057519 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G004082P06LogArgument / pow2z q11EdgeS002G004082P06LogK)) = q11EdgeS002G004082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082P06LogUp_exact : rup (q11EdgeS002G004082P06LogArgument / pow2z q11EdgeS002G004082P06LogK) = q11EdgeS002G004082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G004082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G004082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P06LogArgument = N3.frac (79457840215794965701149366762388900953121) (40337686969297077871785399324978025000000) := rfl
  have hInt10 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80675373938594155743570798649956050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79457840215794965701149366762388900953121 : Int) * 1 * (80675373938594155743570798649956050000000 : Int) = (79457840215794965701149366762388900953121 : Int) * 40337686969297077871785399324978025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P06LogArgument / pow2z q11EdgeS002G004082P06LogK) = N3.frac (79457840215794965701149366762388900953121) (80675373938594155743570798649956050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80675373938594155743570798649956050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1082918057520 : Int)-1) * 80675373938594155743570798649956050000000 < (79457840215794965701149366762388900953121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32698320423383056163978200599668627488895 rfl
  have hInt18 : (79457840215794965701149366762388900953121 : Int) * 1099511627776 ≤ (1082918057520 : Int) * 80675373938594155743570798649956050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47977053515211099579592598050287422511104 rfl
  have hBridge19 : (rup (q11EdgeS002G004082P06LogArgument / pow2z q11EdgeS002G004082P06LogK)) = N3.frac (1082918057520) 1099511627776 := root129_rup_cert (1082918057520 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082P06LogUp = N3.frac (67682378595) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1082918057520 : Int) * 68719476736 = (67682378595 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G004082P06LogArgument / pow2z q11EdgeS002G004082P06LogK)) = q11EdgeS002G004082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082P06LogY_exact : logCoordinate q11EdgeS002G004082P06LogDown = q11EdgeS002G004082P06LogY := by
  have hBridge1 : q11EdgeS002G004082P06LogDown = N3.frac (1082918057519) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1082918057519 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-16593570257 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G004082P06LogDown - (1 : Rat)) = N3.frac (-16593570257) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1082918057519 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2182429685295 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G004082P06LogDown + (1 : Rat)) = N3.frac (2182429685295) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-16593570257 : Int) * 1099511627776 * (2182429685295 : Int) = (-16593570257 : Int) * 1099511627776 * (2182429685295 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G004082P06LogDown - (1 : Rat)) / (q11EdgeS002G004082P06LogDown + (1 : Rat))) = N3.frac (-16593570257) (2182429685295) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G004082P06LogDown = ((q11EdgeS002G004082P06LogDown - (1 : Rat)) / (q11EdgeS002G004082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G004082P06LogDown = N3.frac (-16593570257) (2182429685295) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G004082P06LogY = N3.frac (-16593570257) (2182429685295) := rfl
  have hInt23 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-16593570257 : Int) * 2182429685295 = (-16593570257 : Int) * 2182429685295 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G004082P06LogDown = q11EdgeS002G004082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G004082P06LogH0 : Rat := ((17159673163484436655509595622854903177265467950730305044978093583093014235216742647464247319830503800719794158392126942687188 : Rat) / 17159342494388087989381007318828844405419634403486905165399433929985940103693018115765900365167917610666721826547849677734375)
def q11EdgeS002G004082P06LogH1 : Rat := ((1200919596333847782043600165723577041455407892975886702821302027228139426377160425242902483787801037 : Rat) / 3602633823981701011895403283216504343518464143099681065319761416618856536162898029758519452440234375)
def q11EdgeS002G004082P06LogH2 : Rat := ((151282095244714049879524951005295146577792618893136965504471603784113699488 : Rat) / 756379242033414020494628711290259208856900693143392866932451479712210734375)
def q11EdgeS002G004082P06LogH3 : Rat := ((22687182714336144281957168245310041000854855911237 : Rat) / 158803138406871251239769606747631805766853915954375)
def q11EdgeS002G004082P06LogH4 : Rat := ((529247179424141677646684 : Rat) / 4762999331256832739237025)
def q11EdgeS002G004082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082P06LogP1 : Rat := ((275346573873995046049 : Rat) / 4762999331256832739237025)
def q11EdgeS002G004082P06LogP2 : Rat := ((75815735744147411261006020672193630510401 : Rat) / 22686162629553035891395658106804543680979130850625)
def q11EdgeS002G004082P06LogP3 : Rat := ((20875603082887171950484548311762770748927274237555413368455649 : Rat) / 108054177433344860070661244470037029836700099020484695276064497101744390625)
def q11EdgeS002G004082P06LogP4 : Rat := ((5748025786426391419956266279831938464303836416614594233206944126793502151769180801 : Rat) / 514661974854528715985057611888072049074066306157097295045680202374122362308985432822645636062890625)
def q11EdgeS002G004082P06LogP5 : Rat := ((1582699206831882856140135138260758716900765166157594635565530300652221273201226828422230733989001705249 : Rat) / 2451334642055441141340143902689834915059947771926700737914204847140848586241859730823700052166845372952388832363978525390625)
def q11EdgeS002G004082P06LogP6 : Rat := ((435790804074248397732385450330552145639797666126631666785394745114419820689297493007363881169328011599488876515639280011201 : Rat) / 11675705260796773612018692983672279026639100439809553051925530000721571699344648567191457614690580024963614790391185929867005801276202273652587890625)
theorem q11EdgeS002G004082P06LogH6_exact : hsum (q11EdgeS002G004082P06LogY ^ 2) 6 0 = q11EdgeS002G004082P06LogH6 := by
  have hBridge1 : q11EdgeS002G004082P06LogY = N3.frac (-16593570257) (2182429685295) := rfl
  have hInt2 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16593570257 : Int) * (-16593570257 : Int) * (4762999331256832739237025 : Int) = (275346573873995046049 : Int) * 2182429685295 * 2182429685295 := rfl
  have hBridge6 : (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogY) = N3.frac (275346573873995046049) (4762999331256832739237025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P06LogY ^ 2) = (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogY) := pow_two q11EdgeS002G004082P06LogY
  have hBridge8 : (q11EdgeS002G004082P06LogY ^ 2) = N3.frac (275346573873995046049) (4762999331256832739237025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G004082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G004082P06LogH5_exact : hsum (q11EdgeS002G004082P06LogY ^ 2) 5 1 = q11EdgeS002G004082P06LogH5 := by
  have hBridge1 : q11EdgeS002G004082P06LogY = N3.frac (-16593570257) (2182429685295) := rfl
  have hInt2 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16593570257 : Int) * (-16593570257 : Int) * (4762999331256832739237025 : Int) = (275346573873995046049 : Int) * 2182429685295 * 2182429685295 := rfl
  have hBridge6 : (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogY) = N3.frac (275346573873995046049) (4762999331256832739237025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P06LogY ^ 2) = (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogY) := pow_two q11EdgeS002G004082P06LogY
  have hBridge8 : (q11EdgeS002G004082P06LogY ^ 2) = N3.frac (275346573873995046049) (4762999331256832739237025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (275346573873995046049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4762999331256832739237025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G004082P06LogY ^ 2) * q11EdgeS002G004082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082P06LogY ^ 2) * q11EdgeS002G004082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082P06LogY ^ 2) * q11EdgeS002G004082P06LogH6)) = q11EdgeS002G004082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P06LogY ^ 2) 5 0 q11EdgeS002G004082P06LogH6 q11EdgeS002G004082P06LogH5 q11EdgeS002G004082P06LogH6_exact hBridge32
theorem q11EdgeS002G004082P06LogH4_exact : hsum (q11EdgeS002G004082P06LogY ^ 2) 4 2 = q11EdgeS002G004082P06LogH4 := by
  have hBridge1 : q11EdgeS002G004082P06LogY = N3.frac (-16593570257) (2182429685295) := rfl
  have hInt2 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16593570257 : Int) * (-16593570257 : Int) * (4762999331256832739237025 : Int) = (275346573873995046049 : Int) * 2182429685295 * 2182429685295 := rfl
  have hBridge6 : (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogY) = N3.frac (275346573873995046049) (4762999331256832739237025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P06LogY ^ 2) = (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogY) := pow_two q11EdgeS002G004082P06LogY
  have hBridge8 : (q11EdgeS002G004082P06LogY ^ 2) = N3.frac (275346573873995046049) (4762999331256832739237025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P06LogH4 = N3.frac (529247179424141677646684) (4762999331256832739237025) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (275346573873995046049 : Int) * (1 : Int) * (4762999331256832739237025 : Int) = (25031506715817731459 : Int) * 4762999331256832739237025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G004082P06LogY ^ 2) * q11EdgeS002G004082P06LogH5) = N3.frac (25031506715817731459) (4762999331256832739237025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4762999331256832739237025 + (25031506715817731459 : Int) * 9) * (4762999331256832739237025 : Int) = (529247179424141677646684 : Int) * 9 * 4762999331256832739237025 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082P06LogY ^ 2) * q11EdgeS002G004082P06LogH5)) = N3.frac (529247179424141677646684) (4762999331256832739237025) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (529247179424141677646684 : Int) * 4762999331256832739237025 = (529247179424141677646684 : Int) * 4762999331256832739237025 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082P06LogY ^ 2) * q11EdgeS002G004082P06LogH5)) = q11EdgeS002G004082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P06LogY ^ 2) 4 1 q11EdgeS002G004082P06LogH5 q11EdgeS002G004082P06LogH4 q11EdgeS002G004082P06LogH5_exact hBridge32
theorem q11EdgeS002G004082P06LogH3_exact : hsum (q11EdgeS002G004082P06LogY ^ 2) 3 3 = q11EdgeS002G004082P06LogH3 := by
  have hBridge1 : q11EdgeS002G004082P06LogY = N3.frac (-16593570257) (2182429685295) := rfl
  have hInt2 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16593570257 : Int) * (-16593570257 : Int) * (4762999331256832739237025 : Int) = (275346573873995046049 : Int) * 2182429685295 * 2182429685295 := rfl
  have hBridge6 : (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogY) = N3.frac (275346573873995046049) (4762999331256832739237025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P06LogY ^ 2) = (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogY) := pow_two q11EdgeS002G004082P06LogY
  have hBridge8 : (q11EdgeS002G004082P06LogY ^ 2) = N3.frac (275346573873995046049) (4762999331256832739237025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P06LogH3 = N3.frac (22687182714336144281957168245310041000854855911237) (158803138406871251239769606747631805766853915954375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P06LogH4 = N3.frac (529247179424141677646684) (4762999331256832739237025) := rfl
  have hInt19 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22686162629553035891395658106804543680979130850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (275346573873995046049 : Int) * (529247179424141677646684 : Int) * (22686162629553035891395658106804543680979130850625 : Int) = (145726397586912937358591215071045696532151516 : Int) * 4762999331256832739237025 * 4762999331256832739237025 := rfl
  have hBridge23 : ((q11EdgeS002G004082P06LogY ^ 2) * q11EdgeS002G004082P06LogH4) = N3.frac (145726397586912937358591215071045696532151516) (22686162629553035891395658106804543680979130850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22686162629553035891395658106804543680979130850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (158803138406871251239769606747631805766853915954375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22686162629553035891395658106804543680979130850625 + (145726397586912937358591215071045696532151516 : Int) * 7) * (158803138406871251239769606747631805766853915954375 : Int) = (22687182714336144281957168245310041000854855911237 : Int) * 7 * 22686162629553035891395658106804543680979130850625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082P06LogY ^ 2) * q11EdgeS002G004082P06LogH4)) = N3.frac (22687182714336144281957168245310041000854855911237) (158803138406871251239769606747631805766853915954375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (158803138406871251239769606747631805766853915954375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (158803138406871251239769606747631805766853915954375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22687182714336144281957168245310041000854855911237 : Int) * 158803138406871251239769606747631805766853915954375 = (22687182714336144281957168245310041000854855911237 : Int) * 158803138406871251239769606747631805766853915954375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082P06LogY ^ 2) * q11EdgeS002G004082P06LogH4)) = q11EdgeS002G004082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P06LogY ^ 2) 3 2 q11EdgeS002G004082P06LogH4 q11EdgeS002G004082P06LogH3 q11EdgeS002G004082P06LogH4_exact hBridge32
theorem q11EdgeS002G004082P06LogH2_exact : hsum (q11EdgeS002G004082P06LogY ^ 2) 2 4 = q11EdgeS002G004082P06LogH2 := by
  have hBridge1 : q11EdgeS002G004082P06LogY = N3.frac (-16593570257) (2182429685295) := rfl
  have hInt2 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16593570257 : Int) * (-16593570257 : Int) * (4762999331256832739237025 : Int) = (275346573873995046049 : Int) * 2182429685295 * 2182429685295 := rfl
  have hBridge6 : (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogY) = N3.frac (275346573873995046049) (4762999331256832739237025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P06LogY ^ 2) = (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogY) := pow_two q11EdgeS002G004082P06LogY
  have hBridge8 : (q11EdgeS002G004082P06LogY ^ 2) = N3.frac (275346573873995046049) (4762999331256832739237025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P06LogH2 = N3.frac (151282095244714049879524951005295146577792618893136965504471603784113699488) (756379242033414020494628711290259208856900693143392866932451479712210734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P06LogH3 = N3.frac (22687182714336144281957168245310041000854855911237) (158803138406871251239769606747631805766853915954375) := rfl
  have hInt19 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (158803138406871251239769606747631805766853915954375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (756379242033414020494628711290259208856900693143392866932451479712210734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (275346573873995046049 : Int) * (22687182714336144281957168245310041000854855911237 : Int) * (756379242033414020494628711290259208856900693143392866932451479712210734375 : Int) = (6246838031245780599208747243304806412480264458392117981307841671552613 : Int) * 4762999331256832739237025 * 158803138406871251239769606747631805766853915954375 := rfl
  have hBridge23 : ((q11EdgeS002G004082P06LogY ^ 2) * q11EdgeS002G004082P06LogH3) = N3.frac (6246838031245780599208747243304806412480264458392117981307841671552613) (756379242033414020494628711290259208856900693143392866932451479712210734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (756379242033414020494628711290259208856900693143392866932451479712210734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (756379242033414020494628711290259208856900693143392866932451479712210734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 756379242033414020494628711290259208856900693143392866932451479712210734375 + (6246838031245780599208747243304806412480264458392117981307841671552613 : Int) * 5) * (756379242033414020494628711290259208856900693143392866932451479712210734375 : Int) = (151282095244714049879524951005295146577792618893136965504471603784113699488 : Int) * 5 * 756379242033414020494628711290259208856900693143392866932451479712210734375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082P06LogY ^ 2) * q11EdgeS002G004082P06LogH3)) = N3.frac (151282095244714049879524951005295146577792618893136965504471603784113699488) (756379242033414020494628711290259208856900693143392866932451479712210734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (756379242033414020494628711290259208856900693143392866932451479712210734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (756379242033414020494628711290259208856900693143392866932451479712210734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151282095244714049879524951005295146577792618893136965504471603784113699488 : Int) * 756379242033414020494628711290259208856900693143392866932451479712210734375 = (151282095244714049879524951005295146577792618893136965504471603784113699488 : Int) * 756379242033414020494628711290259208856900693143392866932451479712210734375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082P06LogY ^ 2) * q11EdgeS002G004082P06LogH3)) = q11EdgeS002G004082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P06LogY ^ 2) 2 3 q11EdgeS002G004082P06LogH3 q11EdgeS002G004082P06LogH2 q11EdgeS002G004082P06LogH3_exact hBridge32
theorem q11EdgeS002G004082P06LogH1_exact : hsum (q11EdgeS002G004082P06LogY ^ 2) 1 5 = q11EdgeS002G004082P06LogH1 := by
  have hBridge1 : q11EdgeS002G004082P06LogY = N3.frac (-16593570257) (2182429685295) := rfl
  have hInt2 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16593570257 : Int) * (-16593570257 : Int) * (4762999331256832739237025 : Int) = (275346573873995046049 : Int) * 2182429685295 * 2182429685295 := rfl
  have hBridge6 : (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogY) = N3.frac (275346573873995046049) (4762999331256832739237025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P06LogY ^ 2) = (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogY) := pow_two q11EdgeS002G004082P06LogY
  have hBridge8 : (q11EdgeS002G004082P06LogY ^ 2) = N3.frac (275346573873995046049) (4762999331256832739237025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P06LogH1 = N3.frac (1200919596333847782043600165723577041455407892975886702821302027228139426377160425242902483787801037) (3602633823981701011895403283216504343518464143099681065319761416618856536162898029758519452440234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P06LogH2 = N3.frac (151282095244714049879524951005295146577792618893136965504471603784113699488) (756379242033414020494628711290259208856900693143392866932451479712210734375) := rfl
  have hInt19 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (756379242033414020494628711290259208856900693143392866932451479712210734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3602633823981701011895403283216504343518464143099681065319761416618856536162898029758519452440234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (275346573873995046049 : Int) * (151282095244714049879524951005295146577792618893136965504471603784113699488 : Int) * (3602633823981701011895403283216504343518464143099681065319761416618856536162898029758519452440234375 : Int) = (41655006614111411799071318075593615919845275993014381381555021853914322861081990062666307722912 : Int) * 4762999331256832739237025 * 756379242033414020494628711290259208856900693143392866932451479712210734375 := rfl
  have hBridge23 : ((q11EdgeS002G004082P06LogY ^ 2) * q11EdgeS002G004082P06LogH2) = N3.frac (41655006614111411799071318075593615919845275993014381381555021853914322861081990062666307722912) (3602633823981701011895403283216504343518464143099681065319761416618856536162898029758519452440234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3602633823981701011895403283216504343518464143099681065319761416618856536162898029758519452440234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3602633823981701011895403283216504343518464143099681065319761416618856536162898029758519452440234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3602633823981701011895403283216504343518464143099681065319761416618856536162898029758519452440234375 + (41655006614111411799071318075593615919845275993014381381555021853914322861081990062666307722912 : Int) * 3) * (3602633823981701011895403283216504343518464143099681065319761416618856536162898029758519452440234375 : Int) = (1200919596333847782043600165723577041455407892975886702821302027228139426377160425242902483787801037 : Int) * 3 * 3602633823981701011895403283216504343518464143099681065319761416618856536162898029758519452440234375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082P06LogY ^ 2) * q11EdgeS002G004082P06LogH2)) = N3.frac (1200919596333847782043600165723577041455407892975886702821302027228139426377160425242902483787801037) (3602633823981701011895403283216504343518464143099681065319761416618856536162898029758519452440234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3602633823981701011895403283216504343518464143099681065319761416618856536162898029758519452440234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3602633823981701011895403283216504343518464143099681065319761416618856536162898029758519452440234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1200919596333847782043600165723577041455407892975886702821302027228139426377160425242902483787801037 : Int) * 3602633823981701011895403283216504343518464143099681065319761416618856536162898029758519452440234375 = (1200919596333847782043600165723577041455407892975886702821302027228139426377160425242902483787801037 : Int) * 3602633823981701011895403283216504343518464143099681065319761416618856536162898029758519452440234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082P06LogY ^ 2) * q11EdgeS002G004082P06LogH2)) = q11EdgeS002G004082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P06LogY ^ 2) 1 4 q11EdgeS002G004082P06LogH2 q11EdgeS002G004082P06LogH1 q11EdgeS002G004082P06LogH2_exact hBridge32
theorem q11EdgeS002G004082P06LogH0_exact : hsum (q11EdgeS002G004082P06LogY ^ 2) 0 6 = q11EdgeS002G004082P06LogH0 := by
  have hBridge1 : q11EdgeS002G004082P06LogY = N3.frac (-16593570257) (2182429685295) := rfl
  have hInt2 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16593570257 : Int) * (-16593570257 : Int) * (4762999331256832739237025 : Int) = (275346573873995046049 : Int) * 2182429685295 * 2182429685295 := rfl
  have hBridge6 : (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogY) = N3.frac (275346573873995046049) (4762999331256832739237025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P06LogY ^ 2) = (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogY) := pow_two q11EdgeS002G004082P06LogY
  have hBridge8 : (q11EdgeS002G004082P06LogY ^ 2) = N3.frac (275346573873995046049) (4762999331256832739237025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P06LogH0 = N3.frac (17159673163484436655509595622854903177265467950730305044978093583093014235216742647464247319830503800719794158392126942687188) (17159342494388087989381007318828844405419634403486905165399433929985940103693018115765900365167917610666721826547849677734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P06LogH1 = N3.frac (1200919596333847782043600165723577041455407892975886702821302027228139426377160425242902483787801037) (3602633823981701011895403283216504343518464143099681065319761416618856536162898029758519452440234375) := rfl
  have hInt19 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3602633823981701011895403283216504343518464143099681065319761416618856536162898029758519452440234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17159342494388087989381007318828844405419634403486905165399433929985940103693018115765900365167917610666721826547849677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (275346573873995046049 : Int) * (1200919596333847782043600165723577041455407892975886702821302027228139426377160425242902483787801037 : Int) * (17159342494388087989381007318828844405419634403486905165399433929985940103693018115765900365167917610666721826547849677734375 : Int) = (330669096348666128588304026058771845833547243399879578659653107074131523724531698346954662586190053072331844277264952813 : Int) * 4762999331256832739237025 * 3602633823981701011895403283216504343518464143099681065319761416618856536162898029758519452440234375 := rfl
  have hBridge23 : ((q11EdgeS002G004082P06LogY ^ 2) * q11EdgeS002G004082P06LogH1) = N3.frac (330669096348666128588304026058771845833547243399879578659653107074131523724531698346954662586190053072331844277264952813) (17159342494388087989381007318828844405419634403486905165399433929985940103693018115765900365167917610666721826547849677734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17159342494388087989381007318828844405419634403486905165399433929985940103693018115765900365167917610666721826547849677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17159342494388087989381007318828844405419634403486905165399433929985940103693018115765900365167917610666721826547849677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17159342494388087989381007318828844405419634403486905165399433929985940103693018115765900365167917610666721826547849677734375 + (330669096348666128588304026058771845833547243399879578659653107074131523724531698346954662586190053072331844277264952813 : Int) * 1) * (17159342494388087989381007318828844405419634403486905165399433929985940103693018115765900365167917610666721826547849677734375 : Int) = (17159673163484436655509595622854903177265467950730305044978093583093014235216742647464247319830503800719794158392126942687188 : Int) * 1 * 17159342494388087989381007318828844405419634403486905165399433929985940103693018115765900365167917610666721826547849677734375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082P06LogY ^ 2) * q11EdgeS002G004082P06LogH1)) = N3.frac (17159673163484436655509595622854903177265467950730305044978093583093014235216742647464247319830503800719794158392126942687188) (17159342494388087989381007318828844405419634403486905165399433929985940103693018115765900365167917610666721826547849677734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17159342494388087989381007318828844405419634403486905165399433929985940103693018115765900365167917610666721826547849677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17159342494388087989381007318828844405419634403486905165399433929985940103693018115765900365167917610666721826547849677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17159673163484436655509595622854903177265467950730305044978093583093014235216742647464247319830503800719794158392126942687188 : Int) * 17159342494388087989381007318828844405419634403486905165399433929985940103693018115765900365167917610666721826547849677734375 = (17159673163484436655509595622854903177265467950730305044978093583093014235216742647464247319830503800719794158392126942687188 : Int) * 17159342494388087989381007318828844405419634403486905165399433929985940103693018115765900365167917610666721826547849677734375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082P06LogY ^ 2) * q11EdgeS002G004082P06LogH1)) = q11EdgeS002G004082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P06LogY ^ 2) 0 5 q11EdgeS002G004082P06LogH1 q11EdgeS002G004082P06LogH0 q11EdgeS002G004082P06LogH1_exact hBridge32
theorem q11EdgeS002G004082P06LogP0_exact : (q11EdgeS002G004082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G004082P06LogP0 := by
  have hBridge1 : q11EdgeS002G004082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G004082P06LogP1_exact : (q11EdgeS002G004082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G004082P06LogP1 := by
  have hBridge1 : q11EdgeS002G004082P06LogP1 = N3.frac (275346573873995046049) (4762999331256832739237025) := rfl
  have hBridge2 : q11EdgeS002G004082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082P06LogY = N3.frac (-16593570257) (2182429685295) := rfl
  have hInt4 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16593570257 : Int) * (-16593570257 : Int) * (4762999331256832739237025 : Int) = (275346573873995046049 : Int) * 2182429685295 * 2182429685295 := rfl
  have hBridge8 : (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogY) = N3.frac (275346573873995046049) (4762999331256832739237025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P06LogY ^ 2) = (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogY) := pow_two q11EdgeS002G004082P06LogY
  have hBridge10 : (q11EdgeS002G004082P06LogY ^ 2) = N3.frac (275346573873995046049) (4762999331256832739237025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (275346573873995046049 : Int) * (4762999331256832739237025 : Int) = (275346573873995046049 : Int) * 1 * 4762999331256832739237025 := rfl
  have hBridge15 : (q11EdgeS002G004082P06LogP0 * (q11EdgeS002G004082P06LogY ^ 2)) = N3.frac (275346573873995046049) (4762999331256832739237025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (275346573873995046049 : Int) * 4762999331256832739237025 = (275346573873995046049 : Int) * 4762999331256832739237025 := rfl
  have hBridge19 : (q11EdgeS002G004082P06LogP0 * (q11EdgeS002G004082P06LogY ^ 2)) = q11EdgeS002G004082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P06LogY ^ 2) 0 q11EdgeS002G004082P06LogP0 q11EdgeS002G004082P06LogP1 q11EdgeS002G004082P06LogP0_exact hBridge19
theorem q11EdgeS002G004082P06LogP2_exact : (q11EdgeS002G004082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G004082P06LogP2 := by
  have hBridge1 : q11EdgeS002G004082P06LogP2 = N3.frac (75815735744147411261006020672193630510401) (22686162629553035891395658106804543680979130850625) := rfl
  have hBridge2 : q11EdgeS002G004082P06LogP1 = N3.frac (275346573873995046049) (4762999331256832739237025) := rfl
  have hBridge3 : q11EdgeS002G004082P06LogY = N3.frac (-16593570257) (2182429685295) := rfl
  have hInt4 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16593570257 : Int) * (-16593570257 : Int) * (4762999331256832739237025 : Int) = (275346573873995046049 : Int) * 2182429685295 * 2182429685295 := rfl
  have hBridge8 : (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogY) = N3.frac (275346573873995046049) (4762999331256832739237025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P06LogY ^ 2) = (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogY) := pow_two q11EdgeS002G004082P06LogY
  have hBridge10 : (q11EdgeS002G004082P06LogY ^ 2) = N3.frac (275346573873995046049) (4762999331256832739237025) := hBridge9.trans hBridge8
  have hInt11 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22686162629553035891395658106804543680979130850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (275346573873995046049 : Int) * (275346573873995046049 : Int) * (22686162629553035891395658106804543680979130850625 : Int) = (75815735744147411261006020672193630510401 : Int) * 4762999331256832739237025 * 4762999331256832739237025 := rfl
  have hBridge15 : (q11EdgeS002G004082P06LogP1 * (q11EdgeS002G004082P06LogY ^ 2)) = N3.frac (75815735744147411261006020672193630510401) (22686162629553035891395658106804543680979130850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22686162629553035891395658106804543680979130850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22686162629553035891395658106804543680979130850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75815735744147411261006020672193630510401 : Int) * 22686162629553035891395658106804543680979130850625 = (75815735744147411261006020672193630510401 : Int) * 22686162629553035891395658106804543680979130850625 := rfl
  have hBridge19 : (q11EdgeS002G004082P06LogP1 * (q11EdgeS002G004082P06LogY ^ 2)) = q11EdgeS002G004082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P06LogY ^ 2) 1 q11EdgeS002G004082P06LogP1 q11EdgeS002G004082P06LogP2 q11EdgeS002G004082P06LogP1_exact hBridge19
theorem q11EdgeS002G004082P06LogP3_exact : (q11EdgeS002G004082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G004082P06LogP3 := by
  have hBridge1 : q11EdgeS002G004082P06LogP3 = N3.frac (20875603082887171950484548311762770748927274237555413368455649) (108054177433344860070661244470037029836700099020484695276064497101744390625) := rfl
  have hBridge2 : q11EdgeS002G004082P06LogP2 = N3.frac (75815735744147411261006020672193630510401) (22686162629553035891395658106804543680979130850625) := rfl
  have hBridge3 : q11EdgeS002G004082P06LogY = N3.frac (-16593570257) (2182429685295) := rfl
  have hInt4 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16593570257 : Int) * (-16593570257 : Int) * (4762999331256832739237025 : Int) = (275346573873995046049 : Int) * 2182429685295 * 2182429685295 := rfl
  have hBridge8 : (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogY) = N3.frac (275346573873995046049) (4762999331256832739237025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P06LogY ^ 2) = (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogY) := pow_two q11EdgeS002G004082P06LogY
  have hBridge10 : (q11EdgeS002G004082P06LogY ^ 2) = N3.frac (275346573873995046049) (4762999331256832739237025) := hBridge9.trans hBridge8
  have hInt11 : (22686162629553035891395658106804543680979130850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108054177433344860070661244470037029836700099020484695276064497101744390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75815735744147411261006020672193630510401 : Int) * (275346573873995046049 : Int) * (108054177433344860070661244470037029836700099020484695276064497101744390625 : Int) = (20875603082887171950484548311762770748927274237555413368455649 : Int) * 22686162629553035891395658106804543680979130850625 * 4762999331256832739237025 := rfl
  have hBridge15 : (q11EdgeS002G004082P06LogP2 * (q11EdgeS002G004082P06LogY ^ 2)) = N3.frac (20875603082887171950484548311762770748927274237555413368455649) (108054177433344860070661244470037029836700099020484695276064497101744390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108054177433344860070661244470037029836700099020484695276064497101744390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108054177433344860070661244470037029836700099020484695276064497101744390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20875603082887171950484548311762770748927274237555413368455649 : Int) * 108054177433344860070661244470037029836700099020484695276064497101744390625 = (20875603082887171950484548311762770748927274237555413368455649 : Int) * 108054177433344860070661244470037029836700099020484695276064497101744390625 := rfl
  have hBridge19 : (q11EdgeS002G004082P06LogP2 * (q11EdgeS002G004082P06LogY ^ 2)) = q11EdgeS002G004082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P06LogY ^ 2) 2 q11EdgeS002G004082P06LogP2 q11EdgeS002G004082P06LogP3 q11EdgeS002G004082P06LogP2_exact hBridge19
theorem q11EdgeS002G004082P06LogP4_exact : (q11EdgeS002G004082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G004082P06LogP4 := by
  have hBridge1 : q11EdgeS002G004082P06LogP4 = N3.frac (5748025786426391419956266279831938464303836416614594233206944126793502151769180801) (514661974854528715985057611888072049074066306157097295045680202374122362308985432822645636062890625) := rfl
  have hBridge2 : q11EdgeS002G004082P06LogP3 = N3.frac (20875603082887171950484548311762770748927274237555413368455649) (108054177433344860070661244470037029836700099020484695276064497101744390625) := rfl
  have hBridge3 : q11EdgeS002G004082P06LogY = N3.frac (-16593570257) (2182429685295) := rfl
  have hInt4 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16593570257 : Int) * (-16593570257 : Int) * (4762999331256832739237025 : Int) = (275346573873995046049 : Int) * 2182429685295 * 2182429685295 := rfl
  have hBridge8 : (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogY) = N3.frac (275346573873995046049) (4762999331256832739237025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P06LogY ^ 2) = (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogY) := pow_two q11EdgeS002G004082P06LogY
  have hBridge10 : (q11EdgeS002G004082P06LogY ^ 2) = N3.frac (275346573873995046049) (4762999331256832739237025) := hBridge9.trans hBridge8
  have hInt11 : (108054177433344860070661244470037029836700099020484695276064497101744390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (514661974854528715985057611888072049074066306157097295045680202374122362308985432822645636062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20875603082887171950484548311762770748927274237555413368455649 : Int) * (275346573873995046049 : Int) * (514661974854528715985057611888072049074066306157097295045680202374122362308985432822645636062890625 : Int) = (5748025786426391419956266279831938464303836416614594233206944126793502151769180801 : Int) * 108054177433344860070661244470037029836700099020484695276064497101744390625 * 4762999331256832739237025 := rfl
  have hBridge15 : (q11EdgeS002G004082P06LogP3 * (q11EdgeS002G004082P06LogY ^ 2)) = N3.frac (5748025786426391419956266279831938464303836416614594233206944126793502151769180801) (514661974854528715985057611888072049074066306157097295045680202374122362308985432822645636062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (514661974854528715985057611888072049074066306157097295045680202374122362308985432822645636062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (514661974854528715985057611888072049074066306157097295045680202374122362308985432822645636062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5748025786426391419956266279831938464303836416614594233206944126793502151769180801 : Int) * 514661974854528715985057611888072049074066306157097295045680202374122362308985432822645636062890625 = (5748025786426391419956266279831938464303836416614594233206944126793502151769180801 : Int) * 514661974854528715985057611888072049074066306157097295045680202374122362308985432822645636062890625 := rfl
  have hBridge19 : (q11EdgeS002G004082P06LogP3 * (q11EdgeS002G004082P06LogY ^ 2)) = q11EdgeS002G004082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P06LogY ^ 2) 3 q11EdgeS002G004082P06LogP3 q11EdgeS002G004082P06LogP4 q11EdgeS002G004082P06LogP3_exact hBridge19
theorem q11EdgeS002G004082P06LogP5_exact : (q11EdgeS002G004082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G004082P06LogP5 := by
  have hBridge1 : q11EdgeS002G004082P06LogP5 = N3.frac (1582699206831882856140135138260758716900765166157594635565530300652221273201226828422230733989001705249) (2451334642055441141340143902689834915059947771926700737914204847140848586241859730823700052166845372952388832363978525390625) := rfl
  have hBridge2 : q11EdgeS002G004082P06LogP4 = N3.frac (5748025786426391419956266279831938464303836416614594233206944126793502151769180801) (514661974854528715985057611888072049074066306157097295045680202374122362308985432822645636062890625) := rfl
  have hBridge3 : q11EdgeS002G004082P06LogY = N3.frac (-16593570257) (2182429685295) := rfl
  have hInt4 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16593570257 : Int) * (-16593570257 : Int) * (4762999331256832739237025 : Int) = (275346573873995046049 : Int) * 2182429685295 * 2182429685295 := rfl
  have hBridge8 : (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogY) = N3.frac (275346573873995046049) (4762999331256832739237025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P06LogY ^ 2) = (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogY) := pow_two q11EdgeS002G004082P06LogY
  have hBridge10 : (q11EdgeS002G004082P06LogY ^ 2) = N3.frac (275346573873995046049) (4762999331256832739237025) := hBridge9.trans hBridge8
  have hInt11 : (514661974854528715985057611888072049074066306157097295045680202374122362308985432822645636062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2451334642055441141340143902689834915059947771926700737914204847140848586241859730823700052166845372952388832363978525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5748025786426391419956266279831938464303836416614594233206944126793502151769180801 : Int) * (275346573873995046049 : Int) * (2451334642055441141340143902689834915059947771926700737914204847140848586241859730823700052166845372952388832363978525390625 : Int) = (1582699206831882856140135138260758716900765166157594635565530300652221273201226828422230733989001705249 : Int) * 514661974854528715985057611888072049074066306157097295045680202374122362308985432822645636062890625 * 4762999331256832739237025 := rfl
  have hBridge15 : (q11EdgeS002G004082P06LogP4 * (q11EdgeS002G004082P06LogY ^ 2)) = N3.frac (1582699206831882856140135138260758716900765166157594635565530300652221273201226828422230733989001705249) (2451334642055441141340143902689834915059947771926700737914204847140848586241859730823700052166845372952388832363978525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2451334642055441141340143902689834915059947771926700737914204847140848586241859730823700052166845372952388832363978525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2451334642055441141340143902689834915059947771926700737914204847140848586241859730823700052166845372952388832363978525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1582699206831882856140135138260758716900765166157594635565530300652221273201226828422230733989001705249 : Int) * 2451334642055441141340143902689834915059947771926700737914204847140848586241859730823700052166845372952388832363978525390625 = (1582699206831882856140135138260758716900765166157594635565530300652221273201226828422230733989001705249 : Int) * 2451334642055441141340143902689834915059947771926700737914204847140848586241859730823700052166845372952388832363978525390625 := rfl
  have hBridge19 : (q11EdgeS002G004082P06LogP4 * (q11EdgeS002G004082P06LogY ^ 2)) = q11EdgeS002G004082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P06LogY ^ 2) 4 q11EdgeS002G004082P06LogP4 q11EdgeS002G004082P06LogP5 q11EdgeS002G004082P06LogP4_exact hBridge19
theorem q11EdgeS002G004082P06LogP6_exact : (q11EdgeS002G004082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G004082P06LogP6 := by
  have hBridge1 : q11EdgeS002G004082P06LogP6 = N3.frac (435790804074248397732385450330552145639797666126631666785394745114419820689297493007363881169328011599488876515639280011201) (11675705260796773612018692983672279026639100439809553051925530000721571699344648567191457614690580024963614790391185929867005801276202273652587890625) := rfl
  have hBridge2 : q11EdgeS002G004082P06LogP5 = N3.frac (1582699206831882856140135138260758716900765166157594635565530300652221273201226828422230733989001705249) (2451334642055441141340143902689834915059947771926700737914204847140848586241859730823700052166845372952388832363978525390625) := rfl
  have hBridge3 : q11EdgeS002G004082P06LogY = N3.frac (-16593570257) (2182429685295) := rfl
  have hInt4 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16593570257 : Int) * (-16593570257 : Int) * (4762999331256832739237025 : Int) = (275346573873995046049 : Int) * 2182429685295 * 2182429685295 := rfl
  have hBridge8 : (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogY) = N3.frac (275346573873995046049) (4762999331256832739237025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P06LogY ^ 2) = (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogY) := pow_two q11EdgeS002G004082P06LogY
  have hBridge10 : (q11EdgeS002G004082P06LogY ^ 2) = N3.frac (275346573873995046049) (4762999331256832739237025) := hBridge9.trans hBridge8
  have hInt11 : (2451334642055441141340143902689834915059947771926700737914204847140848586241859730823700052166845372952388832363978525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11675705260796773612018692983672279026639100439809553051925530000721571699344648567191457614690580024963614790391185929867005801276202273652587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1582699206831882856140135138260758716900765166157594635565530300652221273201226828422230733989001705249 : Int) * (275346573873995046049 : Int) * (11675705260796773612018692983672279026639100439809553051925530000721571699344648567191457614690580024963614790391185929867005801276202273652587890625 : Int) = (435790804074248397732385450330552145639797666126631666785394745114419820689297493007363881169328011599488876515639280011201 : Int) * 2451334642055441141340143902689834915059947771926700737914204847140848586241859730823700052166845372952388832363978525390625 * 4762999331256832739237025 := rfl
  have hBridge15 : (q11EdgeS002G004082P06LogP5 * (q11EdgeS002G004082P06LogY ^ 2)) = N3.frac (435790804074248397732385450330552145639797666126631666785394745114419820689297493007363881169328011599488876515639280011201) (11675705260796773612018692983672279026639100439809553051925530000721571699344648567191457614690580024963614790391185929867005801276202273652587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11675705260796773612018692983672279026639100439809553051925530000721571699344648567191457614690580024963614790391185929867005801276202273652587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11675705260796773612018692983672279026639100439809553051925530000721571699344648567191457614690580024963614790391185929867005801276202273652587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (435790804074248397732385450330552145639797666126631666785394745114419820689297493007363881169328011599488876515639280011201 : Int) * 11675705260796773612018692983672279026639100439809553051925530000721571699344648567191457614690580024963614790391185929867005801276202273652587890625 = (435790804074248397732385450330552145639797666126631666785394745114419820689297493007363881169328011599488876515639280011201 : Int) * 11675705260796773612018692983672279026639100439809553051925530000721571699344648567191457614690580024963614790391185929867005801276202273652587890625 := rfl
  have hBridge19 : (q11EdgeS002G004082P06LogP5 * (q11EdgeS002G004082P06LogY ^ 2)) = q11EdgeS002G004082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P06LogY ^ 2) 5 q11EdgeS002G004082P06LogP5 q11EdgeS002G004082P06LogP6 q11EdgeS002G004082P06LogP5_exact hBridge19
def q11EdgeS002G004082P06LogPositive : QI := ⟨((372701663589 : Rat) / 549755813888), ((186350831795 : Rat) / 274877906944)⟩
theorem q11EdgeS002G004082P06LogPositive_exact : logPos q11EdgeS002G004082P06LogArgument q11EdgeS002G004082P06LogK = q11EdgeS002G004082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G004082P06LogArgument q11EdgeS002G004082P06LogK q11EdgeS002G004082P06LogDown q11EdgeS002G004082P06LogUp q11EdgeS002G004082P06LogY q11EdgeS002G004082P06LogH0 q11EdgeS002G004082P06LogP6 q11EdgeS002G004082P06LogPositive
    q11EdgeS002G004082P06LogDown_exact q11EdgeS002G004082P06LogUp_exact q11EdgeS002G004082P06LogY_exact q11EdgeS002G004082P06LogH0_exact q11EdgeS002G004082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P06LogDown = N3.frac (1082918057519) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G004082P06LogUp = N3.frac (67682378595) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G004082P06LogY = N3.frac (-16593570257) (2182429685295) := rfl
  have hBridge7 : q11EdgeS002G004082P06LogH0 = N3.frac (17159673163484436655509595622854903177265467950730305044978093583093014235216742647464247319830503800719794158392126942687188) (17159342494388087989381007318828844405419634403486905165399433929985940103693018115765900365167917610666721826547849677734375) := rfl
  have hBridge8 : q11EdgeS002G004082P06LogP6 = N3.frac (435790804074248397732385450330552145639797666126631666785394745114419820689297493007363881169328011599488876515639280011201) (11675705260796773612018692983672279026639100439809553051925530000721571699344648567191457614690580024963614790391185929867005801276202273652587890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1082918057519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1082918057518 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G004082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2182429685295 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2182429685294 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-16593570257 : Int) * 1 < (0 : Int) * 2182429685295 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16593570256 rfl
  have hBridge16 : q11EdgeS002G004082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G004082P06LogY) = N3.frac (16593570257) (2182429685295) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-16593570257) (2182429685295))
  have hInt18 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17159342494388087989381007318828844405419634403486905165399433929985940103693018115765900365167917610666721826547849677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37449058439896515174261561104681726623688494103615881490776196514790360324277473193679707811845744010877862051042131148436799199853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-16593570257 : Int) * (17159673163484436655509595622854903177265467950730305044978093583093014235216742647464247319830503800719794158392126942687188 : Int) * (37449058439896515174261561104681726623688494103615881490776196514790360324277473193679707811845744010877862051042131148436799199853515625 : Int) = (-284740242225436446569264581105502510788887067580425131222885540896974799077970142743386170797231414148949431537857944579142466451767316 : Int) * 2182429685295 * 17159342494388087989381007318828844405419634403486905165399433929985940103693018115765900365167917610666721826547849677734375 := rfl
  have hBridge22 : (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogH0) = N3.frac (-284740242225436446569264581105502510788887067580425131222885540896974799077970142743386170797231414148949431537857944579142466451767316) (37449058439896515174261561104681726623688494103615881490776196514790360324277473193679707811845744010877862051042131148436799199853515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37449058439896515174261561104681726623688494103615881490776196514790360324277473193679707811845744010877862051042131148436799199853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37449058439896515174261561104681726623688494103615881490776196514790360324277473193679707811845744010877862051042131148436799199853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-284740242225436446569264581105502510788887067580425131222885540896974799077970142743386170797231414148949431537857944579142466451767316 : Int) * (37449058439896515174261561104681726623688494103615881490776196514790360324277473193679707811845744010877862051042131148436799199853515625 : Int) = (-569480484450872893138529162211005021577774135160850262445771081793949598155940285486772341594462828297898863075715889158284932903534632 : Int) * 1 * 37449058439896515174261561104681726623688494103615881490776196514790360324277473193679707811845744010877862051042131148436799199853515625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogH0)) = N3.frac (-569480484450872893138529162211005021577774135160850262445771081793949598155940285486772341594462828297898863075715889158284932903534632) (37449058439896515174261561104681726623688494103615881490776196514790360324277473193679707811845744010877862051042131148436799199853515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11675705260796773612018692983672279026639100439809553051925530000721571699344648567191457614690580024963614790391185929867005801276202273652587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25481405757917878535029316558013116489523400894395458956848441233250860846718519730238025504041493932682355070819043298861481412083161437460380860299046630859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16593570257 : Int) * (435790804074248397732385450330552145639797666126631666785394745114419820689297493007363881169328011599488876515639280011201 : Int) * (25481405757917878535029316558013116489523400894395458956848441233250860846718519730238025504041493932682355070819043298861481412083161437460380860299046630859375 : Int) = (7231325324760562632242017454264600902276078788136891621564461044534732798401200118191658780547443673954229617752257752134759540448657 : Int) * 2182429685295 * 11675705260796773612018692983672279026639100439809553051925530000721571699344648567191457614690580024963614790391185929867005801276202273652587890625 := rfl
  have hBridge32 : ((-q11EdgeS002G004082P06LogY) * q11EdgeS002G004082P06LogP6) = N3.frac (7231325324760562632242017454264600902276078788136891621564461044534732798401200118191658780547443673954229617752257752134759540448657) (25481405757917878535029316558013116489523400894395458956848441233250860846718519730238025504041493932682355070819043298861481412083161437460380860299046630859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2182429685295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-16593570257 : Int) * (-16593570257 : Int) * (4762999331256832739237025 : Int) = (275346573873995046049 : Int) * 2182429685295 * 2182429685295 := rfl
  have hBridge37 : (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogY) = N3.frac (275346573873995046049) (4762999331256832739237025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G004082P06LogY ^ 2) = (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogY) := pow_two q11EdgeS002G004082P06LogY
  have hBridge39 : (q11EdgeS002G004082P06LogY ^ 2) = N3.frac (275346573873995046049) (4762999331256832739237025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4762999331256832739237025 - (275346573873995046049 : Int) * 1) * (4762999331256832739237025 : Int) = (4762723984682958744190976 : Int) * 1 * 4762999331256832739237025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G004082P06LogY ^ 2)) = N3.frac (4762723984682958744190976) (4762999331256832739237025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25481405757917878535029316558013116489523400894395458956848441233250860846718519730238025504041493932682355070819043298861481412083161437460380860299046630859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4762999331256832739237025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25479932690784131031674524491508212551232141977189613129051986864087823598408459409491428751818323002147669145090215718162830860087692019574611168460800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4762723984682958744190976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (7231325324760562632242017454264600902276078788136891621564461044534732798401200118191658780547443673954229617752257752134759540448657 : Int) * 4762999331256832739237025 * (25479932690784131031674524491508212551232141977189613129051986864087823598408459409491428751818323002147669145090215718162830860087692019574611168460800000000000 : Int) = (7231325324760562632242017454264600902276078788136891621564461044534732798401200118191658780547443673954229617752257752134759540448657 : Int) * 25481405757917878535029316558013116489523400894395458956848441233250860846718519730238025504041493932682355070819043298861481412083161437460380860299046630859375 * (4762723984682958744190976 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G004082P06LogY) * q11EdgeS002G004082P06LogP6) / ((1 : Rat) - (q11EdgeS002G004082P06LogY ^ 2))) = N3.frac (7231325324760562632242017454264600902276078788136891621564461044534732798401200118191658780547443673954229617752257752134759540448657) (25479932690784131031674524491508212551232141977189613129051986864087823598408459409491428751818323002147669145090215718162830860087692019574611168460800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25479932690784131031674524491508212551232141977189613129051986864087823598408459409491428751818323002147669145090215718162830860087692019574611168460800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12739966345392065515837262245754106275616070988594806564525993432043911799204229704745714375909161501073834572545107859081415430043846009787305584230400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (7231325324760562632242017454264600902276078788136891621564461044534732798401200118191658780547443673954229617752257752134759540448657 : Int) * (12739966345392065515837262245754106275616070988594806564525993432043911799204229704745714375909161501073834572545107859081415430043846009787305584230400000000000 : Int) = (7231325324760562632242017454264600902276078788136891621564461044534732798401200118191658780547443673954229617752257752134759540448657 : Int) * 1 * 25479932690784131031674524491508212551232141977189613129051986864087823598408459409491428751818323002147669145090215718162830860087692019574611168460800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G004082P06LogY) * q11EdgeS002G004082P06LogP6) / ((1 : Rat) - (q11EdgeS002G004082P06LogY ^ 2)))) = N3.frac (7231325324760562632242017454264600902276078788136891621564461044534732798401200118191658780547443673954229617752257752134759540448657) (12739966345392065515837262245754106275616070988594806564525993432043911799204229704745714375909161501073834572545107859081415430043846009787305584230400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G004082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G004082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G004082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G004082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((67682378595 : Int) * 1099511627776 - (1082918057519 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G004082P06LogUp - q11EdgeS002G004082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1082918057519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1082918057519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1082918057519 : Int) = (1 : Int) * 1099511627776 * (1082918057519 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G004082P06LogUp - q11EdgeS002G004082P06LogDown) / q11EdgeS002G004082P06LogDown) = N3.frac (1) (1082918057519) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (37449058439896515174261561104681726623688494103615881490776196514790360324277473193679707811845744010877862051042131148436799199853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12739966345392065515837262245754106275616070988594806564525993432043911799204229704745714375909161501073834572545107859081415430043846009787305584230400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (17835952883548891722172167144055748785862499384032729190336390804861476518885921586644000126272826101503368401563151002713981602061384413702227817922560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-569480484450872893138529162211005021577774135160850262445771081793949598155940285486772341594462828297898863075715889158284932903534632 : Int) * 12739966345392065515837262245754106275616070988594806564525993432043911799204229704745714375909161501073834572545107859081415430043846009787305584230400000000000 - (7231325324760562632242017454264600902276078788136891621564461044534732798401200118191658780547443673954229617752257752134759540448657 : Int) * 37449058439896515174261561104681726623688494103615881490776196514790360324277473193679707811845744010877862051042131148436799199853515625) * (17835952883548891722172167144055748785862499384032729190336390804861476518885921586644000126272826101503368401563151002713981602061384413702227817922560000000000 : Int) = (-271227836210304307438817876238436062793180324405054201915355858894728525699530233413467938151852441053809359193763179939049909143984321135043732666404120416203 : Int) * 37449058439896515174261561104681726623688494103615881490776196514790360324277473193679707811845744010877862051042131148436799199853515625 * 12739966345392065515837262245754106275616070988594806564525993432043911799204229704745714375909161501073834572545107859081415430043846009787305584230400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082P06LogY) * q11EdgeS002G004082P06LogP6) / ((1 : Rat) - (q11EdgeS002G004082P06LogY ^ 2))))) = N3.frac (-271227836210304307438817876238436062793180324405054201915355858894728525699530233413467938151852441053809359193763179939049909143984321135043732666404120416203) (17835952883548891722172167144055748785862499384032729190336390804861476518885921586644000126272826101503368401563151002713981602061384413702227817922560000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G004082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (17835952883548891722172167144055748785862499384032729190336390804861476518885921586644000126272826101503368401563151002713981602061384413702227817922560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (870896136892035728621687848830847108684692352735973104996894082268626783148726639972851568665665336987469160232575732554393632913153535825304092672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-271227836210304307438817876238436062793180324405054201915355858894728525699530233413467938151852441053809359193763179939049909143984321135043732666404120416203 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 17835952883548891722172167144055748785862499384032729190336390804861476518885921586644000126272826101503368401563151002713981602061384413702227817922560000000000) * (870896136892035728621687848830847108684692352735973104996894082268626783148726639972851568665665336987469160232575732554393632913153535825304092672000000000000000000000 : Int) = (590415655157306471583788124930253129967752561405584392425740973369668576637971493811572452160760503279593207578915038964225492166841831398286918925881195897142070182849 : Int) * 17835952883548891722172167144055748785862499384032729190336390804861476518885921586644000126272826101503368401563151002713981602061384413702227817922560000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082P06LogY) * q11EdgeS002G004082P06LogP6) / ((1 : Rat) - (q11EdgeS002G004082P06LogY ^ 2))))) + ((q11EdgeS002G004082P06LogK : Rat) * L2.lo)) = N3.frac (590415655157306471583788124930253129967752561405584392425740973369668576637971493811572452160760503279593207578915038964225492166841831398286918925881195897142070182849) (870896136892035728621687848830847108684692352735973104996894082268626783148726639972851568665665336987469160232575732554393632913153535825304092672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (37449058439896515174261561104681726623688494103615881490776196514790360324277473193679707811845744010877862051042131148436799199853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12739966345392065515837262245754106275616070988594806564525993432043911799204229704745714375909161501073834572545107859081415430043846009787305584230400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (29726588139248152870286945240092914643104165640054548650560651341435794198143202644406666877121376835838947335938585004523302670102307356170379696537600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-569480484450872893138529162211005021577774135160850262445771081793949598155940285486772341594462828297898863075715889158284932903534632 : Int) * 12739966345392065515837262245754106275616070988594806564525993432043911799204229704745714375909161501073834572545107859081415430043846009787305584230400000000000 + (7231325324760562632242017454264600902276078788136891621564461044534732798401200118191658780547443673954229617752257752134759540448657 : Int) * 37449058439896515174261561104681726623688494103615881490776196514790360324277473193679707811845744010877862051042131148436799199853515625) * (29726588139248152870286945240092914643104165640054548650560651341435794198143202644406666877121376835838947335938585004523302670102307356170379696537600000000000 : Int) = (-452046393683840512398029759984541922439341590212342216624122220869513198193722821721628355757667675884081713761864324010346036786902319047870044481795678599939 : Int) * 37449058439896515174261561104681726623688494103615881490776196514790360324277473193679707811845744010877862051042131148436799199853515625 * 12739966345392065515837262245754106275616070988594806564525993432043911799204229704745714375909161501073834572545107859081415430043846009787305584230400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P06LogY) * q11EdgeS002G004082P06LogP6) / ((1 : Rat) - (q11EdgeS002G004082P06LogY ^ 2))))) = N3.frac (-452046393683840512398029759984541922439341590212342216624122220869513198193722821721628355757667675884081713761864324010346036786902319047870044481795678599939) (29726588139248152870286945240092914643104165640054548650560651341435794198143202644406666877121376835838947335938585004523302670102307356170379696537600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (29726588139248152870286945240092914643104165640054548650560651341435794198143202644406666877121376835838947335938585004523302670102307356170379696537600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1082918057519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (29726588139248152870286945240092914643104165640054548650560651341435794198143202644406666877121376835838947335938585004523302670102307356170379696537600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-452046393683840512398029759984541922439341590212342216624122220869513198193722821721628355757667675884081713761864324010346036786902319047870044481795678599939 : Int) * 1082918057519 + (1 : Int) * 29726588139248152870286945240092914643104165640054548650560651341435794198143202644406666877121376835838947335938585004523302670102307356170379696537600000000000) * (29726588139248152870286945240092914643104165640054548650560651341435794198143202644406666877121376835838947335938585004523302670102307356170379696537600000000000 : Int) = (-452046393656390062262076981011047113540011260896066234788769636959267567953928683628601761249487021983159995673585576574036629042786440803809915611395678599939 : Int) * 29726588139248152870286945240092914643104165640054548650560651341435794198143202644406666877121376835838947335938585004523302670102307356170379696537600000000000 * 1082918057519 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P06LogY) * q11EdgeS002G004082P06LogP6) / ((1 : Rat) - (q11EdgeS002G004082P06LogY ^ 2))))) + ((q11EdgeS002G004082P06LogUp - q11EdgeS002G004082P06LogDown) / q11EdgeS002G004082P06LogDown)) = N3.frac (-452046393656390062262076981011047113540011260896066234788769636959267567953928683628601761249487021983159995673585576574036629042786440803809915611395678599939) (29726588139248152870286945240092914643104165640054548650560651341435794198143202644406666877121376835838947335938585004523302670102307356170379696537600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G004082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (29726588139248152870286945240092914643104165640054548650560651341435794198143202644406666877121376835838947335938585004523302670102307356170379696537600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (290298712297345242873895949610282369561564117578657701665631360756208927716242213324283856221888445662489720077525244184797877637717845275101364224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-452046393656390062262076981011047113540011260896066234788769636959267567953928683628601761249487021983159995673585576574036629042786440803809915611395678599939 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 29726588139248152870286945240092914643104165640054548650560651341435794198143202644406666877121376835838947335938585004523302670102307356170379696537600000000000) * (290298712297345242873895949610282369561564117578657701665631360756208927716242213324283856221888445662489720077525244184797877637717845275101364224000000000000000000000 : Int) = (196805218386036894663661921209097343556818329957647112088332221854069224668996836056350458629124694931911234588738031544327301101835877517779750398822835117894066164757 : Int) * 29726588139248152870286945240092914643104165640054548650560651341435794198143202644406666877121376835838947335938585004523302670102307356170379696537600000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P06LogY) * q11EdgeS002G004082P06LogP6) / ((1 : Rat) - (q11EdgeS002G004082P06LogY ^ 2))))) + ((q11EdgeS002G004082P06LogUp - q11EdgeS002G004082P06LogDown) / q11EdgeS002G004082P06LogDown)) + ((q11EdgeS002G004082P06LogK : Rat) * L2.hi)) = N3.frac (196805218386036894663661921209097343556818329957647112088332221854069224668996836056350458629124694931911234588738031544327301101835877517779750398822835117894066164757) (290298712297345242873895949610282369561564117578657701665631360756208927716242213324283856221888445662489720077525244184797877637717845275101364224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (870896136892035728621687848830847108684692352735973104996894082268626783148726639972851568665665336987469160232575732554393632913153535825304092672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (745403327178 : Int) * 870896136892035728621687848830847108684692352735973104996894082268626783148726639972851568665665336987469160232575732554393632913153535825304092672000000000000000000000 ≤ (590415655157306471583788124930253129967752561405584392425740973369668576637971493811572452160760503279593207578915038964225492166841831398286918925881195897142070182849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 653143626532363445714533264771446132720346018358036553529705960669101961680246625714197313510414777178379120656333087715585089322705564754126956440210253074737947213824 rfl
  have hInt115 : (590415655157306471583788124930253129967752561405584392425740973369668576637971493811572452160760503279593207578915038964225492166841831398286918925881195897142070182849 : Int) * 1099511627776 < ((745403327178 : Int)+1) * 870896136892035728621687848830847108684692352735973104996894082268626783148726639972851568665665336987469160232575732554393632913153535825304092672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217752510359672282907154584059400975964346334377936551467188121599524821468480014258654255155250559809090039576242644838808543590447971071177136231789746925262052786175 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082P06LogY) * q11EdgeS002G004082P06LogP6) / ((1 : Rat) - (q11EdgeS002G004082P06LogY ^ 2))))) + ((q11EdgeS002G004082P06LogK : Rat) * L2.lo))) = N3.frac (745403327178) 1099511627776 := root129_rdn_cert (745403327178 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (290298712297345242873895949610282369561564117578657701665631360756208927716242213324283856221888445662489720077525244184797877637717845275101364224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((745403327180 : Int)-1) * 290298712297345242873895949610282369561564117578657701665631360756208927716242213324283856221888445662489720077525244184797877637717845275101364224000000000000000000000 < (196805218386036894663661921209097343556818329957647112088332221854069224668996836056350458629124694931911234588738031544327301101835877517779750398822835117894066164757 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222162794185286259805871612920858796775829288912901486475029743044110202339428724000930923268550806733472145228586410623841379088094283409163190618961553943414473490431 rfl
  have hInt119 : (196805218386036894663661921209097343556818329957647112088332221854069224668996836056350458629124694931911234588738031544327301101835877517779750398822835117894066164757 : Int) * 1099511627776 ≤ (745403327180 : Int) * 290298712297345242873895949610282369561564117578657701665631360756208927716242213324283856221888445662489720077525244184797877637717845275101364224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68135918112058983068024336689423572785734828665756215190601617712098725376813489323352932953337638929017574848938833560956498549623561865938173605038446056585526509568 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P06LogY) * q11EdgeS002G004082P06LogP6) / ((1 : Rat) - (q11EdgeS002G004082P06LogY ^ 2))))) + ((q11EdgeS002G004082P06LogUp - q11EdgeS002G004082P06LogDown) / q11EdgeS002G004082P06LogDown)) + ((q11EdgeS002G004082P06LogK : Rat) * L2.hi))) = N3.frac (745403327180) 1099511627776 := root129_rup_cert (745403327180 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G004082P06LogPositive.lo = N3.frac (372701663589) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G004082P06LogPositive.hi = N3.frac (186350831795) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (745403327178 : Int) * 549755813888 = (372701663589 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082P06LogY) * q11EdgeS002G004082P06LogP6) / ((1 : Rat) - (q11EdgeS002G004082P06LogY ^ 2))))) + ((q11EdgeS002G004082P06LogK : Rat) * L2.lo))) = q11EdgeS002G004082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (745403327180 : Int) * 274877906944 = (186350831795 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G004082P06LogY * q11EdgeS002G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P06LogY) * q11EdgeS002G004082P06LogP6) / ((1 : Rat) - (q11EdgeS002G004082P06LogY ^ 2))))) + ((q11EdgeS002G004082P06LogUp - q11EdgeS002G004082P06LogDown) / q11EdgeS002G004082P06LogDown)) + ((q11EdgeS002G004082P06LogK : Rat) * L2.hi))) = q11EdgeS002G004082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G004082P06LogValue : QI := ⟨((372701663589 : Rat) / 549755813888), ((186350831795 : Rat) / 274877906944)⟩
theorem q11EdgeS002G004082P06LogValue_exact : logI q11EdgeS002G004082P06LogArgument = q11EdgeS002G004082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G004082P06LogArgument q11EdgeS002G004082P06LogK q11EdgeS002G004082P06LogPositive q11EdgeS002G004082P06LogValue q11EdgeS002G004082P06LogK_exact q11EdgeS002G004082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P06LogArgument = N3.frac (79457840215794965701149366762388900953121) (40337686969297077871785399324978025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40337686969297077871785399324978025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40337686969297077871785399324978024999999 rfl
  have hInt7 : (0 : Int) * 40337686969297077871785399324978025000000 < (79457840215794965701149366762388900953121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79457840215794965701149366762388900953120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G004082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082P06LogPositive.lo = N3.frac (372701663589) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G004082P06LogPositive.hi = N3.frac (186350831795) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G004082P06LogValue.lo = N3.frac (372701663589) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G004082P06LogValue.hi = N3.frac (186350831795) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (372701663589 : Int) * 549755813888 = (372701663589 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G004082P06LogPositive.lo = q11EdgeS002G004082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (186350831795 : Int) * 274877906944 = (186350831795 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G004082P06LogPositive.hi = q11EdgeS002G004082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G004082P06AtanMagnitude : Rat := ((280311021892202767761 : Rat) / 29724925930000000000)
def q11EdgeS002G004082P06AtanReduced : Rat := ((29724925930000000000 : Rat) / 280311021892202767761)
def q11EdgeS002G004082P06AtanRatio : Rat := ((29724925930000000000 : Rat) / 280311021892202767761)
def q11EdgeS002G004082P06AtanDown : Rat := ((58297567955 : Rat) / 549755813888)
def q11EdgeS002G004082P06AtanUp : Rat := ((116595135911 : Rat) / 1099511627776)
def q11EdgeS002G004082P06AtanIndex : Nat := 0
theorem q11EdgeS002G004082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G004082P06AtanArgument = q11EdgeS002G004082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G004082P06AtanArgument = N3.frac (280311021892202767761) (29724925930000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt5 : (0 : Int) * 29724925930000000000 ≤ (280311021892202767761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280311021892202767761 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G004082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G004082P06AtanMagnitude = N3.frac (280311021892202767761) (29724925930000000000) := rfl
  have hInt8 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (280311021892202767761 : Int) * 29724925930000000000 = (280311021892202767761 : Int) * 29724925930000000000 := rfl
  have hBridge11 : q11EdgeS002G004082P06AtanArgument = q11EdgeS002G004082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G004082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G004082P06AtanMagnitude = q11EdgeS002G004082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G004082P06AtanMagnitude = N3.frac (280311021892202767761) (29724925930000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt5 : (1 : Int) * 29724925930000000000 < (280311021892202767761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250586095962202767760 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G004082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (280311021892202767761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (280311021892202767761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 29724925930000000000 * (280311021892202767761 : Int) = (29724925930000000000 : Int) * 1 * (280311021892202767761 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G004082P06AtanMagnitude) = N3.frac (29724925930000000000) (280311021892202767761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G004082P06AtanReduced = N3.frac (29724925930000000000) (280311021892202767761) := rfl
  have hInt14 : (280311021892202767761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (280311021892202767761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29724925930000000000 : Int) * 280311021892202767761 = (29724925930000000000 : Int) * 280311021892202767761 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G004082P06AtanMagnitude) = q11EdgeS002G004082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G004082P06AtanIndex_exact : atIdx q11EdgeS002G004082P06AtanReduced = q11EdgeS002G004082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G004082P06AtanReduced = N3.frac (29724925930000000000) (280311021892202767761) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (280311021892202767761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280311021892202767760 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (29724925930000000000 : Int) * 8 < (1 : Int) * 280311021892202767761 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42511614452202767760 rfl
  have hBridge13 : q11EdgeS002G004082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G004082P06AtanIndex]
theorem q11EdgeS002G004082P06AtanRatio_exact : (q11EdgeS002G004082P06AtanReduced - (q11EdgeS002G004082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G004082P06AtanReduced * ((q11EdgeS002G004082P06AtanIndex : Rat) / 4)) = q11EdgeS002G004082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G004082P06AtanReduced = N3.frac (29724925930000000000) (280311021892202767761) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G004082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G004082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G004082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G004082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (280311021892202767761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (280311021892202767761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((29724925930000000000 : Int) * 1 - (0 : Int) * 280311021892202767761) * (280311021892202767761 : Int) = (29724925930000000000 : Int) * 280311021892202767761 * 1 := rfl
  have hBridge16 : (q11EdgeS002G004082P06AtanReduced - ((q11EdgeS002G004082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (29724925930000000000) (280311021892202767761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (280311021892202767761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29724925930000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 280311021892202767761 * 1 := rfl
  have hBridge22 : (q11EdgeS002G004082P06AtanReduced * ((q11EdgeS002G004082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G004082P06AtanReduced * ((q11EdgeS002G004082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (280311021892202767761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (280311021892202767761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (29724925930000000000 : Int) * 1 * (280311021892202767761 : Int) = (29724925930000000000 : Int) * 280311021892202767761 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082P06AtanReduced - ((q11EdgeS002G004082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082P06AtanReduced * ((q11EdgeS002G004082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (29724925930000000000) (280311021892202767761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G004082P06AtanRatio = N3.frac (29724925930000000000) (280311021892202767761) := rfl
  have hInt35 : (280311021892202767761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (280311021892202767761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (29724925930000000000 : Int) * 280311021892202767761 = (29724925930000000000 : Int) * 280311021892202767761 := rfl
  have hBridge38 : ((q11EdgeS002G004082P06AtanReduced - ((q11EdgeS002G004082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082P06AtanReduced * ((q11EdgeS002G004082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G004082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G004082P06AtanDown_exact : rdn q11EdgeS002G004082P06AtanRatio = q11EdgeS002G004082P06AtanDown := by
  have hBridge1 : q11EdgeS002G004082P06AtanRatio = N3.frac (29724925930000000000) (280311021892202767761) := rfl
  have hInt2 : 0 < (280311021892202767761 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (116595135910 : Int) * 280311021892202767761 ≤ (29724925930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222963555308038602490 rfl
  have hInt4 : (29724925930000000000 : Int) * 1099511627776 < ((116595135910 : Int)+1) * 280311021892202767761 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57347466584164165270 rfl
  have hBridge5 : (rdn q11EdgeS002G004082P06AtanRatio) = N3.frac (116595135910) 1099511627776 := root129_rdn_cert (116595135910 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082P06AtanDown = N3.frac (58297567955) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116595135910 : Int) * 549755813888 = (58297567955 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G004082P06AtanRatio) = q11EdgeS002G004082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G004082P06AtanUp_exact : rup q11EdgeS002G004082P06AtanRatio = q11EdgeS002G004082P06AtanUp := by
  have hBridge1 : q11EdgeS002G004082P06AtanRatio = N3.frac (29724925930000000000) (280311021892202767761) := rfl
  have hInt2 : 0 < (280311021892202767761 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((116595135911 : Int)-1) * 280311021892202767761 < (29724925930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222963555308038602489 rfl
  have hInt4 : (29724925930000000000 : Int) * 1099511627776 ≤ (116595135911 : Int) * 280311021892202767761 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57347466584164165271 rfl
  have hBridge5 : (rup q11EdgeS002G004082P06AtanRatio) = N3.frac (116595135911) 1099511627776 := root129_rup_cert (116595135911 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082P06AtanUp = N3.frac (116595135911) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116595135911 : Int) * 1099511627776 = (116595135911 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G004082P06AtanRatio) = q11EdgeS002G004082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G004082P06AtanH0 : Rat := ((158277378863027555895587854890001922141107875124020204832062057464169242674948534089532698266787858738746995814666030587 : Rat) / (63 * 2 ^ 390))
def q11EdgeS002G004082P06AtanH1 : Rat := ((174044901376710312831400152338306288711977351931938843407953657938391811236899431766152426920381 : Rat) / (63 * 2 ^ 312))
def q11EdgeS002G004082P06AtanH2 : Rat := ((1725391256704705011659616966652192346318490738388865687697690616553038967 : Rat) / (315 * 2 ^ 234))
def q11EdgeS002G004082P06AtanH3 : Rat := ((814970663648484003600750109261012090926412762349 : Rat) / (63 * 2 ^ 156))
def q11EdgeS002G004082P06AtanH4 : Rat := ((299450776915910876773069 : Rat) / (9 * 2 ^ 78))
def q11EdgeS002G004082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082P06AtanP1 : Rat := ((3398606429467842882025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G004082P06AtanP2 : Rat := ((11550525662420159694442984039711458068100625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G004082P06AtanP3 : Rat := ((39255690780034469651550970879216701725390389535913260117703765625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G004082P06AtanP4 : Rat := ((133414643078226668909780066061921668695406760321290562181096376424514223560195125390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G004082P06AtanP5 : Rat := ((453423863750818597998087235803058666137921783990256530834079398763194672114351420858046104862231253916015625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G004082P06AtanP6 : Rat := ((1541009258617683268365159708643509188435974307444552722617970096837542044231433977991543257461069286952773764593551442304931640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G004082P06AtanH6_exact : hsum (-q11EdgeS002G004082P06AtanDown ^ 2) 6 0 = q11EdgeS002G004082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G004082P06AtanDown = N3.frac (58297567955) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58297567955 : Int) * (58297567955 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3398606429467842882025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanDown) = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P06AtanDown ^ 2) = (q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanDown) := pow_two q11EdgeS002G004082P06AtanDown
  have hBridge8 : (q11EdgeS002G004082P06AtanDown ^ 2) = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P06AtanDown ^ 2)) = N3.frac (-3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G004082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G004082P06AtanH5_exact : hsum (-q11EdgeS002G004082P06AtanDown ^ 2) 5 1 = q11EdgeS002G004082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G004082P06AtanDown = N3.frac (58297567955) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58297567955 : Int) * (58297567955 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3398606429467842882025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanDown) = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P06AtanDown ^ 2) = (q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanDown) := pow_two q11EdgeS002G004082P06AtanDown
  have hBridge8 : (q11EdgeS002G004082P06AtanDown ^ 2) = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P06AtanDown ^ 2)) = N3.frac (-3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3398606429467842882025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P06AtanDown ^ 2)) * q11EdgeS002G004082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082P06AtanDown ^ 2)) * q11EdgeS002G004082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082P06AtanDown ^ 2)) * q11EdgeS002G004082P06AtanH6)) = q11EdgeS002G004082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P06AtanDown ^ 2) 5 0 q11EdgeS002G004082P06AtanH6 q11EdgeS002G004082P06AtanH5 q11EdgeS002G004082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_aaea455f8eb86cef : q11EdgeS002G004082P06AtanH4 = N3.frac (299450776915910876773069) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G004082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P06AtanH4_exact : hsum (-q11EdgeS002G004082P06AtanDown ^ 2) 4 2 = q11EdgeS002G004082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G004082P06AtanDown = N3.frac (58297567955) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58297567955 : Int) * (58297567955 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3398606429467842882025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanDown) = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P06AtanDown ^ 2) = (q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanDown) := pow_two q11EdgeS002G004082P06AtanDown
  have hBridge8 : (q11EdgeS002G004082P06AtanDown ^ 2) = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P06AtanDown ^ 2)) = N3.frac (-3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P06AtanH4 = N3.frac (299450776915910876773069) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_aaea455f8eb86cef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-3398606429467842882025 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-308964220860712989275 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P06AtanDown ^ 2)) * q11EdgeS002G004082P06AtanH5) = N3.frac (-308964220860712989275) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-308964220860712989275 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (299450776915910876773069 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082P06AtanDown ^ 2)) * q11EdgeS002G004082P06AtanH5)) = N3.frac (299450776915910876773069) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (299450776915910876773069 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (299450776915910876773069 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082P06AtanDown ^ 2)) * q11EdgeS002G004082P06AtanH5)) = q11EdgeS002G004082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P06AtanDown ^ 2) 4 1 q11EdgeS002G004082P06AtanH5 q11EdgeS002G004082P06AtanH4 q11EdgeS002G004082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_33b00cf448d4a934 : q11EdgeS002G004082P06AtanH3 = N3.frac (814970663648484003600750109261012090926412762349) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G004082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P06AtanH3_exact : hsum (-q11EdgeS002G004082P06AtanDown ^ 2) 3 3 = q11EdgeS002G004082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G004082P06AtanDown = N3.frac (58297567955) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58297567955 : Int) * (58297567955 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3398606429467842882025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanDown) = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P06AtanDown ^ 2) = (q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanDown) := pow_two q11EdgeS002G004082P06AtanDown
  have hBridge8 : (q11EdgeS002G004082P06AtanDown ^ 2) = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P06AtanDown ^ 2)) = N3.frac (-3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P06AtanH3 = N3.frac (814970663648484003600750109261012090926412762349) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_33b00cf448d4a934
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P06AtanH4 = N3.frac (299450776915910876773069) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_aaea455f8eb86cef
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-3398606429467842882025 : Int) * (299450776915910876773069 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-1017715335735555412688944163128158232864184725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P06AtanDown ^ 2)) * q11EdgeS002G004082P06AtanH4) = N3.frac (-1017715335735555412688944163128158232864184725) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-1017715335735555412688944163128158232864184725 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (814970663648484003600750109261012090926412762349 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082P06AtanDown ^ 2)) * q11EdgeS002G004082P06AtanH4)) = N3.frac (814970663648484003600750109261012090926412762349) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (814970663648484003600750109261012090926412762349 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (814970663648484003600750109261012090926412762349 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082P06AtanDown ^ 2)) * q11EdgeS002G004082P06AtanH4)) = q11EdgeS002G004082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P06AtanDown ^ 2) 3 2 q11EdgeS002G004082P06AtanH4 q11EdgeS002G004082P06AtanH3 q11EdgeS002G004082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_64e6d2c4409548d6 : q11EdgeS002G004082P06AtanH2 = N3.frac (1725391256704705011659616966652192346318490738388865687697690616553038967) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G004082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P06AtanH2_exact : hsum (-q11EdgeS002G004082P06AtanDown ^ 2) 2 4 = q11EdgeS002G004082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G004082P06AtanDown = N3.frac (58297567955) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58297567955 : Int) * (58297567955 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3398606429467842882025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanDown) = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P06AtanDown ^ 2) = (q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanDown) := pow_two q11EdgeS002G004082P06AtanDown
  have hBridge8 : (q11EdgeS002G004082P06AtanDown ^ 2) = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P06AtanDown ^ 2)) = N3.frac (-3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P06AtanH2 = N3.frac (1725391256704705011659616966652192346318490738388865687697690616553038967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_64e6d2c4409548d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P06AtanH3 = N3.frac (814970663648484003600750109261012090926412762349) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_33b00cf448d4a934
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-3398606429467842882025 : Int) * (814970663648484003600750109261012090926412762349 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-2769764537303412554788302128323613539837744519614344840653097568876725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P06AtanDown ^ 2)) * q11EdgeS002G004082P06AtanH3) = N3.frac (-2769764537303412554788302128323613539837744519614344840653097568876725) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-2769764537303412554788302128323613539837744519614344840653097568876725 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1725391256704705011659616966652192346318490738388865687697690616553038967 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082P06AtanDown ^ 2)) * q11EdgeS002G004082P06AtanH3)) = N3.frac (1725391256704705011659616966652192346318490738388865687697690616553038967) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1725391256704705011659616966652192346318490738388865687697690616553038967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1725391256704705011659616966652192346318490738388865687697690616553038967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082P06AtanDown ^ 2)) * q11EdgeS002G004082P06AtanH3)) = q11EdgeS002G004082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P06AtanDown ^ 2) 2 3 q11EdgeS002G004082P06AtanH3 q11EdgeS002G004082P06AtanH2 q11EdgeS002G004082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0417bd431573a17a : q11EdgeS002G004082P06AtanH1 = N3.frac (174044901376710312831400152338306288711977351931938843407953657938391811236899431766152426920381) (((63 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G004082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P06AtanH1_exact : hsum (-q11EdgeS002G004082P06AtanDown ^ 2) 1 5 = q11EdgeS002G004082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G004082P06AtanDown = N3.frac (58297567955) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58297567955 : Int) * (58297567955 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3398606429467842882025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanDown) = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P06AtanDown ^ 2) = (q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanDown) := pow_two q11EdgeS002G004082P06AtanDown
  have hBridge8 : (q11EdgeS002G004082P06AtanDown ^ 2) = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P06AtanDown ^ 2)) = N3.frac (-3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P06AtanH1 = N3.frac (174044901376710312831400152338306288711977351931938843407953657938391811236899431766152426920381) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0417bd431573a17a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P06AtanH2 = N3.frac (1725391256704705011659616966652192346318490738388865687697690616553038967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_64e6d2c4409548d6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-3398606429467842882025 : Int) * (1725391256704705011659616966652192346318490738388865687697690616553038967 : Int) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (-1172785163676842365066471995914783189025753417630329126764598953274650643543738352918681773635 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P06AtanDown ^ 2)) * q11EdgeS002G004082P06AtanH2) = N3.frac (-1172785163676842365066471995914783189025753417630329126764598953274650643543738352918681773635) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 312 : Nat) : Int) + (-1172785163676842365066471995914783189025753417630329126764598953274650643543738352918681773635 : Int) * 3) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (174044901376710312831400152338306288711977351931938843407953657938391811236899431766152426920381 : Int) * 3 * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082P06AtanDown ^ 2)) * q11EdgeS002G004082P06AtanH2)) = N3.frac (174044901376710312831400152338306288711977351931938843407953657938391811236899431766152426920381) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (174044901376710312831400152338306288711977351931938843407953657938391811236899431766152426920381 : Int) * ((63 * 2 ^ 312 : Nat) : Int) = (174044901376710312831400152338306288711977351931938843407953657938391811236899431766152426920381 : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082P06AtanDown ^ 2)) * q11EdgeS002G004082P06AtanH2)) = q11EdgeS002G004082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P06AtanDown ^ 2) 1 4 q11EdgeS002G004082P06AtanH2 q11EdgeS002G004082P06AtanH1 q11EdgeS002G004082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_002f348d4ca99ae8 : q11EdgeS002G004082P06AtanH0 = N3.frac (158277378863027555895587854890001922141107875124020204832062057464169242674948534089532698266787858738746995814666030587) (((63 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G004082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P06AtanH0_exact : hsum (-q11EdgeS002G004082P06AtanDown ^ 2) 0 6 = q11EdgeS002G004082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G004082P06AtanDown = N3.frac (58297567955) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58297567955 : Int) * (58297567955 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3398606429467842882025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanDown) = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P06AtanDown ^ 2) = (q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanDown) := pow_two q11EdgeS002G004082P06AtanDown
  have hBridge8 : (q11EdgeS002G004082P06AtanDown ^ 2) = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P06AtanDown ^ 2)) = N3.frac (-3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P06AtanH0 = N3.frac (158277378863027555895587854890001922141107875124020204832062057464169242674948534089532698266787858738746995814666030587) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_002f348d4ca99ae8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P06AtanH1 = N3.frac (174044901376710312831400152338306288711977351931938843407953657938391811236899431766152426920381) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0417bd431573a17a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-3398606429467842882025 : Int) * (174044901376710312831400152338306288711977351931938843407953657938391811236899431766152426920381 : Int) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (-591510120834984288321234793777128720973633614496476133105461541749507507728219095689623272908121124985328242251051525 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P06AtanDown ^ 2)) * q11EdgeS002G004082P06AtanH1) = N3.frac (-591510120834984288321234793777128720973633614496476133105461541749507507728219095689623272908121124985328242251051525) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 390 : Nat) : Int) + (-591510120834984288321234793777128720973633614496476133105461541749507507728219095689623272908121124985328242251051525 : Int) * 1) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (158277378863027555895587854890001922141107875124020204832062057464169242674948534089532698266787858738746995814666030587 : Int) * 1 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082P06AtanDown ^ 2)) * q11EdgeS002G004082P06AtanH1)) = N3.frac (158277378863027555895587854890001922141107875124020204832062057464169242674948534089532698266787858738746995814666030587) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (158277378863027555895587854890001922141107875124020204832062057464169242674948534089532698266787858738746995814666030587 : Int) * ((63 * 2 ^ 390 : Nat) : Int) = (158277378863027555895587854890001922141107875124020204832062057464169242674948534089532698266787858738746995814666030587 : Int) * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082P06AtanDown ^ 2)) * q11EdgeS002G004082P06AtanH1)) = q11EdgeS002G004082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P06AtanDown ^ 2) 0 5 q11EdgeS002G004082P06AtanH1 q11EdgeS002G004082P06AtanH0 q11EdgeS002G004082P06AtanH1_exact hBridge33
theorem q11EdgeS002G004082P06AtanP0_exact : (q11EdgeS002G004082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G004082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G004082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_77dddef3255a1ee9 : q11EdgeS002G004082P06AtanP1 = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G004082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P06AtanP1_exact : (q11EdgeS002G004082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G004082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G004082P06AtanP1 = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_77dddef3255a1ee9
  have hBridge2 : q11EdgeS002G004082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082P06AtanDown = N3.frac (58297567955) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58297567955 : Int) * (58297567955 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3398606429467842882025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanDown) = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P06AtanDown ^ 2) = (q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanDown) := pow_two q11EdgeS002G004082P06AtanDown
  have hBridge10 : (q11EdgeS002G004082P06AtanDown ^ 2) = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3398606429467842882025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3398606429467842882025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P06AtanP0 * (q11EdgeS002G004082P06AtanDown ^ 2)) = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3398606429467842882025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3398606429467842882025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P06AtanP0 * (q11EdgeS002G004082P06AtanDown ^ 2)) = q11EdgeS002G004082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P06AtanDown ^ 2) 0 q11EdgeS002G004082P06AtanP0 q11EdgeS002G004082P06AtanP1 q11EdgeS002G004082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_beceb0cf373ad2d9 : q11EdgeS002G004082P06AtanP2 = N3.frac (11550525662420159694442984039711458068100625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G004082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P06AtanP2_exact : (q11EdgeS002G004082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G004082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G004082P06AtanP2 = N3.frac (11550525662420159694442984039711458068100625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_beceb0cf373ad2d9
  have hBridge2 : q11EdgeS002G004082P06AtanP1 = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_77dddef3255a1ee9
  have hBridge3 : q11EdgeS002G004082P06AtanDown = N3.frac (58297567955) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58297567955 : Int) * (58297567955 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3398606429467842882025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanDown) = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P06AtanDown ^ 2) = (q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanDown) := pow_two q11EdgeS002G004082P06AtanDown
  have hBridge10 : (q11EdgeS002G004082P06AtanDown ^ 2) = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3398606429467842882025 : Int) * (3398606429467842882025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (11550525662420159694442984039711458068100625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P06AtanP1 * (q11EdgeS002G004082P06AtanDown ^ 2)) = N3.frac (11550525662420159694442984039711458068100625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11550525662420159694442984039711458068100625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (11550525662420159694442984039711458068100625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P06AtanP1 * (q11EdgeS002G004082P06AtanDown ^ 2)) = q11EdgeS002G004082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P06AtanDown ^ 2) 1 q11EdgeS002G004082P06AtanP1 q11EdgeS002G004082P06AtanP2 q11EdgeS002G004082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_61c29722ee2adc9d : q11EdgeS002G004082P06AtanP3 = N3.frac (39255690780034469651550970879216701725390389535913260117703765625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G004082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P06AtanP3_exact : (q11EdgeS002G004082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G004082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G004082P06AtanP3 = N3.frac (39255690780034469651550970879216701725390389535913260117703765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_61c29722ee2adc9d
  have hBridge2 : q11EdgeS002G004082P06AtanP2 = N3.frac (11550525662420159694442984039711458068100625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_beceb0cf373ad2d9
  have hBridge3 : q11EdgeS002G004082P06AtanDown = N3.frac (58297567955) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58297567955 : Int) * (58297567955 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3398606429467842882025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanDown) = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P06AtanDown ^ 2) = (q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanDown) := pow_two q11EdgeS002G004082P06AtanDown
  have hBridge10 : (q11EdgeS002G004082P06AtanDown ^ 2) = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11550525662420159694442984039711458068100625 : Int) * (3398606429467842882025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (39255690780034469651550970879216701725390389535913260117703765625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P06AtanP2 * (q11EdgeS002G004082P06AtanDown ^ 2)) = N3.frac (39255690780034469651550970879216701725390389535913260117703765625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39255690780034469651550970879216701725390389535913260117703765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (39255690780034469651550970879216701725390389535913260117703765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P06AtanP2 * (q11EdgeS002G004082P06AtanDown ^ 2)) = q11EdgeS002G004082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P06AtanDown ^ 2) 2 q11EdgeS002G004082P06AtanP2 q11EdgeS002G004082P06AtanP3 q11EdgeS002G004082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_749cc65c8f77771f : q11EdgeS002G004082P06AtanP4 = N3.frac (133414643078226668909780066061921668695406760321290562181096376424514223560195125390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G004082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P06AtanP4_exact : (q11EdgeS002G004082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G004082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G004082P06AtanP4 = N3.frac (133414643078226668909780066061921668695406760321290562181096376424514223560195125390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_749cc65c8f77771f
  have hBridge2 : q11EdgeS002G004082P06AtanP3 = N3.frac (39255690780034469651550970879216701725390389535913260117703765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_61c29722ee2adc9d
  have hBridge3 : q11EdgeS002G004082P06AtanDown = N3.frac (58297567955) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58297567955 : Int) * (58297567955 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3398606429467842882025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanDown) = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P06AtanDown ^ 2) = (q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanDown) := pow_two q11EdgeS002G004082P06AtanDown
  have hBridge10 : (q11EdgeS002G004082P06AtanDown ^ 2) = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39255690780034469651550970879216701725390389535913260117703765625 : Int) * (3398606429467842882025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (133414643078226668909780066061921668695406760321290562181096376424514223560195125390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P06AtanP3 * (q11EdgeS002G004082P06AtanDown ^ 2)) = N3.frac (133414643078226668909780066061921668695406760321290562181096376424514223560195125390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133414643078226668909780066061921668695406760321290562181096376424514223560195125390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (133414643078226668909780066061921668695406760321290562181096376424514223560195125390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P06AtanP3 * (q11EdgeS002G004082P06AtanDown ^ 2)) = q11EdgeS002G004082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P06AtanDown ^ 2) 3 q11EdgeS002G004082P06AtanP3 q11EdgeS002G004082P06AtanP4 q11EdgeS002G004082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f98f9a07afb83af2 : q11EdgeS002G004082P06AtanP5 = N3.frac (453423863750818597998087235803058666137921783990256530834079398763194672114351420858046104862231253916015625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G004082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P06AtanP5_exact : (q11EdgeS002G004082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G004082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G004082P06AtanP5 = N3.frac (453423863750818597998087235803058666137921783990256530834079398763194672114351420858046104862231253916015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f98f9a07afb83af2
  have hBridge2 : q11EdgeS002G004082P06AtanP4 = N3.frac (133414643078226668909780066061921668695406760321290562181096376424514223560195125390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_749cc65c8f77771f
  have hBridge3 : q11EdgeS002G004082P06AtanDown = N3.frac (58297567955) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58297567955 : Int) * (58297567955 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3398606429467842882025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanDown) = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P06AtanDown ^ 2) = (q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanDown) := pow_two q11EdgeS002G004082P06AtanDown
  have hBridge10 : (q11EdgeS002G004082P06AtanDown ^ 2) = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (133414643078226668909780066061921668695406760321290562181096376424514223560195125390625 : Int) * (3398606429467842882025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (453423863750818597998087235803058666137921783990256530834079398763194672114351420858046104862231253916015625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P06AtanP4 * (q11EdgeS002G004082P06AtanDown ^ 2)) = N3.frac (453423863750818597998087235803058666137921783990256530834079398763194672114351420858046104862231253916015625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (453423863750818597998087235803058666137921783990256530834079398763194672114351420858046104862231253916015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (453423863750818597998087235803058666137921783990256530834079398763194672114351420858046104862231253916015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P06AtanP4 * (q11EdgeS002G004082P06AtanDown ^ 2)) = q11EdgeS002G004082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P06AtanDown ^ 2) 4 q11EdgeS002G004082P06AtanP4 q11EdgeS002G004082P06AtanP5 q11EdgeS002G004082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_227574e52a90920a : q11EdgeS002G004082P06AtanP6 = N3.frac (1541009258617683268365159708643509188435974307444552722617970096837542044231433977991543257461069286952773764593551442304931640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G004082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P06AtanP6_exact : (q11EdgeS002G004082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G004082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G004082P06AtanP6 = N3.frac (1541009258617683268365159708643509188435974307444552722617970096837542044231433977991543257461069286952773764593551442304931640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_227574e52a90920a
  have hBridge2 : q11EdgeS002G004082P06AtanP5 = N3.frac (453423863750818597998087235803058666137921783990256530834079398763194672114351420858046104862231253916015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f98f9a07afb83af2
  have hBridge3 : q11EdgeS002G004082P06AtanDown = N3.frac (58297567955) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58297567955 : Int) * (58297567955 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3398606429467842882025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanDown) = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P06AtanDown ^ 2) = (q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanDown) := pow_two q11EdgeS002G004082P06AtanDown
  have hBridge10 : (q11EdgeS002G004082P06AtanDown ^ 2) = N3.frac (3398606429467842882025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (453423863750818597998087235803058666137921783990256530834079398763194672114351420858046104862231253916015625 : Int) * (3398606429467842882025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1541009258617683268365159708643509188435974307444552722617970096837542044231433977991543257461069286952773764593551442304931640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P06AtanP5 * (q11EdgeS002G004082P06AtanDown ^ 2)) = N3.frac (1541009258617683268365159708643509188435974307444552722617970096837542044231433977991543257461069286952773764593551442304931640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1541009258617683268365159708643509188435974307444552722617970096837542044231433977991543257461069286952773764593551442304931640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1541009258617683268365159708643509188435974307444552722617970096837542044231433977991543257461069286952773764593551442304931640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P06AtanP5 * (q11EdgeS002G004082P06AtanDown ^ 2)) = q11EdgeS002G004082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P06AtanDown ^ 2) 5 q11EdgeS002G004082P06AtanP5 q11EdgeS002G004082P06AtanP6 q11EdgeS002G004082P06AtanP5_exact hBridge19
def q11EdgeS002G004082P06AtanSeries : QI := ⟨((36253697025079169443802757837974666379986771417405525874516026052661986485860871710973576783084885921066879226031128264990400658729085666923433729471096995 : Rat) / (819 * 2 ^ 507)), ((36253697025402587557858807480606214872573473245956720900554896003443080982966991892831098772060792866863371101800568497040914590810733742876540487975229277 : Rat) / (819 * 2 ^ 507))⟩
def q11EdgeS002G004082P06AtanShifted : QI := ⟨((36253697025079169443802757837974666379986771417405525874516026052661986485860871710973576783084885921066879226031128264990400658729085666923433729471096995 : Rat) / (819 * 2 ^ 507)), ((36253697025402587557858807480606214872573473245956720900554896003443080982966991892831098772060792866863371101800568497040914590810733742876540487975229277 : Rat) / (819 * 2 ^ 507))⟩
def q11EdgeS002G004082P06AtanPositive : QI := ⟨((47948324161932327538721198051165438924057930986760306522310156558559730708890799715273259215948819597808596743979403224438481926127115988753722973379637142994032248162611 : Rat) / (78105926513671875 * 2 ^ 507)), ((47948324161963171093768407796922197634458780838372430907921189525710898324510619564798595622627914023056180774832959490752294439138471385288957241157578233541864039184077 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS002G004082P06AtanValue : QI := ⟨((805473902115 : Rat) / 549755813888), ((201368475529 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_17af3580feb2867a : q11EdgeS002G004082P06AtanSeries.lo = N3.frac (36253697025079169443802757837974666379986771417405525874516026052661986485860871710973576783084885921066879226031128264990400658729085666923433729471096995) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G004082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f298c667da48a0b9 : q11EdgeS002G004082P06AtanSeries.hi = N3.frac (36253697025402587557858807480606214872573473245956720900554896003443080982966991892831098772060792866863371101800568497040914590810733742876540487975229277) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G004082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P06AtanSeries_exact : atser q11EdgeS002G004082P06AtanRatio = q11EdgeS002G004082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G004082P06AtanRatio q11EdgeS002G004082P06AtanDown q11EdgeS002G004082P06AtanUp q11EdgeS002G004082P06AtanH0 q11EdgeS002G004082P06AtanP6 q11EdgeS002G004082P06AtanSeries
    q11EdgeS002G004082P06AtanDown_exact q11EdgeS002G004082P06AtanUp_exact q11EdgeS002G004082P06AtanH0_exact q11EdgeS002G004082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P06AtanDown = N3.frac (58297567955) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G004082P06AtanUp = N3.frac (116595135911) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G004082P06AtanH0 = N3.frac (158277378863027555895587854890001922141107875124020204832062057464169242674948534089532698266787858738746995814666030587) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_002f348d4ca99ae8
  have hBridge7 : q11EdgeS002G004082P06AtanP6 = N3.frac (1541009258617683268365159708643509188435974307444552722617970096837542044231433977991543257461069286952773764593551442304931640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_227574e52a90920a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (58297567955 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58297567955 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G004082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (58297567955 : Int) * (158277378863027555895587854890001922141107875124020204832062057464169242674948534089532698266787858738746995814666030587 : Int) * (((63 * 2 ^ 429 : Nat) : Int) : Int) = (9227186250006629576860593855122566106101855449028221943990157157794521402463698142212166531402575914391043580057593503775741039585 : Int) * 549755813888 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanH0) = N3.frac (9227186250006629576860593855122566106101855449028221943990157157794521402463698142212166531402575914391043580057593503775741039585) (((63 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (58297567955 : Int) * (1541009258617683268365159708643509188435974307444552722617970096837542044231433977991543257461069286952773764593551442304931640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (89837091973548559702184399869072977782513112354882874741401377224544537918751638079057967467158747523092723417133738162560014150965576171875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanP6) = N3.frac (89837091973548559702184399869072977782513112354882874741401377224544537918751638079057967467158747523092723417133738162560014150965576171875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (89837091973548559702184399869072977782513112354882874741401377224544537918751638079057967467158747523092723417133738162560014150965576171875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (89837091973548559702184399869072977782513112354882874741401377224544537918751638079057967467158747523092723417133738162560014150965576171875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanP6) / (13 : Rat)) = N3.frac (89837091973548559702184399869072977782513112354882874741401377224544537918751638079057967467158747523092723417133738162560014150965576171875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((9227186250006629576860593855122566106101855449028221943990157157794521402463698142212166531402575914391043580057593503775741039585 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (89837091973548559702184399869072977782513112354882874741401377224544537918751638079057967467158747523092723417133738162560014150965576171875 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (36253697025079169443802757837974666379986771417405525874516026052661986485860871710973576783084885921066879226031128264990400658729085666923433729471096995 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanH0) - ((q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanP6) / (13 : Rat))) = N3.frac (36253697025079169443802757837974666379986771417405525874516026052661986485860871710973576783084885921066879226031128264990400658729085666923433729471096995) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((9227186250006629576860593855122566106101855449028221943990157157794521402463698142212166531402575914391043580057593503775741039585 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (89837091973548559702184399869072977782513112354882874741401377224544537918751638079057967467158747523092723417133738162560014150965576171875 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (36253697025090488917391424956497141614370274612606122526672741294879403059391164322751339489482847224967741228219037948140959509737568228706455392068753245 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanH0) + ((q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanP6) / (13 : Rat))) = N3.frac (36253697025090488917391424956497141614370274612606122526672741294879403059391164322751339489482847224967741228219037948140959509737568228706455392068753245) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((116595135911 : Int) * 549755813888 - (58297567955 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G004082P06AtanUp - q11EdgeS002G004082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((36253697025090488917391424956497141614370274612606122526672741294879403059391164322751339489482847224967741228219037948140959509737568228706455392068753245 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 507 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (36253697025402587557858807480606214872573473245956720900554896003443080982966991892831098772060792866863371101800568497040914590810733742876540487975229277 : Int) * ((819 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanH0) + ((q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G004082P06AtanUp - q11EdgeS002G004082P06AtanDown)) = N3.frac (36253697025402587557858807480606214872573473245956720900554896003443080982966991892831098772060792866863371101800568497040914590810733742876540487975229277) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G004082P06AtanSeries.lo = N3.frac (36253697025079169443802757837974666379986771417405525874516026052661986485860871710973576783084885921066879226031128264990400658729085666923433729471096995) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_17af3580feb2867a
  have hBridge52 : q11EdgeS002G004082P06AtanSeries.hi = N3.frac (36253697025402587557858807480606214872573473245956720900554896003443080982966991892831098772060792866863371101800568497040914590810733742876540487975229277) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f298c667da48a0b9
  have hInt53 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (36253697025079169443802757837974666379986771417405525874516026052661986485860871710973576783084885921066879226031128264990400658729085666923433729471096995 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (36253697025079169443802757837974666379986771417405525874516026052661986485860871710973576783084885921066879226031128264990400658729085666923433729471096995 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanH0) - ((q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanP6) / (13 : Rat))) = q11EdgeS002G004082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (36253697025402587557858807480606214872573473245956720900554896003443080982966991892831098772060792866863371101800568497040914590810733742876540487975229277 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (36253697025402587557858807480606214872573473245956720900554896003443080982966991892831098772060792866863371101800568497040914590810733742876540487975229277 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanH0) + ((q11EdgeS002G004082P06AtanDown * q11EdgeS002G004082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G004082P06AtanUp - q11EdgeS002G004082P06AtanDown)) = q11EdgeS002G004082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_07ebfbd1be021397 : q11EdgeS002G004082P06AtanShifted.lo = N3.frac (36253697025079169443802757837974666379986771417405525874516026052661986485860871710973576783084885921066879226031128264990400658729085666923433729471096995) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G004082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_530f59888358d61b : q11EdgeS002G004082P06AtanShifted.hi = N3.frac (36253697025402587557858807480606214872573473245956720900554896003443080982966991892831098772060792866863371101800568497040914590810733742876540487975229277) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G004082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P06AtanShifted_exact : atanS q11EdgeS002G004082P06AtanReduced = q11EdgeS002G004082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G004082P06AtanReduced q11EdgeS002G004082P06AtanRatio q11EdgeS002G004082P06AtanIndex q11EdgeS002G004082P06AtanSeries q11EdgeS002G004082P06AtanShifted
    q11EdgeS002G004082P06AtanIndex_exact q11EdgeS002G004082P06AtanRatio_exact q11EdgeS002G004082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P06AtanSeries.lo = N3.frac (36253697025079169443802757837974666379986771417405525874516026052661986485860871710973576783084885921066879226031128264990400658729085666923433729471096995) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_17af3580feb2867a
  have hBridge5 : q11EdgeS002G004082P06AtanSeries.hi = N3.frac (36253697025402587557858807480606214872573473245956720900554896003443080982966991892831098772060792866863371101800568497040914590810733742876540487975229277) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f298c667da48a0b9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt8 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt9 : ((0 : Int) * ((819 * 2 ^ 507 : Nat) : Int) + (36253697025079169443802757837974666379986771417405525874516026052661986485860871710973576783084885921066879226031128264990400658729085666923433729471096995 : Int) * 1) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (36253697025079169443802757837974666379986771417405525874516026052661986485860871710973576783084885921066879226031128264990400658729085666923433729471096995 : Int) * 1 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G004082P06AtanSeries.lo) = N3.frac (36253697025079169443802757837974666379986771417405525874516026052661986485860871710973576783084885921066879226031128264990400658729085666923433729471096995) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt13 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt14 : ((0 : Int) * ((819 * 2 ^ 507 : Nat) : Int) + (36253697025402587557858807480606214872573473245956720900554896003443080982966991892831098772060792866863371101800568497040914590810733742876540487975229277 : Int) * 1) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (36253697025402587557858807480606214872573473245956720900554896003443080982966991892831098772060792866863371101800568497040914590810733742876540487975229277 : Int) * 1 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G004082P06AtanSeries.hi) = N3.frac (36253697025402587557858807480606214872573473245956720900554896003443080982966991892831098772060792866863371101800568497040914590810733742876540487975229277) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G004082P06AtanShifted.lo = N3.frac (36253697025079169443802757837974666379986771417405525874516026052661986485860871710973576783084885921066879226031128264990400658729085666923433729471096995) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_07ebfbd1be021397
  have hBridge17 : q11EdgeS002G004082P06AtanShifted.hi = N3.frac (36253697025402587557858807480606214872573473245956720900554896003443080982966991892831098772060792866863371101800568497040914590810733742876540487975229277) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_530f59888358d61b
  have hInt18 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt19 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt20 : (36253697025079169443802757837974666379986771417405525874516026052661986485860871710973576783084885921066879226031128264990400658729085666923433729471096995 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (36253697025079169443802757837974666379986771417405525874516026052661986485860871710973576783084885921066879226031128264990400658729085666923433729471096995 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G004082P06AtanSeries.lo) = q11EdgeS002G004082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt23 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt24 : (36253697025402587557858807480606214872573473245956720900554896003443080982966991892831098772060792866863371101800568497040914590810733742876540487975229277 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (36253697025402587557858807480606214872573473245956720900554896003443080982966991892831098772060792866863371101800568497040914590810733742876540487975229277 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G004082P06AtanSeries.hi) = q11EdgeS002G004082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G004082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_21361605508e5175 : q11EdgeS002G004082P06AtanPositive.lo = N3.frac (47948324161932327538721198051165438924057930986760306522310156558559730708890799715273259215948819597808596743979403224438481926127115988753722973379637142994032248162611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G004082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7962768d89d12a70 : q11EdgeS002G004082P06AtanPositive.hi = N3.frac (47948324161963171093768407796922197634458780838372430907921189525710898324510619564798595622627914023056180774832959490752294439138471385288957241157578233541864039184077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G004082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P06AtanPositive_exact : atanP q11EdgeS002G004082P06AtanMagnitude = q11EdgeS002G004082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G004082P06AtanMagnitude q11EdgeS002G004082P06AtanReduced q11EdgeS002G004082P06AtanShifted q11EdgeS002G004082P06AtanPositive
    q11EdgeS002G004082P06AtanReduced_exact q11EdgeS002G004082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P06AtanMagnitude = N3.frac (280311021892202767761) (29724925930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt7 : (1 : Int) * 29724925930000000000 < (280311021892202767761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250586095962202767760 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G004082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G004082P06AtanShifted.lo = N3.frac (36253697025079169443802757837974666379986771417405525874516026052661986485860871710973576783084885921066879226031128264990400658729085666923433729471096995) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_07ebfbd1be021397
  have hBridge24 : q11EdgeS002G004082P06AtanShifted.hi = N3.frac (36253697025402587557858807480606214872573473245956720900554896003443080982966991892831098772060792866863371101800568497040914590810733742876540487975229277) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_530f59888358d61b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((819 * 2 ^ 507 : Nat) : Int) - (36253697025402587557858807480606214872573473245956720900554896003443080982966991892831098772060792866863371101800568497040914590810733742876540487975229277 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (47948324161932327538721198051165438924057930986760306522310156558559730708890799715273259215948819597808596743979403224438481926127115988753722973379637142994032248162611 : Int) * 100000000000000000000 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082P06AtanShifted.hi) = N3.frac (47948324161932327538721198051165438924057930986760306522310156558559730708890799715273259215948819597808596743979403224438481926127115988753722973379637142994032248162611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt42 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((819 * 2 ^ 507 : Nat) : Int) - (36253697025079169443802757837974666379986771417405525874516026052661986485860871710973576783084885921066879226031128264990400658729085666923433729471096995 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (47948324161963171093768407796922197634458780838372430907921189525710898324510619564798595622627914023056180774832959490752294439138471385288957241157578233541864039184077 : Int) * 200000000000000000000 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082P06AtanShifted.lo) = N3.frac (47948324161963171093768407796922197634458780838372430907921189525710898324510619564798595622627914023056180774832959490752294439138471385288957241157578233541864039184077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G004082P06AtanPositive.lo = N3.frac (47948324161932327538721198051165438924057930986760306522310156558559730708890799715273259215948819597808596743979403224438481926127115988753722973379637142994032248162611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_21361605508e5175
  have hBridge46 : q11EdgeS002G004082P06AtanPositive.hi = N3.frac (47948324161963171093768407796922197634458780838372430907921189525710898324510619564798595622627914023056180774832959490752294439138471385288957241157578233541864039184077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7962768d89d12a70
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (47948324161932327538721198051165438924057930986760306522310156558559730708890799715273259215948819597808596743979403224438481926127115988753722973379637142994032248162611 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (47948324161932327538721198051165438924057930986760306522310156558559730708890799715273259215948819597808596743979403224438481926127115988753722973379637142994032248162611 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082P06AtanShifted.hi) = q11EdgeS002G004082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (47948324161963171093768407796922197634458780838372430907921189525710898324510619564798595622627914023056180774832959490752294439138471385288957241157578233541864039184077 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (47948324161963171093768407796922197634458780838372430907921189525710898324510619564798595622627914023056180774832959490752294439138471385288957241157578233541864039184077 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082P06AtanShifted.lo) = q11EdgeS002G004082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G004082P06AtanValue_exact : atanI q11EdgeS002G004082P06AtanArgument = q11EdgeS002G004082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G004082P06AtanArgument q11EdgeS002G004082P06AtanMagnitude q11EdgeS002G004082P06AtanPositive q11EdgeS002G004082P06AtanValue
    q11EdgeS002G004082P06AtanMagnitude_exact q11EdgeS002G004082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P06AtanArgument = N3.frac (280311021892202767761) (29724925930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt7 : (0 : Int) * 29724925930000000000 ≤ (280311021892202767761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280311021892202767761 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G004082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082P06AtanPositive.lo = N3.frac (47948324161932327538721198051165438924057930986760306522310156558559730708890799715273259215948819597808596743979403224438481926127115988753722973379637142994032248162611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_21361605508e5175
  have hBridge10 : q11EdgeS002G004082P06AtanPositive.hi = N3.frac (47948324161963171093768407796922197634458780838372430907921189525710898324510619564798595622627914023056180774832959490752294439138471385288957241157578233541864039184077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7962768d89d12a70
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1610947804230 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (47948324161932327538721198051165438924057930986760306522310156558559730708890799715273259215948819597808596743979403224438481926127115988753722973379637142994032248162611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13151729188558586965795987117455941216873289095988549315787012489780111503220268876657318371875646194339005516002278931078237121173312537577244172862471431109205752283136 rfl
  have hInt13 : (47948324161932327538721198051165438924057930986760306522310156558559730708890799715273259215948819597808596743979403224438481926127115988753722973379637142994032248162611 : Int) * 1099511627776 < ((1610947804230 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19574185214114022794223572961911779799550414953196876252899701749364585509175098072187874567759552837723692168329650978059323097467802414945657000180728568890794247716863 rfl
  have hBridge14 : (rdn q11EdgeS002G004082P06AtanPositive.lo) = N3.frac (1610947804230) 1099511627776 := root129_rdn_cert (1610947804230 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1610947804232 : Int)-1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) < (47948324161963171093768407796922197634458780838372430907921189525710898324510619564798595622627914023056180774832959490752294439138471385288957241157578233541864039184077 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14338662202242225289681305664593222000264526047373893844279740759800220410302915389537955405818716737413364884775300435533228519029577887073817973902411564562749170122751 rfl
  have hInt17 : (47948324161963171093768407796922197634458780838372430907921189525710898324510619564798595622627914023056180774832959490752294439138471385288957241157578233541864039184077 : Int) * 1099511627776 ≤ (1610947804232 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18387252200430384470338254414774499016159178001811531724406973479344476602092451559307237533816482294649332799556629473604331699611537065449083199140788435437250829877248 rfl
  have hBridge18 : (rup q11EdgeS002G004082P06AtanPositive.hi) = N3.frac (1610947804232) 1099511627776 := root129_rup_cert (1610947804232 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G004082P06AtanValue.lo = N3.frac (805473902115) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G004082P06AtanValue.hi = N3.frac (201368475529) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1610947804230 : Int) * 549755813888 = (805473902115 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G004082P06AtanPositive.lo) = q11EdgeS002G004082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1610947804232 : Int) * 137438953472 = (201368475529 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G004082P06AtanPositive.hi) = q11EdgeS002G004082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G004082P06 : EV := ⟨⟨((-775969148667 : Rat) / 1099511627776), ((-96996143583 : Rat) / 137438953472)⟩, ⟨((372701663589 : Rat) / 1099511627776), ((186350831795 : Rat) / 549755813888)⟩, ⟨((805473902115 : Rat) / 549755813888), ((201368475529 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G004082P06AtU_exact : edge q11EdgeS002G004082P06U q11EdgeS002G004082Y = q11EdgeS002G004082P06 := by
  refine q11Edge082_exact q11EdgeS002G004082P06U q11EdgeS002G004082Y q11EdgeS002G004082P06LogArgument q11EdgeS002G004082P06AtanArgument q11EdgeS002G004082P06LogValue q11EdgeS002G004082P06AtanValue q11EdgeS002G004082P06
    q11EdgeS002G004082P06LogArgument_exact q11EdgeS002G004082P06AtanArgument_exact q11EdgeS002G004082P06LogValue_exact q11EdgeS002G004082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P06U = N3.frac (280311021892202767761) (200842443147102445000) := rfl
  have hBridge5 : q11EdgeS002G004082Y = N3.frac (5944985186000000) (40168488629420489) := rfl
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
  have hInt17 : 0 < (200842443147102445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200842443147102444999 rfl
  have hInt18 : (0 : Int) * 200842443147102445000 ≤ (280311021892202767761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280311021892202767761 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G004082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40168488629420489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40168488629420488 rfl
  have hInt22 : (0 : Int) * 40168488629420489 ≤ (5944985186000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5944985186000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G004082P06LogValue.lo = N3.frac (372701663589) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G004082P06LogValue.hi = N3.frac (186350831795) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (372701663589 : Int) * (1099511627776 : Int) = (372701663589 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P06LogValue.lo) = N3.frac (372701663589) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (186350831795 : Int) * (549755813888 : Int) = (186350831795 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P06LogValue.hi) = N3.frac (186350831795) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G004082P06AtanValue.lo = N3.frac (805473902115) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G004082P06AtanValue.hi = N3.frac (201368475529) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((372701663589 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-726809964187 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P06LogValue.lo) - (1 : Rat)) = N3.frac (-726809964187) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220828601591179345519779512320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (280311021892202767761 : Int) * (-726809964187 : Int) * (220828601591179345519779512320000 : Int) = (-203732843782693266610914688175307 : Int) * 200842443147102445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P06LogValue.lo) - (1 : Rat))) = N3.frac (-203732843782693266610914688175307) (220828601591179345519779512320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (172522344993108863687327744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5944985186000000 : Int) * (805473902115 : Int) * (172522344993108863687327744 : Int) = (37410393873306945846796875 : Int) * 40168488629420489 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G004082Y * q11EdgeS002G004082P06AtanValue.lo) = N3.frac (37410393873306945846796875) (172522344993108863687327744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220828601591179345519779512320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (172522344993108863687327744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (220828601591179345519779512320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-203732843782693266610914688175307 : Int) * 172522344993108863687327744 + (37410393873306945846796875 : Int) * 220828601591179345519779512320000) * (220828601591179345519779512320000 : Int) = (-155847539624860375927014688175307 : Int) * 220828601591179345519779512320000 * 172522344993108863687327744 := rfl
  have hBridge57 : ((q11EdgeS002G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P06AtanValue.lo)) = N3.frac (-155847539624860375927014688175307) (220828601591179345519779512320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((186350831795 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-363404982093 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P06LogValue.hi) - (1 : Rat)) = N3.frac (-363404982093) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110414300795589672759889756160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (280311021892202767761 : Int) * (-363404982093 : Int) * (110414300795589672759889756160000 : Int) = (-101866421891206477794511242703773 : Int) * 200842443147102445000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P06LogValue.hi) - (1 : Rat))) = N3.frac (-101866421891206477794511242703773) (110414300795589672759889756160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (3317737403713631993987072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5944985186000000 : Int) * (201368475529 : Int) * (3317737403713631993987072 : Int) = (719430651410642135453125 : Int) * 40168488629420489 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G004082Y * q11EdgeS002G004082P06AtanValue.hi) = N3.frac (719430651410642135453125) (3317737403713631993987072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110414300795589672759889756160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (3317737403713631993987072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110414300795589672759889756160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-101866421891206477794511242703773 : Int) * 3317737403713631993987072 + (719430651410642135453125 : Int) * 110414300795589672759889756160000) * (110414300795589672759889756160000 : Int) = (-77923769812260307526631242703773 : Int) * 110414300795589672759889756160000 * 3317737403713631993987072 := rfl
  have hBridge77 : ((q11EdgeS002G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P06AtanValue.hi)) = N3.frac (-77923769812260307526631242703773) (110414300795589672759889756160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (220828601591179345519779512320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-775969148667 : Int) * 220828601591179345519779512320000 ≤ (-155847539624860375927014688175307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 216665987262344016605979258912768 rfl
  have hInt80 : (-155847539624860375927014688175307 : Int) * 1099511627776 < ((-775969148667 : Int)+1) * 220828601591179345519779512320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4162614328835328913800253407231 rfl
  have hBridge81 : (rdn ((q11EdgeS002G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P06AtanValue.lo))) = N3.frac (-775969148667) 1099511627776 := root129_rdn_cert (-775969148667 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110414300795589672759889756160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-775969148664 : Int)-1) * 110414300795589672759889756160000 < (-77923769812260307526631242703773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74289907716932911806464919601151 rfl
  have hInt84 : (-77923769812260307526631242703773 : Int) * 1099511627776 ≤ (-775969148664 : Int) * 110414300795589672759889756160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36124393078656760953424836558848 rfl
  have hBridge85 : (rup ((q11EdgeS002G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P06AtanValue.hi))) = N3.frac (-775969148664) 1099511627776 := root129_rup_cert (-775969148664 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G004082P06.g.lo = N3.frac (-775969148667) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-775969148667 : Int) * 1099511627776 = (-775969148667 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P06AtanValue.lo))) = q11EdgeS002G004082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G004082P06.g.hi = N3.frac (-96996143583) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-775969148664 : Int) * 137438953472 = (-96996143583 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P06AtanValue.hi))) = q11EdgeS002G004082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G004082P06.l.lo = N3.frac (372701663589) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (372701663589 : Int) * 1099511627776 = (372701663589 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P06LogValue.lo) = q11EdgeS002G004082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G004082P06.l.hi = N3.frac (186350831795) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (186350831795 : Int) * 549755813888 = (186350831795 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P06LogValue.hi) = q11EdgeS002G004082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G004082P06.a.lo = N3.frac (805473902115) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (805473902115 : Int) * 549755813888 = (805473902115 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G004082P06AtanValue.lo = q11EdgeS002G004082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G004082P06.a.hi = N3.frac (201368475529) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (201368475529 : Int) * 137438953472 = (201368475529 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G004082P06AtanValue.hi = q11EdgeS002G004082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G004082P06_exact : edge (q11EdgeS002G004082X - pinnedEdge 6) q11EdgeS002G004082Y = q11EdgeS002G004082P06 := by
  rw [q11EdgeS002G004082P06U_exact]
  exact q11EdgeS002G004082P06AtU_exact

end Li2Lean.P0.Q11Data
end
