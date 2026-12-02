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
def q11EdgeS002G004082F03U : Rat := ((1184102016054163770261 : Rat) / 200842443147102445000)
def q11EdgeS002G004082F03LogArgument : Rat := ((1402981155645079101488255606360886388008121 : Rat) / 40337686969297077871785399324978025000000)
def q11EdgeS002G004082F03AtanArgument : Rat := ((1184102016054163770261 : Rat) / 29724925930000000000)
theorem q11EdgeS002G004082F03U_exact : q11EdgeS002G004082X + frequencyEdge 3 = q11EdgeS002G004082F03U := by
  have hBridge1 : q11EdgeS002G004082X = N3.frac (481153465039305212761) (200842443147102445000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481153465039305212761 : Int) * 2 + (7 : Int) * 200842443147102445000) * (200842443147102445000 : Int) = (1184102016054163770261 : Int) * 200842443147102445000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G004082X + frequencyEdge 3) = N3.frac (1184102016054163770261) (200842443147102445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G004082F03U = N3.frac (1184102016054163770261) (200842443147102445000) := rfl
  have hInt9 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1184102016054163770261 : Int) * 200842443147102445000 = (1184102016054163770261 : Int) * 200842443147102445000 := rfl
  have hBridge12 : (q11EdgeS002G004082X + frequencyEdge 3) = q11EdgeS002G004082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G004082F03LogArgument_exact : q11EdgeS002G004082F03U ^ 2 + q11EdgeS002G004082Y ^ 2 = q11EdgeS002G004082F03LogArgument := by
  have hBridge1 : q11EdgeS002G004082F03U = N3.frac (1184102016054163770261) (200842443147102445000) := rfl
  have hInt2 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1184102016054163770261 : Int) * (1184102016054163770261 : Int) * (40337686969297077871785399324978025000000 : Int) = (1402097584423535115123355606360886388008121 : Int) * 200842443147102445000 * 200842443147102445000 := rfl
  have hBridge6 : (q11EdgeS002G004082F03U * q11EdgeS002G004082F03U) = N3.frac (1402097584423535115123355606360886388008121) (40337686969297077871785399324978025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F03U ^ 2) = (q11EdgeS002G004082F03U * q11EdgeS002G004082F03U) := pow_two q11EdgeS002G004082F03U
  have hBridge8 : (q11EdgeS002G004082F03U ^ 2) = N3.frac (1402097584423535115123355606360886388008121) (40337686969297077871785399324978025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1402097584423535115123355606360886388008121 : Int) * 1613507478771883114871415972999121 + (35342848861759454596000000000000 : Int) * 40337686969297077871785399324978025000000) * (40337686969297077871785399324978025000000 : Int) = (1402981155645079101488255606360886388008121 : Int) * 40337686969297077871785399324978025000000 * 1613507478771883114871415972999121 := rfl
  have hBridge21 : ((q11EdgeS002G004082F03U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = N3.frac (1402981155645079101488255606360886388008121) (40337686969297077871785399324978025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G004082F03LogArgument = N3.frac (1402981155645079101488255606360886388008121) (40337686969297077871785399324978025000000) := rfl
  have hInt23 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1402981155645079101488255606360886388008121 : Int) * 40337686969297077871785399324978025000000 = (1402981155645079101488255606360886388008121 : Int) * 40337686969297077871785399324978025000000 := rfl
  have hBridge26 : ((q11EdgeS002G004082F03U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = q11EdgeS002G004082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G004082F03AtanArgument_exact : q11EdgeS002G004082F03U / q11EdgeS002G004082Y = q11EdgeS002G004082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G004082F03U = N3.frac (1184102016054163770261) (200842443147102445000) := rfl
  have hBridge2 : q11EdgeS002G004082Y = N3.frac (5944985186000000) (40168488629420489) := rfl
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5944985186000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1184102016054163770261 : Int) * 40168488629420489 * (29724925930000000000 : Int) = (1184102016054163770261 : Int) * 200842443147102445000 * (5944985186000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G004082F03U / q11EdgeS002G004082Y) = N3.frac (1184102016054163770261) (29724925930000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G004082F03AtanArgument = N3.frac (1184102016054163770261) (29724925930000000000) := rfl
  have hInt10 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1184102016054163770261 : Int) * 29724925930000000000 = (1184102016054163770261 : Int) * 29724925930000000000 := rfl
  have hBridge13 : (q11EdgeS002G004082F03U / q11EdgeS002G004082Y) = q11EdgeS002G004082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G004082F03LogK : Int := 5
def q11EdgeS002G004082F03LogDown : Rat := ((298765677119 : Rat) / 274877906944)
def q11EdgeS002G004082F03LogUp : Rat := ((1195062708477 : Rat) / 1099511627776)
def q11EdgeS002G004082F03LogY : Rat := ((23887770175 : Rat) / 573643584063)
theorem q11EdgeS002G004082F03LogK_exact : logRed q11EdgeS002G004082F03LogArgument = q11EdgeS002G004082F03LogK := by
  have hBridge1 : q11EdgeS002G004082F03LogArgument = N3.frac (1402981155645079101488255606360886388008121) (40337686969297077871785399324978025000000) := rfl
  have hInt2 : (40337686969297077871785399324978025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6515832797866574259995960175482659758281 : Int) * 1402981155645079101488255606360886388008121 + (-226626544940443724980330407466063783433317 : Int) * 40337686969297077871785399324978025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G004082F03LogArgument.num = (1402981155645079101488255606360886388008121 : Int) ∧ q11EdgeS002G004082F03LogArgument.den = (40337686969297077871785399324978025000000 : Nat) := N3.canonical hInt2 (6515832797866574259995960175482659758281) (-226626544940443724980330407466063783433317) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1402981155645079101488255606360886388008121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1402981155645079101488255606360886388008121 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1402981155645079101488255606360886388008121 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40337686969297077871785399324978025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40337686969297077871785399324978025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40337686969297077871785399324978025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2581611966035012983794265556798593600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1402981155645079101488255606360886388008121 : Int) * 1 * (2581611966035012983794265556798593600000000 : Int) = (1402981155645079101488255606360886388008121 : Int) * 40337686969297077871785399324978025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS002G004082F03LogArgument / pow2z (6 : Int)) = N3.frac (1402981155645079101488255606360886388008121) (2581611966035012983794265556798593600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2581611966035012983794265556798593600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2581611966035012983794265556798593599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1402981155645079101488255606360886388008121 : Int) * 3 ≤ (4 : Int) * 2581611966035012983794265556798593600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6117504397204814630712295408111715235975637 rfl
  have hBridge42 : (q11EdgeS002G004082F03LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2581611966035012983794265556798593600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2581611966035012983794265556798593599999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (1402981155645079101488255606360886388008121 : Int) * 3 < (2 : Int) * 2581611966035012983794265556798593600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 954280465134788663123764294514528035975636 rfl
  have hBridge46 : (q11EdgeS002G004082F03LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 134 = 6 := rfl
  have he : (Nat.log2 q11EdgeS002G004082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G004082F03LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1402981155645079101488255606360886388008121 : Int) - (Nat.log2 40337686969297077871785399324978025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS002G004082F03LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS002G004082F03LogDown_exact : rdn (q11EdgeS002G004082F03LogArgument / pow2z q11EdgeS002G004082F03LogK) = q11EdgeS002G004082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G004082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G004082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F03LogArgument = N3.frac (1402981155645079101488255606360886388008121) (40337686969297077871785399324978025000000) := rfl
  have hInt10 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1290805983017506491897132778399296800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1402981155645079101488255606360886388008121 : Int) * 1 * (1290805983017506491897132778399296800000000 : Int) = (1402981155645079101488255606360886388008121 : Int) * 40337686969297077871785399324978025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F03LogArgument / pow2z q11EdgeS002G004082F03LogK) = N3.frac (1402981155645079101488255606360886388008121) (1290805983017506491897132778399296800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1290805983017506491897132778399296800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1195062708476 : Int) * 1290805983017506491897132778399296800000000 ≤ (1402981155645079101488255606360886388008121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 447566671130780164153350555210570217168896 rfl
  have hInt18 : (1402981155645079101488255606360886388008121 : Int) * 1099511627776 < ((1195062708476 : Int)+1) * 1290805983017506491897132778399296800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 843239311886726327743782223188726582831103 rfl
  have hBridge19 : (rdn (q11EdgeS002G004082F03LogArgument / pow2z q11EdgeS002G004082F03LogK)) = N3.frac (1195062708476) 1099511627776 := root129_rdn_cert (1195062708476 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082F03LogDown = N3.frac (298765677119) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1195062708476 : Int) * 274877906944 = (298765677119 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G004082F03LogArgument / pow2z q11EdgeS002G004082F03LogK)) = q11EdgeS002G004082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082F03LogUp_exact : rup (q11EdgeS002G004082F03LogArgument / pow2z q11EdgeS002G004082F03LogK) = q11EdgeS002G004082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G004082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G004082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F03LogArgument = N3.frac (1402981155645079101488255606360886388008121) (40337686969297077871785399324978025000000) := rfl
  have hInt10 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1290805983017506491897132778399296800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1402981155645079101488255606360886388008121 : Int) * 1 * (1290805983017506491897132778399296800000000 : Int) = (1402981155645079101488255606360886388008121 : Int) * 40337686969297077871785399324978025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F03LogArgument / pow2z q11EdgeS002G004082F03LogK) = N3.frac (1402981155645079101488255606360886388008121) (1290805983017506491897132778399296800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1290805983017506491897132778399296800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1195062708477 : Int)-1) * 1290805983017506491897132778399296800000000 < (1402981155645079101488255606360886388008121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 447566671130780164153350555210570217168895 rfl
  have hInt18 : (1402981155645079101488255606360886388008121 : Int) * 1099511627776 ≤ (1195062708477 : Int) * 1290805983017506491897132778399296800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 843239311886726327743782223188726582831104 rfl
  have hBridge19 : (rup (q11EdgeS002G004082F03LogArgument / pow2z q11EdgeS002G004082F03LogK)) = N3.frac (1195062708477) 1099511627776 := root129_rup_cert (1195062708477 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082F03LogUp = N3.frac (1195062708477) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1195062708477 : Int) * 1099511627776 = (1195062708477 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G004082F03LogArgument / pow2z q11EdgeS002G004082F03LogK)) = q11EdgeS002G004082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082F03LogY_exact : logCoordinate q11EdgeS002G004082F03LogDown = q11EdgeS002G004082F03LogY := by
  have hBridge1 : q11EdgeS002G004082F03LogDown = N3.frac (298765677119) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((298765677119 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (23887770175 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G004082F03LogDown - (1 : Rat)) = N3.frac (23887770175) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((298765677119 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (573643584063 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G004082F03LogDown + (1 : Rat)) = N3.frac (573643584063) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23887770175 : Int) * 274877906944 * (573643584063 : Int) = (23887770175 : Int) * 274877906944 * (573643584063 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G004082F03LogDown - (1 : Rat)) / (q11EdgeS002G004082F03LogDown + (1 : Rat))) = N3.frac (23887770175) (573643584063) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G004082F03LogDown = ((q11EdgeS002G004082F03LogDown - (1 : Rat)) / (q11EdgeS002G004082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G004082F03LogDown = N3.frac (23887770175) (573643584063) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G004082F03LogY = N3.frac (23887770175) (573643584063) := rfl
  have hInt23 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23887770175 : Int) * 573643584063 = (23887770175 : Int) * 573643584063 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G004082F03LogDown = q11EdgeS002G004082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G004082F03LogH0 : Rat := ((297278398163152250102677632879053262817794497422911286992075578898705454148644268413724066931004621822668496224991854748 : Rat) / 297106484655109618544971107193285398381269817843265263326405719957531500227990337561356678343420685785122243457394535373)
def q11EdgeS002G004082F03LogH1 : Rat := ((301272005511884383157345117230992738848512713930925002584091805906909951616052961327755590953039 : Rat) / 902875461175778100385475251095112484301257046966875814819348899663023432210870866357116093847117)
def q11EdgeS002G004082F03LogH2 : Rat := ((2747146930558428410963013459660353801379734463805890496693255502723535968 : Rat) / 13718719390114706863022712990403611767030960844903129493586195232107070465)
def q11EdgeS002G004082F03LogH3 : Rat := ((1192744507283558385989359614124264347977400662071 : Rat) / 8337950018471861392097094072612360779605702961997)
def q11EdgeS002G004082F03LogH4 : Rat := ((402763578553165355471476 : Rat) / 3619736576903085623467659)
def q11EdgeS002G004082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082F03LogP1 : Rat := ((570625563933619530625 : Rat) / 329066961536644147587969)
def q11EdgeS002G004082F03LogP2 : Rat := ((325613534214561310453018161714445312890625 : Rat) / 108285065174959238858403819124835854280593544961)
def q11EdgeS002G004082F03LogP3 : Rat := ((185803406585602965553817382282962124155364826350051574462890625 : Rat) / 35633037376921316527331722052996394200080417778969167515808299304174209)
def q11EdgeS002G004082F03LogP4 : Rat := ((106024173663697289158593325147364515027816242794980098509493168392633056793212890625 : Rat) / 11725655339945170134876301962274188107808533077491893698952583112506797820920400861780728491521)
def q11EdgeS002G004082F03LogP5 : Rat := ((60500103887443277538500662156587735763310071681480771702775357735349317066412240482886433506011962890625 : Rat) / 3858525774741683357726897496016693485471036595367081341901372986461448054908965422874762056408060854352236928018110849)
def q11EdgeS002G004082F03LogP6 : Rat := ((34522905898814887470130725125782264447719186511788397246169839752368020551380285485596560896817195604261159956455230712890625 : Rat) / 1269713352705071577883924379073262518398092233063732715504758204928027969053109096647659896908201623556074902107034046292369780442931420775681)
theorem q11EdgeS002G004082F03LogH6_exact : hsum (q11EdgeS002G004082F03LogY ^ 2) 6 0 = q11EdgeS002G004082F03LogH6 := by
  have hBridge1 : q11EdgeS002G004082F03LogY = N3.frac (23887770175) (573643584063) := rfl
  have hInt2 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23887770175 : Int) * (23887770175 : Int) * (329066961536644147587969 : Int) = (570625563933619530625 : Int) * 573643584063 * 573643584063 := rfl
  have hBridge6 : (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogY) = N3.frac (570625563933619530625) (329066961536644147587969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F03LogY ^ 2) = (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogY) := pow_two q11EdgeS002G004082F03LogY
  have hBridge8 : (q11EdgeS002G004082F03LogY ^ 2) = N3.frac (570625563933619530625) (329066961536644147587969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G004082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G004082F03LogH5_exact : hsum (q11EdgeS002G004082F03LogY ^ 2) 5 1 = q11EdgeS002G004082F03LogH5 := by
  have hBridge1 : q11EdgeS002G004082F03LogY = N3.frac (23887770175) (573643584063) := rfl
  have hInt2 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23887770175 : Int) * (23887770175 : Int) * (329066961536644147587969 : Int) = (570625563933619530625 : Int) * 573643584063 * 573643584063 := rfl
  have hBridge6 : (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogY) = N3.frac (570625563933619530625) (329066961536644147587969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F03LogY ^ 2) = (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogY) := pow_two q11EdgeS002G004082F03LogY
  have hBridge8 : (q11EdgeS002G004082F03LogY ^ 2) = N3.frac (570625563933619530625) (329066961536644147587969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (570625563933619530625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 329066961536644147587969 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G004082F03LogY ^ 2) * q11EdgeS002G004082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082F03LogY ^ 2) * q11EdgeS002G004082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082F03LogY ^ 2) * q11EdgeS002G004082F03LogH6)) = q11EdgeS002G004082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F03LogY ^ 2) 5 0 q11EdgeS002G004082F03LogH6 q11EdgeS002G004082F03LogH5 q11EdgeS002G004082F03LogH6_exact hBridge32
theorem q11EdgeS002G004082F03LogH4_exact : hsum (q11EdgeS002G004082F03LogY ^ 2) 4 2 = q11EdgeS002G004082F03LogH4 := by
  have hBridge1 : q11EdgeS002G004082F03LogY = N3.frac (23887770175) (573643584063) := rfl
  have hInt2 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23887770175 : Int) * (23887770175 : Int) * (329066961536644147587969 : Int) = (570625563933619530625 : Int) * 573643584063 * 573643584063 := rfl
  have hBridge6 : (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogY) = N3.frac (570625563933619530625) (329066961536644147587969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F03LogY ^ 2) = (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogY) := pow_two q11EdgeS002G004082F03LogY
  have hBridge8 : (q11EdgeS002G004082F03LogY ^ 2) = N3.frac (570625563933619530625) (329066961536644147587969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F03LogH4 = N3.frac (402763578553165355471476) (3619736576903085623467659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3619736576903085623467659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (570625563933619530625 : Int) * (1 : Int) * (3619736576903085623467659 : Int) = (570625563933619530625 : Int) * 329066961536644147587969 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G004082F03LogY ^ 2) * q11EdgeS002G004082F03LogH5) = N3.frac (570625563933619530625) (3619736576903085623467659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3619736576903085623467659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3619736576903085623467659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3619736576903085623467659 + (570625563933619530625 : Int) * 9) * (3619736576903085623467659 : Int) = (402763578553165355471476 : Int) * 9 * 3619736576903085623467659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082F03LogY ^ 2) * q11EdgeS002G004082F03LogH5)) = N3.frac (402763578553165355471476) (3619736576903085623467659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3619736576903085623467659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3619736576903085623467659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (402763578553165355471476 : Int) * 3619736576903085623467659 = (402763578553165355471476 : Int) * 3619736576903085623467659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082F03LogY ^ 2) * q11EdgeS002G004082F03LogH5)) = q11EdgeS002G004082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F03LogY ^ 2) 4 1 q11EdgeS002G004082F03LogH5 q11EdgeS002G004082F03LogH4 q11EdgeS002G004082F03LogH5_exact hBridge32
theorem q11EdgeS002G004082F03LogH3_exact : hsum (q11EdgeS002G004082F03LogY ^ 2) 3 3 = q11EdgeS002G004082F03LogH3 := by
  have hBridge1 : q11EdgeS002G004082F03LogY = N3.frac (23887770175) (573643584063) := rfl
  have hInt2 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23887770175 : Int) * (23887770175 : Int) * (329066961536644147587969 : Int) = (570625563933619530625 : Int) * 573643584063 * 573643584063 := rfl
  have hBridge6 : (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogY) = N3.frac (570625563933619530625) (329066961536644147587969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F03LogY ^ 2) = (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogY) := pow_two q11EdgeS002G004082F03LogY
  have hBridge8 : (q11EdgeS002G004082F03LogY ^ 2) = N3.frac (570625563933619530625) (329066961536644147587969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F03LogH3 = N3.frac (1192744507283558385989359614124264347977400662071) (8337950018471861392097094072612360779605702961997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F03LogH4 = N3.frac (402763578553165355471476) (3619736576903085623467659) := rfl
  have hInt19 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3619736576903085623467659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1191135716924551627442442010373194397086528994571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (570625563933619530625 : Int) * (402763578553165355471476 : Int) * (1191135716924551627442442010373194397086528994571 : Int) = (229827194143822649559657678724278698695952500 : Int) * 329066961536644147587969 * 3619736576903085623467659 := rfl
  have hBridge23 : ((q11EdgeS002G004082F03LogY ^ 2) * q11EdgeS002G004082F03LogH4) = N3.frac (229827194143822649559657678724278698695952500) (1191135716924551627442442010373194397086528994571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1191135716924551627442442010373194397086528994571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8337950018471861392097094072612360779605702961997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1191135716924551627442442010373194397086528994571 + (229827194143822649559657678724278698695952500 : Int) * 7) * (8337950018471861392097094072612360779605702961997 : Int) = (1192744507283558385989359614124264347977400662071 : Int) * 7 * 1191135716924551627442442010373194397086528994571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082F03LogY ^ 2) * q11EdgeS002G004082F03LogH4)) = N3.frac (1192744507283558385989359614124264347977400662071) (8337950018471861392097094072612360779605702961997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8337950018471861392097094072612360779605702961997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8337950018471861392097094072612360779605702961997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1192744507283558385989359614124264347977400662071 : Int) * 8337950018471861392097094072612360779605702961997 = (1192744507283558385989359614124264347977400662071 : Int) * 8337950018471861392097094072612360779605702961997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082F03LogY ^ 2) * q11EdgeS002G004082F03LogH4)) = q11EdgeS002G004082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F03LogY ^ 2) 3 2 q11EdgeS002G004082F03LogH4 q11EdgeS002G004082F03LogH3 q11EdgeS002G004082F03LogH4_exact hBridge32
theorem q11EdgeS002G004082F03LogH2_exact : hsum (q11EdgeS002G004082F03LogY ^ 2) 2 4 = q11EdgeS002G004082F03LogH2 := by
  have hBridge1 : q11EdgeS002G004082F03LogY = N3.frac (23887770175) (573643584063) := rfl
  have hInt2 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23887770175 : Int) * (23887770175 : Int) * (329066961536644147587969 : Int) = (570625563933619530625 : Int) * 573643584063 * 573643584063 := rfl
  have hBridge6 : (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogY) = N3.frac (570625563933619530625) (329066961536644147587969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F03LogY ^ 2) = (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogY) := pow_two q11EdgeS002G004082F03LogY
  have hBridge8 : (q11EdgeS002G004082F03LogY ^ 2) = N3.frac (570625563933619530625) (329066961536644147587969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F03LogH2 = N3.frac (2747146930558428410963013459660353801379734463805890496693255502723535968) (13718719390114706863022712990403611767030960844903129493586195232107070465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F03LogH3 = N3.frac (1192744507283558385989359614124264347977400662071) (8337950018471861392097094072612360779605702961997) := rfl
  have hInt19 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8337950018471861392097094072612360779605702961997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2743743878022941372604542598080722353406192168980625898717239046421414093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (570625563933619530625 : Int) * (1192744507283558385989359614124264347977400662071 : Int) * (2743743878022941372604542598080722353406192168980625898717239046421414093 : Int) = (680610507097407671694172315926289594708458965052919595203291260424375 : Int) * 329066961536644147587969 * 8337950018471861392097094072612360779605702961997 := rfl
  have hBridge23 : ((q11EdgeS002G004082F03LogY ^ 2) * q11EdgeS002G004082F03LogH3) = N3.frac (680610507097407671694172315926289594708458965052919595203291260424375) (2743743878022941372604542598080722353406192168980625898717239046421414093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2743743878022941372604542598080722353406192168980625898717239046421414093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13718719390114706863022712990403611767030960844903129493586195232107070465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2743743878022941372604542598080722353406192168980625898717239046421414093 + (680610507097407671694172315926289594708458965052919595203291260424375 : Int) * 5) * (13718719390114706863022712990403611767030960844903129493586195232107070465 : Int) = (2747146930558428410963013459660353801379734463805890496693255502723535968 : Int) * 5 * 2743743878022941372604542598080722353406192168980625898717239046421414093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082F03LogY ^ 2) * q11EdgeS002G004082F03LogH3)) = N3.frac (2747146930558428410963013459660353801379734463805890496693255502723535968) (13718719390114706863022712990403611767030960844903129493586195232107070465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13718719390114706863022712990403611767030960844903129493586195232107070465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13718719390114706863022712990403611767030960844903129493586195232107070465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2747146930558428410963013459660353801379734463805890496693255502723535968 : Int) * 13718719390114706863022712990403611767030960844903129493586195232107070465 = (2747146930558428410963013459660353801379734463805890496693255502723535968 : Int) * 13718719390114706863022712990403611767030960844903129493586195232107070465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082F03LogY ^ 2) * q11EdgeS002G004082F03LogH3)) = q11EdgeS002G004082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F03LogY ^ 2) 2 3 q11EdgeS002G004082F03LogH3 q11EdgeS002G004082F03LogH2 q11EdgeS002G004082F03LogH3_exact hBridge32
theorem q11EdgeS002G004082F03LogH1_exact : hsum (q11EdgeS002G004082F03LogY ^ 2) 1 5 = q11EdgeS002G004082F03LogH1 := by
  have hBridge1 : q11EdgeS002G004082F03LogY = N3.frac (23887770175) (573643584063) := rfl
  have hInt2 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23887770175 : Int) * (23887770175 : Int) * (329066961536644147587969 : Int) = (570625563933619530625 : Int) * 573643584063 * 573643584063 := rfl
  have hBridge6 : (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogY) = N3.frac (570625563933619530625) (329066961536644147587969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F03LogY ^ 2) = (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogY) := pow_two q11EdgeS002G004082F03LogY
  have hBridge8 : (q11EdgeS002G004082F03LogY ^ 2) = N3.frac (570625563933619530625) (329066961536644147587969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F03LogH1 = N3.frac (301272005511884383157345117230992738848512713930925002584091805906909951616052961327755590953039) (902875461175778100385475251095112484301257046966875814819348899663023432210870866357116093847117) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F03LogH2 = N3.frac (2747146930558428410963013459660353801379734463805890496693255502723535968) (13718719390114706863022712990403611767030960844903129493586195232107070465) := rfl
  have hInt19 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13718719390114706863022712990403611767030960844903129493586195232107070465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (902875461175778100385475251095112484301257046966875814819348899663023432210870866357116093847117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (570625563933619530625 : Int) * (2747146930558428410963013459660353801379734463805890496693255502723535968 : Int) * (902875461175778100385475251095112484301257046966875814819348899663023432210870866357116093847117 : Int) = (313518453291683028853366865955244081427031608633064310975506019235474212429339208716893004000 : Int) * 329066961536644147587969 * 13718719390114706863022712990403611767030960844903129493586195232107070465 := rfl
  have hBridge23 : ((q11EdgeS002G004082F03LogY ^ 2) * q11EdgeS002G004082F03LogH2) = N3.frac (313518453291683028853366865955244081427031608633064310975506019235474212429339208716893004000) (902875461175778100385475251095112484301257046966875814819348899663023432210870866357116093847117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (902875461175778100385475251095112484301257046966875814819348899663023432210870866357116093847117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (902875461175778100385475251095112484301257046966875814819348899663023432210870866357116093847117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 902875461175778100385475251095112484301257046966875814819348899663023432210870866357116093847117 + (313518453291683028853366865955244081427031608633064310975506019235474212429339208716893004000 : Int) * 3) * (902875461175778100385475251095112484301257046966875814819348899663023432210870866357116093847117 : Int) = (301272005511884383157345117230992738848512713930925002584091805906909951616052961327755590953039 : Int) * 3 * 902875461175778100385475251095112484301257046966875814819348899663023432210870866357116093847117 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082F03LogY ^ 2) * q11EdgeS002G004082F03LogH2)) = N3.frac (301272005511884383157345117230992738848512713930925002584091805906909951616052961327755590953039) (902875461175778100385475251095112484301257046966875814819348899663023432210870866357116093847117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (902875461175778100385475251095112484301257046966875814819348899663023432210870866357116093847117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (902875461175778100385475251095112484301257046966875814819348899663023432210870866357116093847117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (301272005511884383157345117230992738848512713930925002584091805906909951616052961327755590953039 : Int) * 902875461175778100385475251095112484301257046966875814819348899663023432210870866357116093847117 = (301272005511884383157345117230992738848512713930925002584091805906909951616052961327755590953039 : Int) * 902875461175778100385475251095112484301257046966875814819348899663023432210870866357116093847117 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082F03LogY ^ 2) * q11EdgeS002G004082F03LogH2)) = q11EdgeS002G004082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F03LogY ^ 2) 1 4 q11EdgeS002G004082F03LogH2 q11EdgeS002G004082F03LogH1 q11EdgeS002G004082F03LogH2_exact hBridge32
theorem q11EdgeS002G004082F03LogH0_exact : hsum (q11EdgeS002G004082F03LogY ^ 2) 0 6 = q11EdgeS002G004082F03LogH0 := by
  have hBridge1 : q11EdgeS002G004082F03LogY = N3.frac (23887770175) (573643584063) := rfl
  have hInt2 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23887770175 : Int) * (23887770175 : Int) * (329066961536644147587969 : Int) = (570625563933619530625 : Int) * 573643584063 * 573643584063 := rfl
  have hBridge6 : (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogY) = N3.frac (570625563933619530625) (329066961536644147587969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F03LogY ^ 2) = (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogY) := pow_two q11EdgeS002G004082F03LogY
  have hBridge8 : (q11EdgeS002G004082F03LogY ^ 2) = N3.frac (570625563933619530625) (329066961536644147587969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F03LogH0 = N3.frac (297278398163152250102677632879053262817794497422911286992075578898705454148644268413724066931004621822668496224991854748) (297106484655109618544971107193285398381269817843265263326405719957531500227990337561356678343420685785122243457394535373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F03LogH1 = N3.frac (301272005511884383157345117230992738848512713930925002584091805906909951616052961327755590953039) (902875461175778100385475251095112484301257046966875814819348899663023432210870866357116093847117) := rfl
  have hInt19 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (902875461175778100385475251095112484301257046966875814819348899663023432210870866357116093847117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (297106484655109618544971107193285398381269817843265263326405719957531500227990337561356678343420685785122243457394535373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (570625563933619530625 : Int) * (301272005511884383157345117230992738848512713930925002584091805906909951616052961327755590953039 : Int) * (297106484655109618544971107193285398381269817843265263326405719957531500227990337561356678343420685785122243457394535373 : Int) = (171913508042631557706525685767864436524679579646023665669858941173953920653930852367388587583936037546252767597319375 : Int) * 329066961536644147587969 * 902875461175778100385475251095112484301257046966875814819348899663023432210870866357116093847117 := rfl
  have hBridge23 : ((q11EdgeS002G004082F03LogY ^ 2) * q11EdgeS002G004082F03LogH1) = N3.frac (171913508042631557706525685767864436524679579646023665669858941173953920653930852367388587583936037546252767597319375) (297106484655109618544971107193285398381269817843265263326405719957531500227990337561356678343420685785122243457394535373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (297106484655109618544971107193285398381269817843265263326405719957531500227990337561356678343420685785122243457394535373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (297106484655109618544971107193285398381269817843265263326405719957531500227990337561356678343420685785122243457394535373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 297106484655109618544971107193285398381269817843265263326405719957531500227990337561356678343420685785122243457394535373 + (171913508042631557706525685767864436524679579646023665669858941173953920653930852367388587583936037546252767597319375 : Int) * 1) * (297106484655109618544971107193285398381269817843265263326405719957531500227990337561356678343420685785122243457394535373 : Int) = (297278398163152250102677632879053262817794497422911286992075578898705454148644268413724066931004621822668496224991854748 : Int) * 1 * 297106484655109618544971107193285398381269817843265263326405719957531500227990337561356678343420685785122243457394535373 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082F03LogY ^ 2) * q11EdgeS002G004082F03LogH1)) = N3.frac (297278398163152250102677632879053262817794497422911286992075578898705454148644268413724066931004621822668496224991854748) (297106484655109618544971107193285398381269817843265263326405719957531500227990337561356678343420685785122243457394535373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (297106484655109618544971107193285398381269817843265263326405719957531500227990337561356678343420685785122243457394535373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (297106484655109618544971107193285398381269817843265263326405719957531500227990337561356678343420685785122243457394535373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (297278398163152250102677632879053262817794497422911286992075578898705454148644268413724066931004621822668496224991854748 : Int) * 297106484655109618544971107193285398381269817843265263326405719957531500227990337561356678343420685785122243457394535373 = (297278398163152250102677632879053262817794497422911286992075578898705454148644268413724066931004621822668496224991854748 : Int) * 297106484655109618544971107193285398381269817843265263326405719957531500227990337561356678343420685785122243457394535373 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082F03LogY ^ 2) * q11EdgeS002G004082F03LogH1)) = q11EdgeS002G004082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F03LogY ^ 2) 0 5 q11EdgeS002G004082F03LogH1 q11EdgeS002G004082F03LogH0 q11EdgeS002G004082F03LogH1_exact hBridge32
theorem q11EdgeS002G004082F03LogP0_exact : (q11EdgeS002G004082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G004082F03LogP0 := by
  have hBridge1 : q11EdgeS002G004082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G004082F03LogP1_exact : (q11EdgeS002G004082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G004082F03LogP1 := by
  have hBridge1 : q11EdgeS002G004082F03LogP1 = N3.frac (570625563933619530625) (329066961536644147587969) := rfl
  have hBridge2 : q11EdgeS002G004082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082F03LogY = N3.frac (23887770175) (573643584063) := rfl
  have hInt4 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23887770175 : Int) * (23887770175 : Int) * (329066961536644147587969 : Int) = (570625563933619530625 : Int) * 573643584063 * 573643584063 := rfl
  have hBridge8 : (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogY) = N3.frac (570625563933619530625) (329066961536644147587969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F03LogY ^ 2) = (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogY) := pow_two q11EdgeS002G004082F03LogY
  have hBridge10 : (q11EdgeS002G004082F03LogY ^ 2) = N3.frac (570625563933619530625) (329066961536644147587969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (570625563933619530625 : Int) * (329066961536644147587969 : Int) = (570625563933619530625 : Int) * 1 * 329066961536644147587969 := rfl
  have hBridge15 : (q11EdgeS002G004082F03LogP0 * (q11EdgeS002G004082F03LogY ^ 2)) = N3.frac (570625563933619530625) (329066961536644147587969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (570625563933619530625 : Int) * 329066961536644147587969 = (570625563933619530625 : Int) * 329066961536644147587969 := rfl
  have hBridge19 : (q11EdgeS002G004082F03LogP0 * (q11EdgeS002G004082F03LogY ^ 2)) = q11EdgeS002G004082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F03LogY ^ 2) 0 q11EdgeS002G004082F03LogP0 q11EdgeS002G004082F03LogP1 q11EdgeS002G004082F03LogP0_exact hBridge19
theorem q11EdgeS002G004082F03LogP2_exact : (q11EdgeS002G004082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G004082F03LogP2 := by
  have hBridge1 : q11EdgeS002G004082F03LogP2 = N3.frac (325613534214561310453018161714445312890625) (108285065174959238858403819124835854280593544961) := rfl
  have hBridge2 : q11EdgeS002G004082F03LogP1 = N3.frac (570625563933619530625) (329066961536644147587969) := rfl
  have hBridge3 : q11EdgeS002G004082F03LogY = N3.frac (23887770175) (573643584063) := rfl
  have hInt4 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23887770175 : Int) * (23887770175 : Int) * (329066961536644147587969 : Int) = (570625563933619530625 : Int) * 573643584063 * 573643584063 := rfl
  have hBridge8 : (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogY) = N3.frac (570625563933619530625) (329066961536644147587969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F03LogY ^ 2) = (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogY) := pow_two q11EdgeS002G004082F03LogY
  have hBridge10 : (q11EdgeS002G004082F03LogY ^ 2) = N3.frac (570625563933619530625) (329066961536644147587969) := hBridge9.trans hBridge8
  have hInt11 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108285065174959238858403819124835854280593544961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (570625563933619530625 : Int) * (570625563933619530625 : Int) * (108285065174959238858403819124835854280593544961 : Int) = (325613534214561310453018161714445312890625 : Int) * 329066961536644147587969 * 329066961536644147587969 := rfl
  have hBridge15 : (q11EdgeS002G004082F03LogP1 * (q11EdgeS002G004082F03LogY ^ 2)) = N3.frac (325613534214561310453018161714445312890625) (108285065174959238858403819124835854280593544961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108285065174959238858403819124835854280593544961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108285065174959238858403819124835854280593544961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (325613534214561310453018161714445312890625 : Int) * 108285065174959238858403819124835854280593544961 = (325613534214561310453018161714445312890625 : Int) * 108285065174959238858403819124835854280593544961 := rfl
  have hBridge19 : (q11EdgeS002G004082F03LogP1 * (q11EdgeS002G004082F03LogY ^ 2)) = q11EdgeS002G004082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F03LogY ^ 2) 1 q11EdgeS002G004082F03LogP1 q11EdgeS002G004082F03LogP2 q11EdgeS002G004082F03LogP1_exact hBridge19
theorem q11EdgeS002G004082F03LogP3_exact : (q11EdgeS002G004082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G004082F03LogP3 := by
  have hBridge1 : q11EdgeS002G004082F03LogP3 = N3.frac (185803406585602965553817382282962124155364826350051574462890625) (35633037376921316527331722052996394200080417778969167515808299304174209) := rfl
  have hBridge2 : q11EdgeS002G004082F03LogP2 = N3.frac (325613534214561310453018161714445312890625) (108285065174959238858403819124835854280593544961) := rfl
  have hBridge3 : q11EdgeS002G004082F03LogY = N3.frac (23887770175) (573643584063) := rfl
  have hInt4 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23887770175 : Int) * (23887770175 : Int) * (329066961536644147587969 : Int) = (570625563933619530625 : Int) * 573643584063 * 573643584063 := rfl
  have hBridge8 : (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogY) = N3.frac (570625563933619530625) (329066961536644147587969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F03LogY ^ 2) = (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogY) := pow_two q11EdgeS002G004082F03LogY
  have hBridge10 : (q11EdgeS002G004082F03LogY ^ 2) = N3.frac (570625563933619530625) (329066961536644147587969) := hBridge9.trans hBridge8
  have hInt11 : (108285065174959238858403819124835854280593544961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35633037376921316527331722052996394200080417778969167515808299304174209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (325613534214561310453018161714445312890625 : Int) * (570625563933619530625 : Int) * (35633037376921316527331722052996394200080417778969167515808299304174209 : Int) = (185803406585602965553817382282962124155364826350051574462890625 : Int) * 108285065174959238858403819124835854280593544961 * 329066961536644147587969 := rfl
  have hBridge15 : (q11EdgeS002G004082F03LogP2 * (q11EdgeS002G004082F03LogY ^ 2)) = N3.frac (185803406585602965553817382282962124155364826350051574462890625) (35633037376921316527331722052996394200080417778969167515808299304174209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35633037376921316527331722052996394200080417778969167515808299304174209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35633037376921316527331722052996394200080417778969167515808299304174209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185803406585602965553817382282962124155364826350051574462890625 : Int) * 35633037376921316527331722052996394200080417778969167515808299304174209 = (185803406585602965553817382282962124155364826350051574462890625 : Int) * 35633037376921316527331722052996394200080417778969167515808299304174209 := rfl
  have hBridge19 : (q11EdgeS002G004082F03LogP2 * (q11EdgeS002G004082F03LogY ^ 2)) = q11EdgeS002G004082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F03LogY ^ 2) 2 q11EdgeS002G004082F03LogP2 q11EdgeS002G004082F03LogP3 q11EdgeS002G004082F03LogP2_exact hBridge19
theorem q11EdgeS002G004082F03LogP4_exact : (q11EdgeS002G004082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G004082F03LogP4 := by
  have hBridge1 : q11EdgeS002G004082F03LogP4 = N3.frac (106024173663697289158593325147364515027816242794980098509493168392633056793212890625) (11725655339945170134876301962274188107808533077491893698952583112506797820920400861780728491521) := rfl
  have hBridge2 : q11EdgeS002G004082F03LogP3 = N3.frac (185803406585602965553817382282962124155364826350051574462890625) (35633037376921316527331722052996394200080417778969167515808299304174209) := rfl
  have hBridge3 : q11EdgeS002G004082F03LogY = N3.frac (23887770175) (573643584063) := rfl
  have hInt4 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23887770175 : Int) * (23887770175 : Int) * (329066961536644147587969 : Int) = (570625563933619530625 : Int) * 573643584063 * 573643584063 := rfl
  have hBridge8 : (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogY) = N3.frac (570625563933619530625) (329066961536644147587969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F03LogY ^ 2) = (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogY) := pow_two q11EdgeS002G004082F03LogY
  have hBridge10 : (q11EdgeS002G004082F03LogY ^ 2) = N3.frac (570625563933619530625) (329066961536644147587969) := hBridge9.trans hBridge8
  have hInt11 : (35633037376921316527331722052996394200080417778969167515808299304174209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11725655339945170134876301962274188107808533077491893698952583112506797820920400861780728491521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (185803406585602965553817382282962124155364826350051574462890625 : Int) * (570625563933619530625 : Int) * (11725655339945170134876301962274188107808533077491893698952583112506797820920400861780728491521 : Int) = (106024173663697289158593325147364515027816242794980098509493168392633056793212890625 : Int) * 35633037376921316527331722052996394200080417778969167515808299304174209 * 329066961536644147587969 := rfl
  have hBridge15 : (q11EdgeS002G004082F03LogP3 * (q11EdgeS002G004082F03LogY ^ 2)) = N3.frac (106024173663697289158593325147364515027816242794980098509493168392633056793212890625) (11725655339945170134876301962274188107808533077491893698952583112506797820920400861780728491521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11725655339945170134876301962274188107808533077491893698952583112506797820920400861780728491521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11725655339945170134876301962274188107808533077491893698952583112506797820920400861780728491521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (106024173663697289158593325147364515027816242794980098509493168392633056793212890625 : Int) * 11725655339945170134876301962274188107808533077491893698952583112506797820920400861780728491521 = (106024173663697289158593325147364515027816242794980098509493168392633056793212890625 : Int) * 11725655339945170134876301962274188107808533077491893698952583112506797820920400861780728491521 := rfl
  have hBridge19 : (q11EdgeS002G004082F03LogP3 * (q11EdgeS002G004082F03LogY ^ 2)) = q11EdgeS002G004082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F03LogY ^ 2) 3 q11EdgeS002G004082F03LogP3 q11EdgeS002G004082F03LogP4 q11EdgeS002G004082F03LogP3_exact hBridge19
theorem q11EdgeS002G004082F03LogP5_exact : (q11EdgeS002G004082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G004082F03LogP5 := by
  have hBridge1 : q11EdgeS002G004082F03LogP5 = N3.frac (60500103887443277538500662156587735763310071681480771702775357735349317066412240482886433506011962890625) (3858525774741683357726897496016693485471036595367081341901372986461448054908965422874762056408060854352236928018110849) := rfl
  have hBridge2 : q11EdgeS002G004082F03LogP4 = N3.frac (106024173663697289158593325147364515027816242794980098509493168392633056793212890625) (11725655339945170134876301962274188107808533077491893698952583112506797820920400861780728491521) := rfl
  have hBridge3 : q11EdgeS002G004082F03LogY = N3.frac (23887770175) (573643584063) := rfl
  have hInt4 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23887770175 : Int) * (23887770175 : Int) * (329066961536644147587969 : Int) = (570625563933619530625 : Int) * 573643584063 * 573643584063 := rfl
  have hBridge8 : (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogY) = N3.frac (570625563933619530625) (329066961536644147587969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F03LogY ^ 2) = (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogY) := pow_two q11EdgeS002G004082F03LogY
  have hBridge10 : (q11EdgeS002G004082F03LogY ^ 2) = N3.frac (570625563933619530625) (329066961536644147587969) := hBridge9.trans hBridge8
  have hInt11 : (11725655339945170134876301962274188107808533077491893698952583112506797820920400861780728491521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3858525774741683357726897496016693485471036595367081341901372986461448054908965422874762056408060854352236928018110849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106024173663697289158593325147364515027816242794980098509493168392633056793212890625 : Int) * (570625563933619530625 : Int) * (3858525774741683357726897496016693485471036595367081341901372986461448054908965422874762056408060854352236928018110849 : Int) = (60500103887443277538500662156587735763310071681480771702775357735349317066412240482886433506011962890625 : Int) * 11725655339945170134876301962274188107808533077491893698952583112506797820920400861780728491521 * 329066961536644147587969 := rfl
  have hBridge15 : (q11EdgeS002G004082F03LogP4 * (q11EdgeS002G004082F03LogY ^ 2)) = N3.frac (60500103887443277538500662156587735763310071681480771702775357735349317066412240482886433506011962890625) (3858525774741683357726897496016693485471036595367081341901372986461448054908965422874762056408060854352236928018110849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3858525774741683357726897496016693485471036595367081341901372986461448054908965422874762056408060854352236928018110849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3858525774741683357726897496016693485471036595367081341901372986461448054908965422874762056408060854352236928018110849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60500103887443277538500662156587735763310071681480771702775357735349317066412240482886433506011962890625 : Int) * 3858525774741683357726897496016693485471036595367081341901372986461448054908965422874762056408060854352236928018110849 = (60500103887443277538500662156587735763310071681480771702775357735349317066412240482886433506011962890625 : Int) * 3858525774741683357726897496016693485471036595367081341901372986461448054908965422874762056408060854352236928018110849 := rfl
  have hBridge19 : (q11EdgeS002G004082F03LogP4 * (q11EdgeS002G004082F03LogY ^ 2)) = q11EdgeS002G004082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F03LogY ^ 2) 4 q11EdgeS002G004082F03LogP4 q11EdgeS002G004082F03LogP5 q11EdgeS002G004082F03LogP4_exact hBridge19
theorem q11EdgeS002G004082F03LogP6_exact : (q11EdgeS002G004082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G004082F03LogP6 := by
  have hBridge1 : q11EdgeS002G004082F03LogP6 = N3.frac (34522905898814887470130725125782264447719186511788397246169839752368020551380285485596560896817195604261159956455230712890625) (1269713352705071577883924379073262518398092233063732715504758204928027969053109096647659896908201623556074902107034046292369780442931420775681) := rfl
  have hBridge2 : q11EdgeS002G004082F03LogP5 = N3.frac (60500103887443277538500662156587735763310071681480771702775357735349317066412240482886433506011962890625) (3858525774741683357726897496016693485471036595367081341901372986461448054908965422874762056408060854352236928018110849) := rfl
  have hBridge3 : q11EdgeS002G004082F03LogY = N3.frac (23887770175) (573643584063) := rfl
  have hInt4 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23887770175 : Int) * (23887770175 : Int) * (329066961536644147587969 : Int) = (570625563933619530625 : Int) * 573643584063 * 573643584063 := rfl
  have hBridge8 : (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogY) = N3.frac (570625563933619530625) (329066961536644147587969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F03LogY ^ 2) = (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogY) := pow_two q11EdgeS002G004082F03LogY
  have hBridge10 : (q11EdgeS002G004082F03LogY ^ 2) = N3.frac (570625563933619530625) (329066961536644147587969) := hBridge9.trans hBridge8
  have hInt11 : (3858525774741683357726897496016693485471036595367081341901372986461448054908965422874762056408060854352236928018110849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1269713352705071577883924379073262518398092233063732715504758204928027969053109096647659896908201623556074902107034046292369780442931420775681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60500103887443277538500662156587735763310071681480771702775357735349317066412240482886433506011962890625 : Int) * (570625563933619530625 : Int) * (1269713352705071577883924379073262518398092233063732715504758204928027969053109096647659896908201623556074902107034046292369780442931420775681 : Int) = (34522905898814887470130725125782264447719186511788397246169839752368020551380285485596560896817195604261159956455230712890625 : Int) * 3858525774741683357726897496016693485471036595367081341901372986461448054908965422874762056408060854352236928018110849 * 329066961536644147587969 := rfl
  have hBridge15 : (q11EdgeS002G004082F03LogP5 * (q11EdgeS002G004082F03LogY ^ 2)) = N3.frac (34522905898814887470130725125782264447719186511788397246169839752368020551380285485596560896817195604261159956455230712890625) (1269713352705071577883924379073262518398092233063732715504758204928027969053109096647659896908201623556074902107034046292369780442931420775681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1269713352705071577883924379073262518398092233063732715504758204928027969053109096647659896908201623556074902107034046292369780442931420775681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1269713352705071577883924379073262518398092233063732715504758204928027969053109096647659896908201623556074902107034046292369780442931420775681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34522905898814887470130725125782264447719186511788397246169839752368020551380285485596560896817195604261159956455230712890625 : Int) * 1269713352705071577883924379073262518398092233063732715504758204928027969053109096647659896908201623556074902107034046292369780442931420775681 = (34522905898814887470130725125782264447719186511788397246169839752368020551380285485596560896817195604261159956455230712890625 : Int) * 1269713352705071577883924379073262518398092233063732715504758204928027969053109096647659896908201623556074902107034046292369780442931420775681 := rfl
  have hBridge19 : (q11EdgeS002G004082F03LogP5 * (q11EdgeS002G004082F03LogY ^ 2)) = q11EdgeS002G004082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F03LogY ^ 2) 5 q11EdgeS002G004082F03LogP5 q11EdgeS002G004082F03LogP6 q11EdgeS002G004082F03LogP5_exact hBridge19
def q11EdgeS002G004082F03LogPositive : QI := ⟨((3902242035199 : Rat) / 1099511627776), ((3902242035201 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G004082F03LogPositive_exact : logPos q11EdgeS002G004082F03LogArgument q11EdgeS002G004082F03LogK = q11EdgeS002G004082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G004082F03LogArgument q11EdgeS002G004082F03LogK q11EdgeS002G004082F03LogDown q11EdgeS002G004082F03LogUp q11EdgeS002G004082F03LogY q11EdgeS002G004082F03LogH0 q11EdgeS002G004082F03LogP6 q11EdgeS002G004082F03LogPositive
    q11EdgeS002G004082F03LogDown_exact q11EdgeS002G004082F03LogUp_exact q11EdgeS002G004082F03LogY_exact q11EdgeS002G004082F03LogH0_exact q11EdgeS002G004082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F03LogDown = N3.frac (298765677119) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G004082F03LogUp = N3.frac (1195062708477) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G004082F03LogY = N3.frac (23887770175) (573643584063) := rfl
  have hBridge7 : q11EdgeS002G004082F03LogH0 = N3.frac (297278398163152250102677632879053262817794497422911286992075578898705454148644268413724066931004621822668496224991854748) (297106484655109618544971107193285398381269817843265263326405719957531500227990337561356678343420685785122243457394535373) := rfl
  have hBridge8 : q11EdgeS002G004082F03LogP6 = N3.frac (34522905898814887470130725125782264447719186511788397246169839752368020551380285485596560896817195604261159956455230712890625) (1269713352705071577883924379073262518398092233063732715504758204928027969053109096647659896908201623556074902107034046292369780442931420775681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (298765677119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298765677118 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G004082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (573643584063 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 573643584062 rfl
  have hInt15 : (0 : Int) * 573643584063 ≤ (23887770175 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23887770175 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G004082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (297106484655109618544971107193285398381269817843265263326405719957531500227990337561356678343420685785122243457394535373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (170433228705915794028281997075137596415476396876657834441388850624102257941005678870429856133620495749150880819483053911198352560499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23887770175 : Int) * (297278398163152250102677632879053262817794497422911286992075578898705454148644268413724066931004621822668496224991854748 : Int) * (170433228705915794028281997075137596415476396876657834441388850624102257941005678870429856133620495749150880819483053911198352560499 : Int) = (7101318053313523103986883446327847913775347854818134603080168474962355493721814571698052326714155987962694643035460517467206540900 : Int) * 573643584063 * 297106484655109618544971107193285398381269817843265263326405719957531500227990337561356678343420685785122243457394535373 := rfl
  have hBridge21 : (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogH0) = N3.frac (7101318053313523103986883446327847913775347854818134603080168474962355493721814571698052326714155987962694643035460517467206540900) (170433228705915794028281997075137596415476396876657834441388850624102257941005678870429856133620495749150880819483053911198352560499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (170433228705915794028281997075137596415476396876657834441388850624102257941005678870429856133620495749150880819483053911198352560499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (170433228705915794028281997075137596415476396876657834441388850624102257941005678870429856133620495749150880819483053911198352560499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (7101318053313523103986883446327847913775347854818134603080168474962355493721814571698052326714155987962694643035460517467206540900 : Int) * (170433228705915794028281997075137596415476396876657834441388850624102257941005678870429856133620495749150880819483053911198352560499 : Int) = (14202636106627046207973766892655695827550695709636269206160336949924710987443629143396104653428311975925389286070921034934413081800 : Int) * 1 * 170433228705915794028281997075137596415476396876657834441388850624102257941005678870429856133620495749150880819483053911198352560499 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogH0)) = N3.frac (14202636106627046207973766892655695827550695709636269206160336949924710987443629143396104653428311975925389286070921034934413081800) (170433228705915794028281997075137596415476396876657834441388850624102257941005678870429856133620495749150880819483053911198352560499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1269713352705071577883924379073262518398092233063732715504758204928027969053109096647659896908201623556074902107034046292369780442931420775681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (728362918378385296134289026203248145508363105996322746023217026805120193130332350594311881564293871836542334101160880757920057622995583847878388389571903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23887770175 : Int) * (34522905898814887470130725125782264447719186511788397246169839752368020551380285485596560896817195604261159956455230712890625 : Int) * (728362918378385296134289026203248145508363105996322746023217026805120193130332350594311881564293871836542334101160880757920057622995583847878388389571903 : Int) = (824675241884041836754969939010784700218189230331561161648108031021146186951049038705818919473561057582610839718715558946132659912109375 : Int) * 573643584063 * 1269713352705071577883924379073262518398092233063732715504758204928027969053109096647659896908201623556074902107034046292369780442931420775681 := rfl
  have hBridge31 : (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogP6) = N3.frac (824675241884041836754969939010784700218189230331561161648108031021146186951049038705818919473561057582610839718715558946132659912109375) (728362918378385296134289026203248145508363105996322746023217026805120193130332350594311881564293871836542334101160880757920057622995583847878388389571903) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (573643584063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (23887770175 : Int) * (23887770175 : Int) * (329066961536644147587969 : Int) = (570625563933619530625 : Int) * 573643584063 * 573643584063 := rfl
  have hBridge36 : (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogY) = N3.frac (570625563933619530625) (329066961536644147587969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G004082F03LogY ^ 2) = (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogY) := pow_two q11EdgeS002G004082F03LogY
  have hBridge38 : (q11EdgeS002G004082F03LogY ^ 2) = N3.frac (570625563933619530625) (329066961536644147587969) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 329066961536644147587969 - (570625563933619530625 : Int) * 1) * (329066961536644147587969 : Int) = (328496335972710528057344 : Int) * 1 * 329066961536644147587969 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G004082F03LogY ^ 2)) = N3.frac (328496335972710528057344) (329066961536644147587969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (728362918378385296134289026203248145508363105996322746023217026805120193130332350594311881564293871836542334101160880757920057622995583847878388389571903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (329066961536644147587969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (727099885167432818830583820589154333036395890587184277523551704638896820791372088585707717388245477017183173417228861639737875855694001902621981333782528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (328496335972710528057344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (824675241884041836754969939010784700218189230331561161648108031021146186951049038705818919473561057582610839718715558946132659912109375 : Int) * 329066961536644147587969 * (727099885167432818830583820589154333036395890587184277523551704638896820791372088585707717388245477017183173417228861639737875855694001902621981333782528 : Int) = (824675241884041836754969939010784700218189230331561161648108031021146186951049038705818919473561057582610839718715558946132659912109375 : Int) * 728362918378385296134289026203248145508363105996322746023217026805120193130332350594311881564293871836542334101160880757920057622995583847878388389571903 * (328496335972710528057344 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogP6) / ((1 : Rat) - (q11EdgeS002G004082F03LogY ^ 2))) = N3.frac (824675241884041836754969939010784700218189230331561161648108031021146186951049038705818919473561057582610839718715558946132659912109375) (727099885167432818830583820589154333036395890587184277523551704638896820791372088585707717388245477017183173417228861639737875855694001902621981333782528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (727099885167432818830583820589154333036395890587184277523551704638896820791372088585707717388245477017183173417228861639737875855694001902621981333782528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (363549942583716409415291910294577166518197945293592138761775852319448410395686044292853858694122738508591586708614430819868937927847000951310990666891264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (824675241884041836754969939010784700218189230331561161648108031021146186951049038705818919473561057582610839718715558946132659912109375 : Int) * (363549942583716409415291910294577166518197945293592138761775852319448410395686044292853858694122738508591586708614430819868937927847000951310990666891264 : Int) = (824675241884041836754969939010784700218189230331561161648108031021146186951049038705818919473561057582610839718715558946132659912109375 : Int) * 1 * 727099885167432818830583820589154333036395890587184277523551704638896820791372088585707717388245477017183173417228861639737875855694001902621981333782528 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogP6) / ((1 : Rat) - (q11EdgeS002G004082F03LogY ^ 2)))) = N3.frac (824675241884041836754969939010784700218189230331561161648108031021146186951049038705818919473561057582610839718715558946132659912109375) (363549942583716409415291910294577166518197945293592138761775852319448410395686044292853858694122738508591586708614430819868937927847000951310990666891264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G004082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G004082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G004082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G004082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1195062708477 : Int) * 274877906944 - (298765677119 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS002G004082F03LogUp - q11EdgeS002G004082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1195062708476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (298765677119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1195062708476 : Int) = (1 : Int) * 1099511627776 * (298765677119 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G004082F03LogUp - q11EdgeS002G004082F03LogDown) / q11EdgeS002G004082F03LogDown) = N3.frac (1) (1195062708476) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (170433228705915794028281997075137596415476396876657834441388850624102257941005678870429856133620495749150880819483053911198352560499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (363549942583716409415291910294577166518197945293592138761775852319448410395686044292853858694122738508591586708614430819868937927847000951310990666891264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1333016456140293501189403671080116277233392466076504508793178125171310838117515495740464148545116707864835817931586246339519439068772336821473632445267968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((14202636106627046207973766892655695827550695709636269206160336949924710987443629143396104653428311975925389286070921034934413081800 : Int) * 363549942583716409415291910294577166518197945293592138761775852319448410395686044292853858694122738508591586708614430819868937927847000951310990666891264 - (824675241884041836754969939010784700218189230331561161648108031021146186951049038705818919473561057582610839718715558946132659912109375 : Int) * 170433228705915794028281997075137596415476396876657834441388850624102257941005678870429856133620495749150880819483053911198352560499) * (1333016456140293501189403671080116277233392466076504508793178125171310838117515495740464148545116707864835817931586246339519439068772336821473632445267968 : Int) = (111083664813826367411393745980387466143188425213608980374252043847682657620906189579725560539025567828819085535511025365127297967213557506919870183283225 : Int) * 170433228705915794028281997075137596415476396876657834441388850624102257941005678870429856133620495749150880819483053911198352560499 * 363549942583716409415291910294577166518197945293592138761775852319448410395686044292853858694122738508591586708614430819868937927847000951310990666891264 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogP6) / ((1 : Rat) - (q11EdgeS002G004082F03LogY ^ 2))))) = N3.frac (111083664813826367411393745980387466143188425213608980374252043847682657620906189579725560539025567828819085535511025365127297967213557506919870183283225) (1333016456140293501189403671080116277233392466076504508793178125171310838117515495740464148545116707864835817931586246339519439068772336821473632445267968) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G004082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1333016456140293501189403671080116277233392466076504508793178125171310838117515495740464148545116707864835817931586246339519439068772336821473632445267968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (127126355756787634009304396732341411326731917007112933043783009068614085971595334600492873053085013185962278168829559930755561739804490739962924236800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((111083664813826367411393745980387466143188425213608980374252043847682657620906189579725560539025567828819085535511025365127297967213557506919870183283225 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1333016456140293501189403671080116277233392466076504508793178125171310838117515495740464148545116707864835817931586246339519439068772336821473632445267968) * (127126355756787634009304396732341411326731917007112933043783009068614085971595334600492873053085013185962278168829559930755561739804490739962924236800000000000000000000 : Int) = (451180139148912291620001794706155081267229689688056305763212214774946870053586585891698675457306006230091767711222903316333302966760577571701331278934877764226313905353 : Int) * 1333016456140293501189403671080116277233392466076504508793178125171310838117515495740464148545116707864835817931586246339519439068772336821473632445267968 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogP6) / ((1 : Rat) - (q11EdgeS002G004082F03LogY ^ 2))))) + ((q11EdgeS002G004082F03LogK : Rat) * L2.lo)) = N3.frac (451180139148912291620001794706155081267229689688056305763212214774946870053586585891698675457306006230091767711222903316333302966760577571701331278934877764226313905353) (127126355756787634009304396732341411326731917007112933043783009068614085971595334600492873053085013185962278168829559930755561739804490739962924236800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (170433228705915794028281997075137596415476396876657834441388850624102257941005678870429856133620495749150880819483053911198352560499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (363549942583716409415291910294577166518197945293592138761775852319448410395686044292853858694122738508591586708614430819868937927847000951310990666891264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3999049368420880503568211013240348831700177398229513526379534375513932514352546487221392445635350123594507453794758739018558317206317010464420897335803904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((14202636106627046207973766892655695827550695709636269206160336949924710987443629143396104653428311975925389286070921034934413081800 : Int) * 363549942583716409415291910294577166518197945293592138761775852319448410395686044292853858694122738508591586708614430819868937927847000951310990666891264 + (824675241884041836754969939010784700218189230331561161648108031021146186951049038705818919473561057582610839718715558946132659912109375 : Int) * 170433228705915794028281997075137596415476396876657834441388850624102257941005678870429856133620495749150880819483053911198352560499) * (3999049368420880503568211013240348831700177398229513526379534375513932514352546487221392445635350123594507453794758739018558317206317010464420897335803904 : Int) = (333250994441479120377036559390082807038903933878090345922919198837393529121095251204392794540155555014473485024876342912820367713382969335678128616255925 : Int) * 170433228705915794028281997075137596415476396876657834441388850624102257941005678870429856133620495749150880819483053911198352560499 * 363549942583716409415291910294577166518197945293592138761775852319448410395686044292853858694122738508591586708614430819868937927847000951310990666891264 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogP6) / ((1 : Rat) - (q11EdgeS002G004082F03LogY ^ 2))))) = N3.frac (333250994441479120377036559390082807038903933878090345922919198837393529121095251204392794540155555014473485024876342912820367713382969335678128616255925) (3999049368420880503568211013240348831700177398229513526379534375513932514352546487221392445635350123594507453794758739018558317206317010464420897335803904) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3999049368420880503568211013240348831700177398229513526379534375513932514352546487221392445635350123594507453794758739018558317206317010464420897335803904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1195062708476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3999049368420880503568211013240348831700177398229513526379534375513932514352546487221392445635350123594507453794758739018558317206317010464420897335803904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((333250994441479120377036559390082807038903933878090345922919198837393529121095251204392794540155555014473485024876342912820367713382969335678128616255925 : Int) * 1195062708476 + (1 : Int) * 3999049368420880503568211013240348831700177398229513526379534375513932514352546487221392445635350123594507453794758739018558317206317010464420897335803904) * (3999049368420880503568211013240348831700177398229513526379534375513932514352546487221392445635350123594507453794758739018558317206317010464420897335803904 : Int) = (333250994444825429604207287331026090588633230478339570850211367727487003599950329545953369114321381087871816614901074583171331810182063335296053491413429 : Int) * 3999049368420880503568211013240348831700177398229513526379534375513932514352546487221392445635350123594507453794758739018558317206317010464420897335803904 * 1195062708476 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogP6) / ((1 : Rat) - (q11EdgeS002G004082F03LogY ^ 2))))) + ((q11EdgeS002G004082F03LogUp - q11EdgeS002G004082F03LogDown) / q11EdgeS002G004082F03LogDown)) = N3.frac (333250994444825429604207287331026090588633230478339570850211367727487003599950329545953369114321381087871816614901074583171331810182063335296053491413429) (3999049368420880503568211013240348831700177398229513526379534375513932514352546487221392445635350123594507453794758739018558317206317010464420897335803904) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G004082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3999049368420880503568211013240348831700177398229513526379534375513932514352546487221392445635350123594507453794758739018558317206317010464420897335803904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (381379067270362902027913190197024233980195751021338799131349027205842257914786003801478619159255039557886834506488679792266685219413472219888772710400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((333250994444825429604207287331026090588633230478339570850211367727487003599950329545953369114321381087871816614901074583171331810182063335296053491413429 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 3999049368420880503568211013240348831700177398229513526379534375513932514352546487221392445635350123594507453794758739018558317206317010464420897335803904) * (381379067270362902027913190197024233980195751021338799131349027205842257914786003801478619159255039557886834506488679792266685219413472219888772710400000000000000000000 : Int) = (1353540417447056005508620391159630413963595217011834548954480787541506507374612585956913114505635308618475216371864582170542455666325890173373993772679127754913639485861 : Int) * 3999049368420880503568211013240348831700177398229513526379534375513932514352546487221392445635350123594507453794758739018558317206317010464420897335803904 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogP6) / ((1 : Rat) - (q11EdgeS002G004082F03LogY ^ 2))))) + ((q11EdgeS002G004082F03LogUp - q11EdgeS002G004082F03LogDown) / q11EdgeS002G004082F03LogDown)) + ((q11EdgeS002G004082F03LogK : Rat) * L2.hi)) = N3.frac (1353540417447056005508620391159630413963595217011834548954480787541506507374612585956913114505635308618475216371864582170542455666325890173373993772679127754913639485861) (381379067270362902027913190197024233980195751021338799131349027205842257914786003801478619159255039557886834506488679792266685219413472219888772710400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (127126355756787634009304396732341411326731917007112933043783009068614085971595334600492873053085013185962278168829559930755561739804490739962924236800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3902242035199 : Int) * 127126355756787634009304396732341411326731917007112933043783009068614085971595334600492873053085013185962278168829559930755561739804490739962924236800000000000000000000 ≤ (451180139148912291620001794706155081267229689688056305763212214774946870053586585891698675457306006230091767711222903316333302966760577571701331278934877764226313905353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23650224058640130295078810290934379683017615244605203683046320418001604459354566600461481434605291247943460971173835418319434054577152594035538920861943327020629884928 rfl
  have hInt114 : (451180139148912291620001794706155081267229689688056305763212214774946870053586585891698675457306006230091767711222903316333302966760577571701331278934877764226313905353 : Int) * 1099511627776 < ((3902242035199 : Int)+1) * 127126355756787634009304396732341411326731917007112933043783009068614085971595334600492873053085013185962278168829559930755561739804490739962924236800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103476131698147503714225586441407031643714301762507729360736688650612481512240768000031391618479721938018817197655724512436127685227338145927385315938056672979370115071 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogP6) / ((1 : Rat) - (q11EdgeS002G004082F03LogY ^ 2))))) + ((q11EdgeS002G004082F03LogK : Rat) * L2.lo))) = N3.frac (3902242035199) 1099511627776 := root129_rdn_cert (3902242035199 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (381379067270362902027913190197024233980195751021338799131349027205842257914786003801478619159255039557886834506488679792266685219413472219888772710400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3902242035201 : Int)-1) * 381379067270362902027913190197024233980195751021338799131349027205842257914786003801478619159255039557886834506488679792266685219413472219888772710400000000000000000000 < (1353540417447056005508620391159630413963595217011834548954480787541506507374612585956913114505635308618475216371864582170542455666325890173373993772679127754913639485861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40459463837454560630540925069233101948577425896509593414179231198988956105393532995857223894977604256658232239379714836507828181216407962998868264956133403455846875135 rfl
  have hInt118 : (1353540417447056005508620391159630413963595217011834548954480787541506507374612585956913114505635308618475216371864582170542455666325890173373993772679127754913639485861 : Int) * 1099511627776 ≤ (3902242035201 : Int) * 381379067270362902027913190197024233980195751021338799131349027205842257914786003801478619159255039557886834506488679792266685219413472219888772710400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 340919603432908341397372265127791132031618325124829205717169796006853301809392470805621395264277435301228602267108964955758857038197064256889904445443866596544153124864 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogP6) / ((1 : Rat) - (q11EdgeS002G004082F03LogY ^ 2))))) + ((q11EdgeS002G004082F03LogUp - q11EdgeS002G004082F03LogDown) / q11EdgeS002G004082F03LogDown)) + ((q11EdgeS002G004082F03LogK : Rat) * L2.hi))) = N3.frac (3902242035201) 1099511627776 := root129_rup_cert (3902242035201 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G004082F03LogPositive.lo = N3.frac (3902242035199) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G004082F03LogPositive.hi = N3.frac (3902242035201) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3902242035199 : Int) * 1099511627776 = (3902242035199 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogP6) / ((1 : Rat) - (q11EdgeS002G004082F03LogY ^ 2))))) + ((q11EdgeS002G004082F03LogK : Rat) * L2.lo))) = q11EdgeS002G004082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3902242035201 : Int) * 1099511627776 = (3902242035201 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G004082F03LogY * q11EdgeS002G004082F03LogP6) / ((1 : Rat) - (q11EdgeS002G004082F03LogY ^ 2))))) + ((q11EdgeS002G004082F03LogUp - q11EdgeS002G004082F03LogDown) / q11EdgeS002G004082F03LogDown)) + ((q11EdgeS002G004082F03LogK : Rat) * L2.hi))) = q11EdgeS002G004082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G004082F03LogValue : QI := ⟨((3902242035199 : Rat) / 1099511627776), ((3902242035201 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G004082F03LogValue_exact : logI q11EdgeS002G004082F03LogArgument = q11EdgeS002G004082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G004082F03LogArgument q11EdgeS002G004082F03LogK q11EdgeS002G004082F03LogPositive q11EdgeS002G004082F03LogValue q11EdgeS002G004082F03LogK_exact q11EdgeS002G004082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F03LogArgument = N3.frac (1402981155645079101488255606360886388008121) (40337686969297077871785399324978025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40337686969297077871785399324978025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40337686969297077871785399324978024999999 rfl
  have hInt7 : (0 : Int) * 40337686969297077871785399324978025000000 < (1402981155645079101488255606360886388008121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1402981155645079101488255606360886388008120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G004082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082F03LogPositive.lo = N3.frac (3902242035199) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G004082F03LogPositive.hi = N3.frac (3902242035201) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G004082F03LogValue.lo = N3.frac (3902242035199) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G004082F03LogValue.hi = N3.frac (3902242035201) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3902242035199 : Int) * 1099511627776 = (3902242035199 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G004082F03LogPositive.lo = q11EdgeS002G004082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3902242035201 : Int) * 1099511627776 = (3902242035201 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G004082F03LogPositive.hi = q11EdgeS002G004082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G004082F03AtanMagnitude : Rat := ((1184102016054163770261 : Rat) / 29724925930000000000)
def q11EdgeS002G004082F03AtanReduced : Rat := ((29724925930000000000 : Rat) / 1184102016054163770261)
def q11EdgeS002G004082F03AtanRatio : Rat := ((29724925930000000000 : Rat) / 1184102016054163770261)
def q11EdgeS002G004082F03AtanDown : Rat := ((27601423907 : Rat) / 1099511627776)
def q11EdgeS002G004082F03AtanUp : Rat := ((6900355977 : Rat) / 274877906944)
def q11EdgeS002G004082F03AtanIndex : Nat := 0
theorem q11EdgeS002G004082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G004082F03AtanArgument = q11EdgeS002G004082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G004082F03AtanArgument = N3.frac (1184102016054163770261) (29724925930000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt5 : (0 : Int) * 29724925930000000000 ≤ (1184102016054163770261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1184102016054163770261 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G004082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G004082F03AtanMagnitude = N3.frac (1184102016054163770261) (29724925930000000000) := rfl
  have hInt8 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1184102016054163770261 : Int) * 29724925930000000000 = (1184102016054163770261 : Int) * 29724925930000000000 := rfl
  have hBridge11 : q11EdgeS002G004082F03AtanArgument = q11EdgeS002G004082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G004082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G004082F03AtanMagnitude = q11EdgeS002G004082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G004082F03AtanMagnitude = N3.frac (1184102016054163770261) (29724925930000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt5 : (1 : Int) * 29724925930000000000 < (1184102016054163770261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1154377090124163770260 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G004082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1184102016054163770261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1184102016054163770261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 29724925930000000000 * (1184102016054163770261 : Int) = (29724925930000000000 : Int) * 1 * (1184102016054163770261 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G004082F03AtanMagnitude) = N3.frac (29724925930000000000) (1184102016054163770261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G004082F03AtanReduced = N3.frac (29724925930000000000) (1184102016054163770261) := rfl
  have hInt14 : (1184102016054163770261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1184102016054163770261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29724925930000000000 : Int) * 1184102016054163770261 = (29724925930000000000 : Int) * 1184102016054163770261 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G004082F03AtanMagnitude) = q11EdgeS002G004082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G004082F03AtanIndex_exact : atIdx q11EdgeS002G004082F03AtanReduced = q11EdgeS002G004082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G004082F03AtanReduced = N3.frac (29724925930000000000) (1184102016054163770261) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1184102016054163770261 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1184102016054163770260 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (29724925930000000000 : Int) * 8 < (1 : Int) * 1184102016054163770261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946302608614163770260 rfl
  have hBridge13 : q11EdgeS002G004082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G004082F03AtanIndex]
theorem q11EdgeS002G004082F03AtanRatio_exact : (q11EdgeS002G004082F03AtanReduced - (q11EdgeS002G004082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G004082F03AtanReduced * ((q11EdgeS002G004082F03AtanIndex : Rat) / 4)) = q11EdgeS002G004082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G004082F03AtanReduced = N3.frac (29724925930000000000) (1184102016054163770261) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G004082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G004082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G004082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G004082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1184102016054163770261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1184102016054163770261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((29724925930000000000 : Int) * 1 - (0 : Int) * 1184102016054163770261) * (1184102016054163770261 : Int) = (29724925930000000000 : Int) * 1184102016054163770261 * 1 := rfl
  have hBridge16 : (q11EdgeS002G004082F03AtanReduced - ((q11EdgeS002G004082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (29724925930000000000) (1184102016054163770261) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1184102016054163770261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29724925930000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1184102016054163770261 * 1 := rfl
  have hBridge22 : (q11EdgeS002G004082F03AtanReduced * ((q11EdgeS002G004082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G004082F03AtanReduced * ((q11EdgeS002G004082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1184102016054163770261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1184102016054163770261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (29724925930000000000 : Int) * 1 * (1184102016054163770261 : Int) = (29724925930000000000 : Int) * 1184102016054163770261 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082F03AtanReduced - ((q11EdgeS002G004082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082F03AtanReduced * ((q11EdgeS002G004082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (29724925930000000000) (1184102016054163770261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G004082F03AtanRatio = N3.frac (29724925930000000000) (1184102016054163770261) := rfl
  have hInt35 : (1184102016054163770261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1184102016054163770261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (29724925930000000000 : Int) * 1184102016054163770261 = (29724925930000000000 : Int) * 1184102016054163770261 := rfl
  have hBridge38 : ((q11EdgeS002G004082F03AtanReduced - ((q11EdgeS002G004082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082F03AtanReduced * ((q11EdgeS002G004082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G004082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G004082F03AtanDown_exact : rdn q11EdgeS002G004082F03AtanRatio = q11EdgeS002G004082F03AtanDown := by
  have hBridge1 : q11EdgeS002G004082F03AtanRatio = N3.frac (29724925930000000000) (1184102016054163770261) := rfl
  have hInt2 : 0 < (1184102016054163770261 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (27601423907 : Int) * 1184102016054163770261 ≤ (29724925930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 571036936304778970273 rfl
  have hInt4 : (29724925930000000000 : Int) * 1099511627776 < ((27601423907 : Int)+1) * 1184102016054163770261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 613065079749384799987 rfl
  have hBridge5 : (rdn q11EdgeS002G004082F03AtanRatio) = N3.frac (27601423907) 1099511627776 := root129_rdn_cert (27601423907 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082F03AtanDown = N3.frac (27601423907) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27601423907 : Int) * 1099511627776 = (27601423907 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G004082F03AtanRatio) = q11EdgeS002G004082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G004082F03AtanUp_exact : rup q11EdgeS002G004082F03AtanRatio = q11EdgeS002G004082F03AtanUp := by
  have hBridge1 : q11EdgeS002G004082F03AtanRatio = N3.frac (29724925930000000000) (1184102016054163770261) := rfl
  have hInt2 : 0 < (1184102016054163770261 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((27601423908 : Int)-1) * 1184102016054163770261 < (29724925930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 571036936304778970272 rfl
  have hInt4 : (29724925930000000000 : Int) * 1099511627776 ≤ (27601423908 : Int) * 1184102016054163770261 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 613065079749384799988 rfl
  have hBridge5 : (rup q11EdgeS002G004082F03AtanRatio) = N3.frac (27601423908) 1099511627776 := root129_rup_cert (27601423908 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082F03AtanUp = N3.frac (6900355977) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27601423908 : Int) * 274877906944 = (6900355977 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G004082F03AtanRatio) = q11EdgeS002G004082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G004082F03AtanH0 : Rat := ((8945617032535239988789112910493578601751492101434969598297472996001027987942625271574605358281675889154434541312463987785933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G004082F03AtanH1 : Rat := ((2466132631926059954490225722107548371427873137120315600336661967662987491478735852914352530507158043 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G004082F03AtanH2 : Rat := ((1223874138850481758968132883901545607910365339722381421170014896407218673213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G004082F03AtanH3 : Rat := ((144617781171427406510730257568445843932764062525039 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G004082F03AtanH4 : Rat := ((13291327468345675721466095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G004082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082F03AtanP1 : Rat := ((761838601693911144649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G004082F03AtanP2 : Rat := ((580398055030933792796918268766085401333201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G004082F03AtanP3 : Rat := ((442169642670632291146596652251141045477383130361811056557191449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G004082F03AtanP4 : Rat := ((336861902283690851347165645908409106364467626659400251784349705767587644508224906401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G004082F03AtanP5 : Rat := ((256634400599757971509139146776884784762479799215930713115165550308257511270324495250025828496848796998249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G004082F03AtanP6 : Rat := ((195513992899474644629608492417104638866197067534349902454256248583857384709460710719553710960513806512741929424182598838719601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G004082F03AtanH6_exact : hsum (-q11EdgeS002G004082F03AtanDown ^ 2) 6 0 = q11EdgeS002G004082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G004082F03AtanDown = N3.frac (27601423907) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27601423907 : Int) * (27601423907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (761838601693911144649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanDown) = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F03AtanDown ^ 2) = (q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanDown) := pow_two q11EdgeS002G004082F03AtanDown
  have hBridge8 : (q11EdgeS002G004082F03AtanDown ^ 2) = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F03AtanDown ^ 2)) = N3.frac (-761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G004082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G004082F03AtanH5_exact : hsum (-q11EdgeS002G004082F03AtanDown ^ 2) 5 1 = q11EdgeS002G004082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G004082F03AtanDown = N3.frac (27601423907) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27601423907 : Int) * (27601423907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (761838601693911144649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanDown) = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F03AtanDown ^ 2) = (q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanDown) := pow_two q11EdgeS002G004082F03AtanDown
  have hBridge8 : (q11EdgeS002G004082F03AtanDown ^ 2) = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F03AtanDown ^ 2)) = N3.frac (-761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-761838601693911144649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F03AtanDown ^ 2)) * q11EdgeS002G004082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082F03AtanDown ^ 2)) * q11EdgeS002G004082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082F03AtanDown ^ 2)) * q11EdgeS002G004082F03AtanH6)) = q11EdgeS002G004082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F03AtanDown ^ 2) 5 0 q11EdgeS002G004082F03AtanH6 q11EdgeS002G004082F03AtanH5 q11EdgeS002G004082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_45478ba3805882db : q11EdgeS002G004082F03AtanH4 = N3.frac (13291327468345675721466095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G004082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F03AtanH4_exact : hsum (-q11EdgeS002G004082F03AtanDown ^ 2) 4 2 = q11EdgeS002G004082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G004082F03AtanDown = N3.frac (27601423907) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27601423907 : Int) * (27601423907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (761838601693911144649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanDown) = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F03AtanDown ^ 2) = (q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanDown) := pow_two q11EdgeS002G004082F03AtanDown
  have hBridge8 : (q11EdgeS002G004082F03AtanDown ^ 2) = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F03AtanDown ^ 2)) = N3.frac (-761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F03AtanH4 = N3.frac (13291327468345675721466095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_45478ba3805882db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-761838601693911144649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-761838601693911144649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F03AtanDown ^ 2)) * q11EdgeS002G004082F03AtanH5) = N3.frac (-761838601693911144649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-761838601693911144649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291327468345675721466095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082F03AtanDown ^ 2)) * q11EdgeS002G004082F03AtanH5)) = N3.frac (13291327468345675721466095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291327468345675721466095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291327468345675721466095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082F03AtanDown ^ 2)) * q11EdgeS002G004082F03AtanH5)) = q11EdgeS002G004082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F03AtanDown ^ 2) 4 1 q11EdgeS002G004082F03AtanH5 q11EdgeS002G004082F03AtanH4 q11EdgeS002G004082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6dcd2359dc51c4b7 : q11EdgeS002G004082F03AtanH3 = N3.frac (144617781171427406510730257568445843932764062525039) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G004082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F03AtanH3_exact : hsum (-q11EdgeS002G004082F03AtanDown ^ 2) 3 3 = q11EdgeS002G004082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G004082F03AtanDown = N3.frac (27601423907) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27601423907 : Int) * (27601423907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (761838601693911144649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanDown) = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F03AtanDown ^ 2) = (q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanDown) := pow_two q11EdgeS002G004082F03AtanDown
  have hBridge8 : (q11EdgeS002G004082F03AtanDown ^ 2) = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F03AtanDown ^ 2)) = N3.frac (-761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F03AtanH3 = N3.frac (144617781171427406510730257568445843932764062525039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6dcd2359dc51c4b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F03AtanH4 = N3.frac (13291327468345675721466095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_45478ba3805882db
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-761838601693911144649 : Int) * (13291327468345675721466095 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-10125846333140341633505838638025001881894175655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F03AtanDown ^ 2)) * q11EdgeS002G004082F03AtanH4) = N3.frac (-10125846333140341633505838638025001881894175655) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-10125846333140341633505838638025001881894175655 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144617781171427406510730257568445843932764062525039 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082F03AtanDown ^ 2)) * q11EdgeS002G004082F03AtanH4)) = N3.frac (144617781171427406510730257568445843932764062525039) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144617781171427406510730257568445843932764062525039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144617781171427406510730257568445843932764062525039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082F03AtanDown ^ 2)) * q11EdgeS002G004082F03AtanH4)) = q11EdgeS002G004082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F03AtanDown ^ 2) 3 2 q11EdgeS002G004082F03AtanH4 q11EdgeS002G004082F03AtanH3 q11EdgeS002G004082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_50a4a850181cfb96 : q11EdgeS002G004082F03AtanH2 = N3.frac (1223874138850481758968132883901545607910365339722381421170014896407218673213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G004082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F03AtanH2_exact : hsum (-q11EdgeS002G004082F03AtanDown ^ 2) 2 4 = q11EdgeS002G004082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G004082F03AtanDown = N3.frac (27601423907) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27601423907 : Int) * (27601423907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (761838601693911144649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanDown) = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F03AtanDown ^ 2) = (q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanDown) := pow_two q11EdgeS002G004082F03AtanDown
  have hBridge8 : (q11EdgeS002G004082F03AtanDown ^ 2) = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F03AtanDown ^ 2)) = N3.frac (-761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F03AtanH2 = N3.frac (1223874138850481758968132883901545607910365339722381421170014896407218673213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_50a4a850181cfb96
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F03AtanH3 = N3.frac (144617781171427406510730257568445843932764062525039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6dcd2359dc51c4b7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-761838601693911144649 : Int) * (144617781171427406510730257568445843932764062525039 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-110175408187716286618456822659384711616200162484503361651640217713366311 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F03AtanDown ^ 2)) * q11EdgeS002G004082F03AtanH3) = N3.frac (-110175408187716286618456822659384711616200162484503361651640217713366311) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-110175408187716286618456822659384711616200162484503361651640217713366311 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223874138850481758968132883901545607910365339722381421170014896407218673213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082F03AtanDown ^ 2)) * q11EdgeS002G004082F03AtanH3)) = N3.frac (1223874138850481758968132883901545607910365339722381421170014896407218673213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223874138850481758968132883901545607910365339722381421170014896407218673213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223874138850481758968132883901545607910365339722381421170014896407218673213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082F03AtanDown ^ 2)) * q11EdgeS002G004082F03AtanH3)) = q11EdgeS002G004082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F03AtanDown ^ 2) 2 3 q11EdgeS002G004082F03AtanH3 q11EdgeS002G004082F03AtanH2 q11EdgeS002G004082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e5cd3821a8837883 : q11EdgeS002G004082F03AtanH1 = N3.frac (2466132631926059954490225722107548371427873137120315600336661967662987491478735852914352530507158043) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G004082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F03AtanH1_exact : hsum (-q11EdgeS002G004082F03AtanDown ^ 2) 1 5 = q11EdgeS002G004082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G004082F03AtanDown = N3.frac (27601423907) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27601423907 : Int) * (27601423907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (761838601693911144649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanDown) = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F03AtanDown ^ 2) = (q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanDown) := pow_two q11EdgeS002G004082F03AtanDown
  have hBridge8 : (q11EdgeS002G004082F03AtanDown ^ 2) = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F03AtanDown ^ 2)) = N3.frac (-761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F03AtanH1 = N3.frac (2466132631926059954490225722107548371427873137120315600336661967662987491478735852914352530507158043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e5cd3821a8837883
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F03AtanH2 = N3.frac (1223874138850481758968132883901545607910365339722381421170014896407218673213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_50a4a850181cfb96
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-761838601693911144649 : Int) * (1223874138850481758968132883901545607910365339722381421170014896407218673213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-932394562591190676024348518284320938250586201618348952171089371676291797903982362168679904587237 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F03AtanDown ^ 2)) * q11EdgeS002G004082F03AtanH2) = N3.frac (-932394562591190676024348518284320938250586201618348952171089371676291797903982362168679904587237) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-932394562591190676024348518284320938250586201618348952171089371676291797903982362168679904587237 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466132631926059954490225722107548371427873137120315600336661967662987491478735852914352530507158043 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082F03AtanDown ^ 2)) * q11EdgeS002G004082F03AtanH2)) = N3.frac (2466132631926059954490225722107548371427873137120315600336661967662987491478735852914352530507158043) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466132631926059954490225722107548371427873137120315600336661967662987491478735852914352530507158043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466132631926059954490225722107548371427873137120315600336661967662987491478735852914352530507158043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082F03AtanDown ^ 2)) * q11EdgeS002G004082F03AtanH2)) = q11EdgeS002G004082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F03AtanDown ^ 2) 1 4 q11EdgeS002G004082F03AtanH2 q11EdgeS002G004082F03AtanH1 q11EdgeS002G004082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_93c817cd2beaef50 : q11EdgeS002G004082F03AtanH0 = N3.frac (8945617032535239988789112910493578601751492101434969598297472996001027987942625271574605358281675889154434541312463987785933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G004082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F03AtanH0_exact : hsum (-q11EdgeS002G004082F03AtanDown ^ 2) 0 6 = q11EdgeS002G004082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G004082F03AtanDown = N3.frac (27601423907) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27601423907 : Int) * (27601423907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (761838601693911144649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanDown) = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F03AtanDown ^ 2) = (q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanDown) := pow_two q11EdgeS002G004082F03AtanDown
  have hBridge8 : (q11EdgeS002G004082F03AtanDown ^ 2) = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F03AtanDown ^ 2)) = N3.frac (-761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F03AtanH0 = N3.frac (8945617032535239988789112910493578601751492101434969598297472996001027987942625271574605358281675889154434541312463987785933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_93c817cd2beaef50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F03AtanH1 = N3.frac (2466132631926059954490225722107548371427873137120315600336661967662987491478735852914352530507158043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e5cd3821a8837883
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-761838601693911144649 : Int) * (2466132631926059954490225722107548371427873137120315600336661967662987491478735852914352530507158043 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1878795035898274368647020496857542800938470718289873660761674412316022345729467817115790834001696770969949573106076761907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F03AtanDown ^ 2)) * q11EdgeS002G004082F03AtanH1) = N3.frac (-1878795035898274368647020496857542800938470718289873660761674412316022345729467817115790834001696770969949573106076761907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1878795035898274368647020496857542800938470718289873660761674412316022345729467817115790834001696770969949573106076761907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945617032535239988789112910493578601751492101434969598297472996001027987942625271574605358281675889154434541312463987785933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082F03AtanDown ^ 2)) * q11EdgeS002G004082F03AtanH1)) = N3.frac (8945617032535239988789112910493578601751492101434969598297472996001027987942625271574605358281675889154434541312463987785933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945617032535239988789112910493578601751492101434969598297472996001027987942625271574605358281675889154434541312463987785933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945617032535239988789112910493578601751492101434969598297472996001027987942625271574605358281675889154434541312463987785933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082F03AtanDown ^ 2)) * q11EdgeS002G004082F03AtanH1)) = q11EdgeS002G004082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F03AtanDown ^ 2) 0 5 q11EdgeS002G004082F03AtanH1 q11EdgeS002G004082F03AtanH0 q11EdgeS002G004082F03AtanH1_exact hBridge33
theorem q11EdgeS002G004082F03AtanP0_exact : (q11EdgeS002G004082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G004082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G004082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cac43e911a3632c7 : q11EdgeS002G004082F03AtanP1 = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G004082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F03AtanP1_exact : (q11EdgeS002G004082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G004082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G004082F03AtanP1 = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cac43e911a3632c7
  have hBridge2 : q11EdgeS002G004082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082F03AtanDown = N3.frac (27601423907) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27601423907 : Int) * (27601423907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (761838601693911144649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanDown) = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F03AtanDown ^ 2) = (q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanDown) := pow_two q11EdgeS002G004082F03AtanDown
  have hBridge10 : (q11EdgeS002G004082F03AtanDown ^ 2) = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (761838601693911144649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (761838601693911144649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F03AtanP0 * (q11EdgeS002G004082F03AtanDown ^ 2)) = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (761838601693911144649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (761838601693911144649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F03AtanP0 * (q11EdgeS002G004082F03AtanDown ^ 2)) = q11EdgeS002G004082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F03AtanDown ^ 2) 0 q11EdgeS002G004082F03AtanP0 q11EdgeS002G004082F03AtanP1 q11EdgeS002G004082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b8a629950794734c : q11EdgeS002G004082F03AtanP2 = N3.frac (580398055030933792796918268766085401333201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G004082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F03AtanP2_exact : (q11EdgeS002G004082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G004082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G004082F03AtanP2 = N3.frac (580398055030933792796918268766085401333201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b8a629950794734c
  have hBridge2 : q11EdgeS002G004082F03AtanP1 = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cac43e911a3632c7
  have hBridge3 : q11EdgeS002G004082F03AtanDown = N3.frac (27601423907) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27601423907 : Int) * (27601423907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (761838601693911144649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanDown) = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F03AtanDown ^ 2) = (q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanDown) := pow_two q11EdgeS002G004082F03AtanDown
  have hBridge10 : (q11EdgeS002G004082F03AtanDown ^ 2) = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (761838601693911144649 : Int) * (761838601693911144649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (580398055030933792796918268766085401333201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F03AtanP1 * (q11EdgeS002G004082F03AtanDown ^ 2)) = N3.frac (580398055030933792796918268766085401333201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (580398055030933792796918268766085401333201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (580398055030933792796918268766085401333201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F03AtanP1 * (q11EdgeS002G004082F03AtanDown ^ 2)) = q11EdgeS002G004082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F03AtanDown ^ 2) 1 q11EdgeS002G004082F03AtanP1 q11EdgeS002G004082F03AtanP2 q11EdgeS002G004082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fb6624145ad2f5d1 : q11EdgeS002G004082F03AtanP3 = N3.frac (442169642670632291146596652251141045477383130361811056557191449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G004082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F03AtanP3_exact : (q11EdgeS002G004082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G004082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G004082F03AtanP3 = N3.frac (442169642670632291146596652251141045477383130361811056557191449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fb6624145ad2f5d1
  have hBridge2 : q11EdgeS002G004082F03AtanP2 = N3.frac (580398055030933792796918268766085401333201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b8a629950794734c
  have hBridge3 : q11EdgeS002G004082F03AtanDown = N3.frac (27601423907) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27601423907 : Int) * (27601423907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (761838601693911144649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanDown) = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F03AtanDown ^ 2) = (q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanDown) := pow_two q11EdgeS002G004082F03AtanDown
  have hBridge10 : (q11EdgeS002G004082F03AtanDown ^ 2) = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (580398055030933792796918268766085401333201 : Int) * (761838601693911144649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (442169642670632291146596652251141045477383130361811056557191449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F03AtanP2 * (q11EdgeS002G004082F03AtanDown ^ 2)) = N3.frac (442169642670632291146596652251141045477383130361811056557191449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (442169642670632291146596652251141045477383130361811056557191449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (442169642670632291146596652251141045477383130361811056557191449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F03AtanP2 * (q11EdgeS002G004082F03AtanDown ^ 2)) = q11EdgeS002G004082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F03AtanDown ^ 2) 2 q11EdgeS002G004082F03AtanP2 q11EdgeS002G004082F03AtanP3 q11EdgeS002G004082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c8de268080f7bbd2 : q11EdgeS002G004082F03AtanP4 = N3.frac (336861902283690851347165645908409106364467626659400251784349705767587644508224906401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G004082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F03AtanP4_exact : (q11EdgeS002G004082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G004082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G004082F03AtanP4 = N3.frac (336861902283690851347165645908409106364467626659400251784349705767587644508224906401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c8de268080f7bbd2
  have hBridge2 : q11EdgeS002G004082F03AtanP3 = N3.frac (442169642670632291146596652251141045477383130361811056557191449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fb6624145ad2f5d1
  have hBridge3 : q11EdgeS002G004082F03AtanDown = N3.frac (27601423907) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27601423907 : Int) * (27601423907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (761838601693911144649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanDown) = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F03AtanDown ^ 2) = (q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanDown) := pow_two q11EdgeS002G004082F03AtanDown
  have hBridge10 : (q11EdgeS002G004082F03AtanDown ^ 2) = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (442169642670632291146596652251141045477383130361811056557191449 : Int) * (761838601693911144649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (336861902283690851347165645908409106364467626659400251784349705767587644508224906401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F03AtanP3 * (q11EdgeS002G004082F03AtanDown ^ 2)) = N3.frac (336861902283690851347165645908409106364467626659400251784349705767587644508224906401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (336861902283690851347165645908409106364467626659400251784349705767587644508224906401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (336861902283690851347165645908409106364467626659400251784349705767587644508224906401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F03AtanP3 * (q11EdgeS002G004082F03AtanDown ^ 2)) = q11EdgeS002G004082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F03AtanDown ^ 2) 3 q11EdgeS002G004082F03AtanP3 q11EdgeS002G004082F03AtanP4 q11EdgeS002G004082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dd3493c4fcb860e4 : q11EdgeS002G004082F03AtanP5 = N3.frac (256634400599757971509139146776884784762479799215930713115165550308257511270324495250025828496848796998249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G004082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F03AtanP5_exact : (q11EdgeS002G004082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G004082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G004082F03AtanP5 = N3.frac (256634400599757971509139146776884784762479799215930713115165550308257511270324495250025828496848796998249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dd3493c4fcb860e4
  have hBridge2 : q11EdgeS002G004082F03AtanP4 = N3.frac (336861902283690851347165645908409106364467626659400251784349705767587644508224906401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c8de268080f7bbd2
  have hBridge3 : q11EdgeS002G004082F03AtanDown = N3.frac (27601423907) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27601423907 : Int) * (27601423907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (761838601693911144649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanDown) = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F03AtanDown ^ 2) = (q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanDown) := pow_two q11EdgeS002G004082F03AtanDown
  have hBridge10 : (q11EdgeS002G004082F03AtanDown ^ 2) = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (336861902283690851347165645908409106364467626659400251784349705767587644508224906401 : Int) * (761838601693911144649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (256634400599757971509139146776884784762479799215930713115165550308257511270324495250025828496848796998249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F03AtanP4 * (q11EdgeS002G004082F03AtanDown ^ 2)) = N3.frac (256634400599757971509139146776884784762479799215930713115165550308257511270324495250025828496848796998249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (256634400599757971509139146776884784762479799215930713115165550308257511270324495250025828496848796998249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (256634400599757971509139146776884784762479799215930713115165550308257511270324495250025828496848796998249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F03AtanP4 * (q11EdgeS002G004082F03AtanDown ^ 2)) = q11EdgeS002G004082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F03AtanDown ^ 2) 4 q11EdgeS002G004082F03AtanP4 q11EdgeS002G004082F03AtanP5 q11EdgeS002G004082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b7868d6b5d0960ea : q11EdgeS002G004082F03AtanP6 = N3.frac (195513992899474644629608492417104638866197067534349902454256248583857384709460710719553710960513806512741929424182598838719601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G004082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F03AtanP6_exact : (q11EdgeS002G004082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G004082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G004082F03AtanP6 = N3.frac (195513992899474644629608492417104638866197067534349902454256248583857384709460710719553710960513806512741929424182598838719601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b7868d6b5d0960ea
  have hBridge2 : q11EdgeS002G004082F03AtanP5 = N3.frac (256634400599757971509139146776884784762479799215930713115165550308257511270324495250025828496848796998249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dd3493c4fcb860e4
  have hBridge3 : q11EdgeS002G004082F03AtanDown = N3.frac (27601423907) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27601423907 : Int) * (27601423907 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (761838601693911144649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanDown) = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F03AtanDown ^ 2) = (q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanDown) := pow_two q11EdgeS002G004082F03AtanDown
  have hBridge10 : (q11EdgeS002G004082F03AtanDown ^ 2) = N3.frac (761838601693911144649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (256634400599757971509139146776884784762479799215930713115165550308257511270324495250025828496848796998249 : Int) * (761838601693911144649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (195513992899474644629608492417104638866197067534349902454256248583857384709460710719553710960513806512741929424182598838719601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F03AtanP5 * (q11EdgeS002G004082F03AtanDown ^ 2)) = N3.frac (195513992899474644629608492417104638866197067534349902454256248583857384709460710719553710960513806512741929424182598838719601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (195513992899474644629608492417104638866197067534349902454256248583857384709460710719553710960513806512741929424182598838719601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (195513992899474644629608492417104638866197067534349902454256248583857384709460710719553710960513806512741929424182598838719601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F03AtanP5 * (q11EdgeS002G004082F03AtanDown ^ 2)) = q11EdgeS002G004082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F03AtanDown ^ 2) 5 q11EdgeS002G004082F03AtanP5 q11EdgeS002G004082F03AtanP6 q11EdgeS002G004082F03AtanP5_exact hBridge19
def q11EdgeS002G004082F03AtanSeries : QI := ⟨((3880474146769399635303757809814019508017285266296638147093643483219085101061169553631328686582087685908433013301021824211571584379354625986529906761410466310773 : Rat) / (45045 * 2 ^ 520)), ((3880474146910018798790139179539139868022177077207460032780796936789666005970731326513881678600712435732756082864543557748680011726824566520719997204946851960203 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G004082F03AtanShifted : QI := ⟨((3880474146769399635303757809814019508017285266296638147093643483219085101061169553631328686582087685908433013301021824211571584379354625986529906761410466310773 : Rat) / (45045 * 2 ^ 520)), ((3880474146910018798790139179539139868022177077207460032780796936789666005970731326513881678600712435732756082864543557748680011726824566520719997204946851960203 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G004082F03AtanPositive : QI := ⟨((4558260425104368619721283270641074002374843451419971050088054570635623856443272511946551022025162856273501974336828317747007848483509366039567421929503146834216793669329593057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4558260425107050717428258127899423967404241246422858304409475387749652193642006715078800567575680764217112639030613218118740354438519648149016722510808736056185892576055155999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G004082F03AtanValue : QI := ⟨((1699513198017 : Rat) / 1099511627776), ((1699513198019 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3aa898ca7b474164 : q11EdgeS002G004082F03AtanSeries.lo = N3.frac (3880474146769399635303757809814019508017285266296638147093643483219085101061169553631328686582087685908433013301021824211571584379354625986529906761410466310773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9469de52d0f4e5af : q11EdgeS002G004082F03AtanSeries.hi = N3.frac (3880474146910018798790139179539139868022177077207460032780796936789666005970731326513881678600712435732756082864543557748680011726824566520719997204946851960203) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F03AtanSeries_exact : atser q11EdgeS002G004082F03AtanRatio = q11EdgeS002G004082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G004082F03AtanRatio q11EdgeS002G004082F03AtanDown q11EdgeS002G004082F03AtanUp q11EdgeS002G004082F03AtanH0 q11EdgeS002G004082F03AtanP6 q11EdgeS002G004082F03AtanSeries
    q11EdgeS002G004082F03AtanDown_exact q11EdgeS002G004082F03AtanUp_exact q11EdgeS002G004082F03AtanH0_exact q11EdgeS002G004082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F03AtanDown = N3.frac (27601423907) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G004082F03AtanUp = N3.frac (6900355977) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G004082F03AtanH0 = N3.frac (8945617032535239988789112910493578601751492101434969598297472996001027987942625271574605358281675889154434541312463987785933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_93c817cd2beaef50
  have hBridge7 : q11EdgeS002G004082F03AtanP6 = N3.frac (195513992899474644629608492417104638866197067534349902454256248583857384709460710719553710960513806512741929424182598838719601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b7868d6b5d0960ea
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (27601423907 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27601423907 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G004082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (27601423907 : Int) * (8945617032535239988789112910493578601751492101434969598297472996001027987942625271574605358281675889154434541312463987785933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (246911767824684569846546233069019811588367266161468838876266057649509689302975684915181679870166149326932691563648422669551207104500231 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanH0) = N3.frac (246911767824684569846546233069019811588367266161468838876266057649509689302975684915181679870166149326932691563648422669551207104500231) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27601423907 : Int) * (195513992899474644629608492417104638866197067534349902454256248583857384709460710719553710960513806512741929424182598838719601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5396464597768587704020005002651700194922053114015898941304026393566616112598205109931900970076093712084367390929940327520425632310901107 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanP6) = N3.frac (5396464597768587704020005002651700194922053114015898941304026393566616112598205109931900970076093712084367390929940327520425632310901107) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5396464597768587704020005002651700194922053114015898941304026393566616112598205109931900970076093712084367390929940327520425632310901107 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5396464597768587704020005002651700194922053114015898941304026393566616112598205109931900970076093712084367390929940327520425632310901107 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanP6) / (13 : Rat)) = N3.frac (5396464597768587704020005002651700194922053114015898941304026393566616112598205109931900970076093712084367390929940327520425632310901107) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((246911767824684569846546233069019811588367266161468838876266057649509689302975684915181679870166149326932691563648422669551207104500231 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5396464597768587704020005002651700194922053114015898941304026393566616112598205109931900970076093712084367390929940327520425632310901107 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3880474146769399635303757809814019508017285266296638147093643483219085101061169553631328686582087685908433013301021824211571584379354625986529906761410466310773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanH0) - ((q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanP6) / (13 : Rat))) = N3.frac (3880474146769399635303757809814019508017285266296638147093643483219085101061169553631328686582087685908433013301021824211571584379354625986529906761410466310773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((246911767824684569846546233069019811588367266161468838876266057649509689302975684915181679870166149326932691563648422669551207104500231 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5396464597768587704020005002651700194922053114015898941304026393566616112598205109931900970076093712084367390929940327520425632310901107 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3880474146769399635341155309476555820806143900965014429444453311299215280724406456538745336242393247320261087023649153636316250398499112456246456393325010982283 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanH0) + ((q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanP6) / (13 : Rat))) = N3.frac (3880474146769399635341155309476555820806143900965014429444453311299215280724406456538745336242393247320261087023649153636316250398499112456246456393325010982283) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6900355977 : Int) * 1099511627776 - (27601423907 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G004082F03AtanUp - q11EdgeS002G004082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3880474146769399635341155309476555820806143900965014429444453311299215280724406456538745336242393247320261087023649153636316250398499112456246456393325010982283 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3880474146910018798790139179539139868022177077207460032780796936789666005970731326513881678600712435732756082864543557748680011726824566520719997204946851960203 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanH0) + ((q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G004082F03AtanUp - q11EdgeS002G004082F03AtanDown)) = N3.frac (3880474146910018798790139179539139868022177077207460032780796936789666005970731326513881678600712435732756082864543557748680011726824566520719997204946851960203) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G004082F03AtanSeries.lo = N3.frac (3880474146769399635303757809814019508017285266296638147093643483219085101061169553631328686582087685908433013301021824211571584379354625986529906761410466310773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3aa898ca7b474164
  have hBridge52 : q11EdgeS002G004082F03AtanSeries.hi = N3.frac (3880474146910018798790139179539139868022177077207460032780796936789666005970731326513881678600712435732756082864543557748680011726824566520719997204946851960203) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9469de52d0f4e5af
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3880474146769399635303757809814019508017285266296638147093643483219085101061169553631328686582087685908433013301021824211571584379354625986529906761410466310773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3880474146769399635303757809814019508017285266296638147093643483219085101061169553631328686582087685908433013301021824211571584379354625986529906761410466310773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanH0) - ((q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanP6) / (13 : Rat))) = q11EdgeS002G004082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3880474146910018798790139179539139868022177077207460032780796936789666005970731326513881678600712435732756082864543557748680011726824566520719997204946851960203 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3880474146910018798790139179539139868022177077207460032780796936789666005970731326513881678600712435732756082864543557748680011726824566520719997204946851960203 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanH0) + ((q11EdgeS002G004082F03AtanDown * q11EdgeS002G004082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G004082F03AtanUp - q11EdgeS002G004082F03AtanDown)) = q11EdgeS002G004082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_251226a8517bce25 : q11EdgeS002G004082F03AtanShifted.lo = N3.frac (3880474146769399635303757809814019508017285266296638147093643483219085101061169553631328686582087685908433013301021824211571584379354625986529906761410466310773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a03f16796bfdd391 : q11EdgeS002G004082F03AtanShifted.hi = N3.frac (3880474146910018798790139179539139868022177077207460032780796936789666005970731326513881678600712435732756082864543557748680011726824566520719997204946851960203) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F03AtanShifted_exact : atanS q11EdgeS002G004082F03AtanReduced = q11EdgeS002G004082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G004082F03AtanReduced q11EdgeS002G004082F03AtanRatio q11EdgeS002G004082F03AtanIndex q11EdgeS002G004082F03AtanSeries q11EdgeS002G004082F03AtanShifted
    q11EdgeS002G004082F03AtanIndex_exact q11EdgeS002G004082F03AtanRatio_exact q11EdgeS002G004082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F03AtanSeries.lo = N3.frac (3880474146769399635303757809814019508017285266296638147093643483219085101061169553631328686582087685908433013301021824211571584379354625986529906761410466310773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3aa898ca7b474164
  have hBridge5 : q11EdgeS002G004082F03AtanSeries.hi = N3.frac (3880474146910018798790139179539139868022177077207460032780796936789666005970731326513881678600712435732756082864543557748680011726824566520719997204946851960203) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9469de52d0f4e5af
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3880474146769399635303757809814019508017285266296638147093643483219085101061169553631328686582087685908433013301021824211571584379354625986529906761410466310773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3880474146769399635303757809814019508017285266296638147093643483219085101061169553631328686582087685908433013301021824211571584379354625986529906761410466310773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G004082F03AtanSeries.lo) = N3.frac (3880474146769399635303757809814019508017285266296638147093643483219085101061169553631328686582087685908433013301021824211571584379354625986529906761410466310773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3880474146910018798790139179539139868022177077207460032780796936789666005970731326513881678600712435732756082864543557748680011726824566520719997204946851960203 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3880474146910018798790139179539139868022177077207460032780796936789666005970731326513881678600712435732756082864543557748680011726824566520719997204946851960203 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G004082F03AtanSeries.hi) = N3.frac (3880474146910018798790139179539139868022177077207460032780796936789666005970731326513881678600712435732756082864543557748680011726824566520719997204946851960203) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G004082F03AtanShifted.lo = N3.frac (3880474146769399635303757809814019508017285266296638147093643483219085101061169553631328686582087685908433013301021824211571584379354625986529906761410466310773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_251226a8517bce25
  have hBridge17 : q11EdgeS002G004082F03AtanShifted.hi = N3.frac (3880474146910018798790139179539139868022177077207460032780796936789666005970731326513881678600712435732756082864543557748680011726824566520719997204946851960203) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a03f16796bfdd391
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3880474146769399635303757809814019508017285266296638147093643483219085101061169553631328686582087685908433013301021824211571584379354625986529906761410466310773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3880474146769399635303757809814019508017285266296638147093643483219085101061169553631328686582087685908433013301021824211571584379354625986529906761410466310773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G004082F03AtanSeries.lo) = q11EdgeS002G004082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3880474146910018798790139179539139868022177077207460032780796936789666005970731326513881678600712435732756082864543557748680011726824566520719997204946851960203 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3880474146910018798790139179539139868022177077207460032780796936789666005970731326513881678600712435732756082864543557748680011726824566520719997204946851960203 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G004082F03AtanSeries.hi) = q11EdgeS002G004082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G004082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_018372337f68c5c2 : q11EdgeS002G004082F03AtanPositive.lo = N3.frac (4558260425104368619721283270641074002374843451419971050088054570635623856443272511946551022025162856273501974336828317747007848483509366039567421929503146834216793669329593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5851ae3edb3867fa : q11EdgeS002G004082F03AtanPositive.hi = N3.frac (4558260425107050717428258127899423967404241246422858304409475387749652193642006715078800567575680764217112639030613218118740354438519648149016722510808736056185892576055155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F03AtanPositive_exact : atanP q11EdgeS002G004082F03AtanMagnitude = q11EdgeS002G004082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G004082F03AtanMagnitude q11EdgeS002G004082F03AtanReduced q11EdgeS002G004082F03AtanShifted q11EdgeS002G004082F03AtanPositive
    q11EdgeS002G004082F03AtanReduced_exact q11EdgeS002G004082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F03AtanMagnitude = N3.frac (1184102016054163770261) (29724925930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt7 : (1 : Int) * 29724925930000000000 < (1184102016054163770261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1154377090124163770260 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G004082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G004082F03AtanShifted.lo = N3.frac (3880474146769399635303757809814019508017285266296638147093643483219085101061169553631328686582087685908433013301021824211571584379354625986529906761410466310773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_251226a8517bce25
  have hBridge24 : q11EdgeS002G004082F03AtanShifted.hi = N3.frac (3880474146910018798790139179539139868022177077207460032780796936789666005970731326513881678600712435732756082864543557748680011726824566520719997204946851960203) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a03f16796bfdd391
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3880474146910018798790139179539139868022177077207460032780796936789666005970731326513881678600712435732756082864543557748680011726824566520719997204946851960203 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4558260425104368619721283270641074002374843451419971050088054570635623856443272511946551022025162856273501974336828317747007848483509366039567421929503146834216793669329593057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082F03AtanShifted.hi) = N3.frac (4558260425104368619721283270641074002374843451419971050088054570635623856443272511946551022025162856273501974336828317747007848483509366039567421929503146834216793669329593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3880474146769399635303757809814019508017285266296638147093643483219085101061169553631328686582087685908433013301021824211571584379354625986529906761410466310773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4558260425107050717428258127899423967404241246422858304409475387749652193642006715078800567575680764217112639030613218118740354438519648149016722510808736056185892576055155999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082F03AtanShifted.lo) = N3.frac (4558260425107050717428258127899423967404241246422858304409475387749652193642006715078800567575680764217112639030613218118740354438519648149016722510808736056185892576055155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G004082F03AtanPositive.lo = N3.frac (4558260425104368619721283270641074002374843451419971050088054570635623856443272511946551022025162856273501974336828317747007848483509366039567421929503146834216793669329593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_018372337f68c5c2
  have hBridge46 : q11EdgeS002G004082F03AtanPositive.hi = N3.frac (4558260425107050717428258127899423967404241246422858304409475387749652193642006715078800567575680764217112639030613218118740354438519648149016722510808736056185892576055155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5851ae3edb3867fa
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4558260425104368619721283270641074002374843451419971050088054570635623856443272511946551022025162856273501974336828317747007848483509366039567421929503146834216793669329593057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4558260425104368619721283270641074002374843451419971050088054570635623856443272511946551022025162856273501974336828317747007848483509366039567421929503146834216793669329593057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082F03AtanShifted.hi) = q11EdgeS002G004082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4558260425107050717428258127899423967404241246422858304409475387749652193642006715078800567575680764217112639030613218118740354438519648149016722510808736056185892576055155999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4558260425107050717428258127899423967404241246422858304409475387749652193642006715078800567575680764217112639030613218118740354438519648149016722510808736056185892576055155999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082F03AtanShifted.lo) = q11EdgeS002G004082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G004082F03AtanValue_exact : atanI q11EdgeS002G004082F03AtanArgument = q11EdgeS002G004082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G004082F03AtanArgument q11EdgeS002G004082F03AtanMagnitude q11EdgeS002G004082F03AtanPositive q11EdgeS002G004082F03AtanValue
    q11EdgeS002G004082F03AtanMagnitude_exact q11EdgeS002G004082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F03AtanArgument = N3.frac (1184102016054163770261) (29724925930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt7 : (0 : Int) * 29724925930000000000 ≤ (1184102016054163770261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1184102016054163770261 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G004082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082F03AtanPositive.lo = N3.frac (4558260425104368619721283270641074002374843451419971050088054570635623856443272511946551022025162856273501974336828317747007848483509366039567421929503146834216793669329593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_018372337f68c5c2
  have hBridge10 : q11EdgeS002G004082F03AtanPositive.hi = N3.frac (4558260425107050717428258127899423967404241246422858304409475387749652193642006715078800567575680764217112639030613218118740354438519648149016722510808736056185892576055155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5851ae3edb3867fa
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1699513198017 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4558260425104368619721283270641074002374843451419971050088054570635623856443272511946551022025162856273501974336828317747007848483509366039567421929503146834216793669329593057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1134744841104996608387771230139767744039031405512455666845167326380737636201620565446227193749673754132475410865627533413609111054382111710441897085274568640112748749737951232 rfl
  have hInt13 : (4558260425104368619721283270641074002374843451419971050088054570635623856443272511946551022025162856273501974336828317747007848483509366039567421929503146834216793669329593057 : Int) * 1099511627776 < ((1699513198017 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1814252757548637602307111367732216332192941413767741402000329867137069300979350741048110832426733301044758402864891334558594715367806038891301773419994269759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G004082F03AtanPositive.lo) = N3.frac (1699513198017) 1099511627776 := root129_rdn_cert (1699513198017 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1699513198019 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4558260425107050717428258127899423967404241246422858304409475387749652193642006715078800567575680764217112639030613218118740354438519648149016722510808736056185892576055155999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1134744858101564770526507249613628944456782204980951528136965770833786391726584887838092170490749455212009995268703785286373989609765434204709667314051049145878453218101428223 rfl
  have hInt17 : (4558260425107050717428258127899423967404241246422858304409475387749652193642006715078800567575680764217112639030613218118740354438519648149016722510808736056185892576055155999 : Int) * 1099511627776 ≤ (1699513198019 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1814252740552069440168375348258355131775190614299245540708531422684020545454386418656245855685657599965223818461815082685829836812422716397034003191217789254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G004082F03AtanPositive.hi) = N3.frac (1699513198019) 1099511627776 := root129_rup_cert (1699513198019 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G004082F03AtanValue.lo = N3.frac (1699513198017) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G004082F03AtanValue.hi = N3.frac (1699513198019) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1699513198017 : Int) * 1099511627776 = (1699513198017 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G004082F03AtanPositive.lo) = q11EdgeS002G004082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1699513198019 : Int) * 1099511627776 = (1699513198019 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G004082F03AtanPositive.hi) = q11EdgeS002G004082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G004082F03 : EV := ⟨⟨((5272343249345 : Rat) / 1099511627776), ((5272343249353 : Rat) / 1099511627776)⟩, ⟨((3902242035199 : Rat) / 2199023255552), ((3902242035201 : Rat) / 2199023255552)⟩, ⟨((1699513198017 : Rat) / 1099511627776), ((1699513198019 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G004082F03AtU_exact : edge q11EdgeS002G004082F03U q11EdgeS002G004082Y = q11EdgeS002G004082F03 := by
  refine q11Edge082_exact q11EdgeS002G004082F03U q11EdgeS002G004082Y q11EdgeS002G004082F03LogArgument q11EdgeS002G004082F03AtanArgument q11EdgeS002G004082F03LogValue q11EdgeS002G004082F03AtanValue q11EdgeS002G004082F03
    q11EdgeS002G004082F03LogArgument_exact q11EdgeS002G004082F03AtanArgument_exact q11EdgeS002G004082F03LogValue_exact q11EdgeS002G004082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F03U = N3.frac (1184102016054163770261) (200842443147102445000) := rfl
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
  have hInt18 : (0 : Int) * 200842443147102445000 ≤ (1184102016054163770261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1184102016054163770261 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G004082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40168488629420489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40168488629420488 rfl
  have hInt22 : (0 : Int) * 40168488629420489 ≤ (5944985186000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5944985186000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G004082F03LogValue.lo = N3.frac (3902242035199) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G004082F03LogValue.hi = N3.frac (3902242035201) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3902242035199 : Int) * (2199023255552 : Int) = (3902242035199 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F03LogValue.lo) = N3.frac (3902242035199) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3902242035201 : Int) * (2199023255552 : Int) = (3902242035201 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F03LogValue.hi) = N3.frac (3902242035201) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G004082F03AtanValue.lo = N3.frac (1699513198017) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G004082F03AtanValue.hi = N3.frac (1699513198019) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3902242035199 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1703218779647 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F03LogValue.lo) - (1 : Rat)) = N3.frac (1703218779647) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (441657203182358691039559024640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1184102016054163770261 : Int) * (1703218779647 : Int) * (441657203182358691039559024640000 : Int) = (2016784790761325219037020890677867 : Int) * 200842443147102445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F03LogValue.lo) - (1 : Rat))) = N3.frac (2016784790761325219037020890677867) (441657203182358691039559024640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5944985186000000 : Int) * (1699513198017 : Int) * (345044689986217727374655488 : Int) = (78934224887676168563765625 : Int) * 40168488629420489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G004082Y * q11EdgeS002G004082F03AtanValue.lo) = N3.frac (78934224887676168563765625) (345044689986217727374655488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (441657203182358691039559024640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (441657203182358691039559024640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2016784790761325219037020890677867 : Int) * 345044689986217727374655488 + (78934224887676168563765625 : Int) * 441657203182358691039559024640000) * (441657203182358691039559024640000 : Int) = (2117820598617550714798640890677867 : Int) * 441657203182358691039559024640000 * 345044689986217727374655488 := rfl
  have hBridge57 : ((q11EdgeS002G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F03AtanValue.lo)) = N3.frac (2117820598617550714798640890677867) (441657203182358691039559024640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3902242035201 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1703218779649 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F03LogValue.hi) - (1 : Rat)) = N3.frac (1703218779649) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441657203182358691039559024640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1184102016054163770261 : Int) * (1703218779649 : Int) * (441657203182358691039559024640000 : Int) = (2016784790763693423069129218218389 : Int) * 200842443147102445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F03LogValue.hi) - (1 : Rat))) = N3.frac (2016784790763693423069129218218389) (441657203182358691039559024640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (26541899229709055951896576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5944985186000000 : Int) * (1699513198019 : Int) * (26541899229709055951896576 : Int) = (6071863452905312227484375 : Int) * 40168488629420489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G004082Y * q11EdgeS002G004082F03AtanValue.hi) = N3.frac (6071863452905312227484375) (26541899229709055951896576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441657203182358691039559024640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (26541899229709055951896576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441657203182358691039559024640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2016784790763693423069129218218389 : Int) * 26541899229709055951896576 + (6071863452905312227484375 : Int) * 441657203182358691039559024640000) * (441657203182358691039559024640000 : Int) = (2117820598620037818534469218218389 : Int) * 441657203182358691039559024640000 * 26541899229709055951896576 := rfl
  have hBridge77 : ((q11EdgeS002G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F03AtanValue.hi)) = N3.frac (2117820598620037818534469218218389) (441657203182358691039559024640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (441657203182358691039559024640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5272343249345 : Int) * 441657203182358691039559024640000 ≤ (2117820598617550714798640890677867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 424026013676413875319490364833792 rfl
  have hInt80 : (2117820598617550714798640890677867 : Int) * 1099511627776 < ((5272343249345 : Int)+1) * 441657203182358691039559024640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17631189505944815720068659806207 rfl
  have hBridge81 : (rdn ((q11EdgeS002G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F03AtanValue.lo))) = N3.frac (5272343249345) 1099511627776 := root129_rdn_cert (5272343249345 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441657203182358691039559024640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5272343249353 : Int)-1) * 441657203182358691039559024640000 < (2117820598620037818534469218218389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67025068428278143813612013092863 rfl
  have hInt84 : (2117820598620037818534469218218389 : Int) * 1099511627776 ≤ (5272343249353 : Int) * 441657203182358691039559024640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 374632134754080547225947011547136 rfl
  have hBridge85 : (rup ((q11EdgeS002G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F03AtanValue.hi))) = N3.frac (5272343249353) 1099511627776 := root129_rup_cert (5272343249353 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G004082F03.g.lo = N3.frac (5272343249345) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5272343249345 : Int) * 1099511627776 = (5272343249345 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F03AtanValue.lo))) = q11EdgeS002G004082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G004082F03.g.hi = N3.frac (5272343249353) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5272343249353 : Int) * 1099511627776 = (5272343249353 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F03AtanValue.hi))) = q11EdgeS002G004082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G004082F03.l.lo = N3.frac (3902242035199) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3902242035199 : Int) * 2199023255552 = (3902242035199 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F03LogValue.lo) = q11EdgeS002G004082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G004082F03.l.hi = N3.frac (3902242035201) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3902242035201 : Int) * 2199023255552 = (3902242035201 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F03LogValue.hi) = q11EdgeS002G004082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G004082F03.a.lo = N3.frac (1699513198017) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1699513198017 : Int) * 1099511627776 = (1699513198017 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G004082F03AtanValue.lo = q11EdgeS002G004082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G004082F03.a.hi = N3.frac (1699513198019) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1699513198019 : Int) * 1099511627776 = (1699513198019 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G004082F03AtanValue.hi = q11EdgeS002G004082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G004082F03_exact : edge (q11EdgeS002G004082X + frequencyEdge 3) q11EdgeS002G004082Y = q11EdgeS002G004082F03 := by
  rw [q11EdgeS002G004082F03U_exact]
  exact q11EdgeS002G004082F03AtU_exact

end Li2Lean.P0.Q11Data
end
