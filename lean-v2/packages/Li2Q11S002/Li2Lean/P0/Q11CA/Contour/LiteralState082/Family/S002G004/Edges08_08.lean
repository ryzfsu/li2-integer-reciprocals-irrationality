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
def q11EdgeS002G004082P08U : Rat := ((230100411105427156511 : Rat) / 200842443147102445000)
def q11EdgeS002G004082P08LogArgument : Rat := ((53829770412430571463499737371994889693121 : Rat) / 40337686969297077871785399324978025000000)
def q11EdgeS002G004082P08AtanArgument : Rat := ((32871487300775308073 : Rat) / 4246417990000000000)
theorem q11EdgeS002G004082P08U_exact : q11EdgeS002G004082X - pinnedEdge 8 = q11EdgeS002G004082P08U := by
  have hBridge1 : q11EdgeS002G004082X = N3.frac (481153465039305212761) (200842443147102445000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481153465039305212761 : Int) * 32 - (40 : Int) * 200842443147102445000) * (200842443147102445000 : Int) = (230100411105427156511 : Int) * 200842443147102445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G004082X - pinnedEdge 8) = N3.frac (230100411105427156511) (200842443147102445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G004082P08U = N3.frac (230100411105427156511) (200842443147102445000) := rfl
  have hInt9 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (230100411105427156511 : Int) * 200842443147102445000 = (230100411105427156511 : Int) * 200842443147102445000 := rfl
  have hBridge12 : (q11EdgeS002G004082X - pinnedEdge 8) = q11EdgeS002G004082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G004082P08LogArgument_exact : q11EdgeS002G004082P08U ^ 2 + q11EdgeS002G004082Y ^ 2 = q11EdgeS002G004082P08LogArgument := by
  have hBridge1 : q11EdgeS002G004082P08U = N3.frac (230100411105427156511) (200842443147102445000) := rfl
  have hInt2 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (230100411105427156511 : Int) * (230100411105427156511 : Int) * (40337686969297077871785399324978025000000 : Int) = (52946199190886585098599737371994889693121 : Int) * 200842443147102445000 * 200842443147102445000 := rfl
  have hBridge6 : (q11EdgeS002G004082P08U * q11EdgeS002G004082P08U) = N3.frac (52946199190886585098599737371994889693121) (40337686969297077871785399324978025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P08U ^ 2) = (q11EdgeS002G004082P08U * q11EdgeS002G004082P08U) := pow_two q11EdgeS002G004082P08U
  have hBridge8 : (q11EdgeS002G004082P08U ^ 2) = N3.frac (52946199190886585098599737371994889693121) (40337686969297077871785399324978025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((52946199190886585098599737371994889693121 : Int) * 1613507478771883114871415972999121 + (35342848861759454596000000000000 : Int) * 40337686969297077871785399324978025000000) * (40337686969297077871785399324978025000000 : Int) = (53829770412430571463499737371994889693121 : Int) * 40337686969297077871785399324978025000000 * 1613507478771883114871415972999121 := rfl
  have hBridge21 : ((q11EdgeS002G004082P08U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = N3.frac (53829770412430571463499737371994889693121) (40337686969297077871785399324978025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G004082P08LogArgument = N3.frac (53829770412430571463499737371994889693121) (40337686969297077871785399324978025000000) := rfl
  have hInt23 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53829770412430571463499737371994889693121 : Int) * 40337686969297077871785399324978025000000 = (53829770412430571463499737371994889693121 : Int) * 40337686969297077871785399324978025000000 := rfl
  have hBridge26 : ((q11EdgeS002G004082P08U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = q11EdgeS002G004082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G004082P08AtanArgument_exact : q11EdgeS002G004082P08U / q11EdgeS002G004082Y = q11EdgeS002G004082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G004082P08U = N3.frac (230100411105427156511) (200842443147102445000) := rfl
  have hBridge2 : q11EdgeS002G004082Y = N3.frac (5944985186000000) (40168488629420489) := rfl
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4246417990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5944985186000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (230100411105427156511 : Int) * 40168488629420489 * (4246417990000000000 : Int) = (32871487300775308073 : Int) * 200842443147102445000 * (5944985186000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G004082P08U / q11EdgeS002G004082Y) = N3.frac (32871487300775308073) (4246417990000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G004082P08AtanArgument = N3.frac (32871487300775308073) (4246417990000000000) := rfl
  have hInt10 : (4246417990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4246417990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (32871487300775308073 : Int) * 4246417990000000000 = (32871487300775308073 : Int) * 4246417990000000000 := rfl
  have hBridge13 : (q11EdgeS002G004082P08U / q11EdgeS002G004082Y) = q11EdgeS002G004082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G004082P08LogK : Int := 1
def q11EdgeS002G004082P08LogDown : Rat := ((733637237727 : Rat) / 1099511627776)
def q11EdgeS002G004082P08LogUp : Rat := ((22926163679 : Rat) / 34359738368)
def q11EdgeS002G004082P08LogY : Rat := ((-365874390049 : Rat) / 1833148865503)
theorem q11EdgeS002G004082P08LogK_exact : logRed q11EdgeS002G004082P08LogArgument = q11EdgeS002G004082P08LogK := by
  have hBridge1 : q11EdgeS002G004082P08LogArgument = N3.frac (53829770412430571463499737371994889693121) (40337686969297077871785399324978025000000) := rfl
  have hInt2 : (40337686969297077871785399324978025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (18417940028112370935843738573179300473281 : Int) * 53829770412430571463499737371994889693121 + (-24578342430438089479159730046288326303846 : Int) * 40337686969297077871785399324978025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G004082P08LogArgument.num = (53829770412430571463499737371994889693121 : Int) ∧ q11EdgeS002G004082P08LogArgument.den = (40337686969297077871785399324978025000000 : Nat) := N3.canonical hInt2 (18417940028112370935843738573179300473281) (-24578342430438089479159730046288326303846) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 53829770412430571463499737371994889693121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (53829770412430571463499737371994889693121 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 53829770412430571463499737371994889693121 = 135 := N3.log2 hInt5 hInt6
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
  have hInt21 : (53829770412430571463499737371994889693121 : Int) * 1 * (80675373938594155743570798649956050000000 : Int) = (53829770412430571463499737371994889693121 : Int) * 40337686969297077871785399324978025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G004082P08LogArgument / pow2z (1 : Int)) = N3.frac (53829770412430571463499737371994889693121) (80675373938594155743570798649956050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (53829770412430571463499737371994889693121 : Int) * 3 ≤ (4 : Int) * 80675373938594155743570798649956050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161212184517084908583783982483839530920637 rfl
  have hBridge42 : (q11EdgeS002G004082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (80675373938594155743570798649956050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80675373938594155743570798649956049999999 rfl
  have hInt45 : (2 : Int) * 80675373938594155743570798649956050000000 ≤ (53829770412430571463499737371994889693121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138563360103402903357614816072569079363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G004082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G004082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G004082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 53829770412430571463499737371994889693121 : Int) - (Nat.log2 40337686969297077871785399324978025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G004082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G004082P08LogDown_exact : rdn (q11EdgeS002G004082P08LogArgument / pow2z q11EdgeS002G004082P08LogK) = q11EdgeS002G004082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G004082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G004082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P08LogArgument = N3.frac (53829770412430571463499737371994889693121) (40337686969297077871785399324978025000000) := rfl
  have hInt10 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80675373938594155743570798649956050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53829770412430571463499737371994889693121 : Int) * 1 * (80675373938594155743570798649956050000000 : Int) = (53829770412430571463499737371994889693121 : Int) * 40337686969297077871785399324978025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P08LogArgument / pow2z q11EdgeS002G004082P08LogK) = N3.frac (53829770412430571463499737371994889693121) (80675373938594155743570798649956050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80675373938594155743570798649956050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (733637237727 : Int) * 80675373938594155743570798649956050000000 ≤ (53829770412430571463499737371994889693121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76879556999578346617544290885137469728896 rfl
  have hInt18 : (53829770412430571463499737371994889693121 : Int) * 1099511627776 < ((733637237727 : Int)+1) * 80675373938594155743570798649956050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3795816939015809126026507764818580271103 rfl
  have hBridge19 : (rdn (q11EdgeS002G004082P08LogArgument / pow2z q11EdgeS002G004082P08LogK)) = N3.frac (733637237727) 1099511627776 := root129_rdn_cert (733637237727 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082P08LogDown = N3.frac (733637237727) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733637237727 : Int) * 1099511627776 = (733637237727 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G004082P08LogArgument / pow2z q11EdgeS002G004082P08LogK)) = q11EdgeS002G004082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082P08LogUp_exact : rup (q11EdgeS002G004082P08LogArgument / pow2z q11EdgeS002G004082P08LogK) = q11EdgeS002G004082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G004082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G004082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P08LogArgument = N3.frac (53829770412430571463499737371994889693121) (40337686969297077871785399324978025000000) := rfl
  have hInt10 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80675373938594155743570798649956050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53829770412430571463499737371994889693121 : Int) * 1 * (80675373938594155743570798649956050000000 : Int) = (53829770412430571463499737371994889693121 : Int) * 40337686969297077871785399324978025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P08LogArgument / pow2z q11EdgeS002G004082P08LogK) = N3.frac (53829770412430571463499737371994889693121) (80675373938594155743570798649956050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80675373938594155743570798649956050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((733637237728 : Int)-1) * 80675373938594155743570798649956050000000 < (53829770412430571463499737371994889693121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76879556999578346617544290885137469728895 rfl
  have hInt18 : (53829770412430571463499737371994889693121 : Int) * 1099511627776 ≤ (733637237728 : Int) * 80675373938594155743570798649956050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3795816939015809126026507764818580271104 rfl
  have hBridge19 : (rup (q11EdgeS002G004082P08LogArgument / pow2z q11EdgeS002G004082P08LogK)) = N3.frac (733637237728) 1099511627776 := root129_rup_cert (733637237728 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082P08LogUp = N3.frac (22926163679) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733637237728 : Int) * 34359738368 = (22926163679 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G004082P08LogArgument / pow2z q11EdgeS002G004082P08LogK)) = q11EdgeS002G004082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082P08LogY_exact : logCoordinate q11EdgeS002G004082P08LogDown = q11EdgeS002G004082P08LogY := by
  have hBridge1 : q11EdgeS002G004082P08LogDown = N3.frac (733637237727) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((733637237727 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-365874390049 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G004082P08LogDown - (1 : Rat)) = N3.frac (-365874390049) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((733637237727 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1833148865503 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G004082P08LogDown + (1 : Rat)) = N3.frac (1833148865503) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-365874390049 : Int) * 1099511627776 * (1833148865503 : Int) = (-365874390049 : Int) * 1099511627776 * (1833148865503 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G004082P08LogDown - (1 : Rat)) / (q11EdgeS002G004082P08LogDown + (1 : Rat))) = N3.frac (-365874390049) (1833148865503) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G004082P08LogDown = ((q11EdgeS002G004082P08LogDown - (1 : Rat)) / (q11EdgeS002G004082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G004082P08LogDown = N3.frac (-365874390049) (1833148865503) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G004082P08LogY = N3.frac (-365874390049) (1833148865503) := rfl
  have hInt23 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-365874390049 : Int) * 1833148865503 = (-365874390049 : Int) * 1833148865503 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G004082P08LogDown = q11EdgeS002G004082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G004082P08LogH0 : Rat := ((215006379387121114078916614453241038416640613149324987137037838525995426651239496200765102228316602242138330305666298855364916 : Rat) / 212120451440882067380496220520144592076295011141506329733668924216451007747972242394399880362099686160809736405954618548654255)
def q11EdgeS002G004082P08LogH1 : Rat := ((21558644985658351283149181071120512258535037501758437909128821963533850544964654870087403872825064261 : Rat) / 63122919025370596365607600929454200079781196253294754920169441687919111433242579550494639243228307695)
def q11EdgeS002G004082P08LogH2 : Rat := ((3867146575871658359269959355899217184136294709442413788995907881590068731296 : Rat) / 18784152490802959942998832397556010367007085942925610620322842675971326615855)
def q11EdgeS002G004082P08LogH3 : Rat := ((1153726385357458521942474895533822179681910840971375 : Rat) / 7825717605332724539247017002649645518334492025038133)
def q11EdgeS002G004082P08LogH4 : Rat := ((38169559017687845929874708 : Rat) / 332683041546398662360857891)
def q11EdgeS002G004082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082P08LogP1 : Rat := ((133864069293727790222401 : Rat) / 3360434763094935983443009)
def q11EdgeS002G004082P08LogP2 : Rat := ((17919589047875955441374040368272808497042204801 : Rat) / 11292521797016918527051972586796025278981950974081)
def q11EdgeS002G004082P08LogP3 : Rat := ((2398789110019992495371163104437188454332430108266864504475803179947201 : Rat) / 37947782809702949379795621005163657307085022106920425495601702375699649729)
def q11EdgeS002G004082P08LogP4 : Rat := ((321111671644755891275579906762147320775676377045228790903473355348653240201655769439227449601 : Rat) / 127521048536102214880015355413038788039962012632918696808423114521048709966146625354534624733794561)
def q11EdgeS002G004082P08LogP5 : Rat := ((42985315064078367844706096573143377493712111088121357258822114307738896719595995258128167392304549326691735808712001 : Rat) / 428526164527034479556558021252817357729888911396982484310442271144345470197923722008888647196160982143049972537282057674049)
def q11EdgeS002G004082P08LogP6 : Rat := ((5754189194350507660356542625786606664697783313163400032596063105960602518914695035998361560002341346376806900918269748154476535801147734401 : Rat) / 1440034220172386671261905095257012518203367781799385850693745083988990036502409058063240040548866413160270853932197916443205484142704322493289773441)
theorem q11EdgeS002G004082P08LogH6_exact : hsum (q11EdgeS002G004082P08LogY ^ 2) 6 0 = q11EdgeS002G004082P08LogH6 := by
  have hBridge1 : q11EdgeS002G004082P08LogY = N3.frac (-365874390049) (1833148865503) := rfl
  have hInt2 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365874390049 : Int) * (-365874390049 : Int) * (3360434763094935983443009 : Int) = (133864069293727790222401 : Int) * 1833148865503 * 1833148865503 := rfl
  have hBridge6 : (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogY) = N3.frac (133864069293727790222401) (3360434763094935983443009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P08LogY ^ 2) = (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogY) := pow_two q11EdgeS002G004082P08LogY
  have hBridge8 : (q11EdgeS002G004082P08LogY ^ 2) = N3.frac (133864069293727790222401) (3360434763094935983443009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G004082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G004082P08LogH5_exact : hsum (q11EdgeS002G004082P08LogY ^ 2) 5 1 = q11EdgeS002G004082P08LogH5 := by
  have hBridge1 : q11EdgeS002G004082P08LogY = N3.frac (-365874390049) (1833148865503) := rfl
  have hInt2 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365874390049 : Int) * (-365874390049 : Int) * (3360434763094935983443009 : Int) = (133864069293727790222401 : Int) * 1833148865503 * 1833148865503 := rfl
  have hBridge6 : (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogY) = N3.frac (133864069293727790222401) (3360434763094935983443009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P08LogY ^ 2) = (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogY) := pow_two q11EdgeS002G004082P08LogY
  have hBridge8 : (q11EdgeS002G004082P08LogY ^ 2) = N3.frac (133864069293727790222401) (3360434763094935983443009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133864069293727790222401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3360434763094935983443009 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G004082P08LogY ^ 2) * q11EdgeS002G004082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082P08LogY ^ 2) * q11EdgeS002G004082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082P08LogY ^ 2) * q11EdgeS002G004082P08LogH6)) = q11EdgeS002G004082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P08LogY ^ 2) 5 0 q11EdgeS002G004082P08LogH6 q11EdgeS002G004082P08LogH5 q11EdgeS002G004082P08LogH6_exact hBridge32
theorem q11EdgeS002G004082P08LogH4_exact : hsum (q11EdgeS002G004082P08LogY ^ 2) 4 2 = q11EdgeS002G004082P08LogH4 := by
  have hBridge1 : q11EdgeS002G004082P08LogY = N3.frac (-365874390049) (1833148865503) := rfl
  have hInt2 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365874390049 : Int) * (-365874390049 : Int) * (3360434763094935983443009 : Int) = (133864069293727790222401 : Int) * 1833148865503 * 1833148865503 := rfl
  have hBridge6 : (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogY) = N3.frac (133864069293727790222401) (3360434763094935983443009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P08LogY ^ 2) = (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogY) := pow_two q11EdgeS002G004082P08LogY
  have hBridge8 : (q11EdgeS002G004082P08LogY ^ 2) = N3.frac (133864069293727790222401) (3360434763094935983443009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P08LogH4 = N3.frac (38169559017687845929874708) (332683041546398662360857891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36964782394044295817873099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133864069293727790222401 : Int) * (1 : Int) * (36964782394044295817873099 : Int) = (133864069293727790222401 : Int) * 3360434763094935983443009 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G004082P08LogY ^ 2) * q11EdgeS002G004082P08LogH5) = N3.frac (133864069293727790222401) (36964782394044295817873099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36964782394044295817873099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (332683041546398662360857891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36964782394044295817873099 + (133864069293727790222401 : Int) * 9) * (332683041546398662360857891 : Int) = (38169559017687845929874708 : Int) * 9 * 36964782394044295817873099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082P08LogY ^ 2) * q11EdgeS002G004082P08LogH5)) = N3.frac (38169559017687845929874708) (332683041546398662360857891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (332683041546398662360857891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (332683041546398662360857891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38169559017687845929874708 : Int) * 332683041546398662360857891 = (38169559017687845929874708 : Int) * 332683041546398662360857891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082P08LogY ^ 2) * q11EdgeS002G004082P08LogH5)) = q11EdgeS002G004082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P08LogY ^ 2) 4 1 q11EdgeS002G004082P08LogH5 q11EdgeS002G004082P08LogH4 q11EdgeS002G004082P08LogH5_exact hBridge32
theorem q11EdgeS002G004082P08LogH3_exact : hsum (q11EdgeS002G004082P08LogY ^ 2) 3 3 = q11EdgeS002G004082P08LogH3 := by
  have hBridge1 : q11EdgeS002G004082P08LogY = N3.frac (-365874390049) (1833148865503) := rfl
  have hInt2 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365874390049 : Int) * (-365874390049 : Int) * (3360434763094935983443009 : Int) = (133864069293727790222401 : Int) * 1833148865503 * 1833148865503 := rfl
  have hBridge6 : (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogY) = N3.frac (133864069293727790222401) (3360434763094935983443009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P08LogY ^ 2) = (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogY) := pow_two q11EdgeS002G004082P08LogY
  have hBridge8 : (q11EdgeS002G004082P08LogY ^ 2) = N3.frac (133864069293727790222401) (3360434763094935983443009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P08LogH3 = N3.frac (1153726385357458521942474895533822179681910840971375) (7825717605332724539247017002649645518334492025038133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P08LogH4 = N3.frac (38169559017687845929874708) (332683041546398662360857891) := rfl
  have hInt19 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (332683041546398662360857891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1117959657904674934178145286092806502619213146434019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133864069293727790222401 : Int) * (38169559017687845929874708 : Int) * (1117959657904674934178145286092806502619213146434019 : Int) = (5109532493254798252047087063002239580385384933908 : Int) * 3360434763094935983443009 * 332683041546398662360857891 := rfl
  have hBridge23 : ((q11EdgeS002G004082P08LogY ^ 2) * q11EdgeS002G004082P08LogH4) = N3.frac (5109532493254798252047087063002239580385384933908) (1117959657904674934178145286092806502619213146434019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1117959657904674934178145286092806502619213146434019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7825717605332724539247017002649645518334492025038133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1117959657904674934178145286092806502619213146434019 + (5109532493254798252047087063002239580385384933908 : Int) * 7) * (7825717605332724539247017002649645518334492025038133 : Int) = (1153726385357458521942474895533822179681910840971375 : Int) * 7 * 1117959657904674934178145286092806502619213146434019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082P08LogY ^ 2) * q11EdgeS002G004082P08LogH4)) = N3.frac (1153726385357458521942474895533822179681910840971375) (7825717605332724539247017002649645518334492025038133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7825717605332724539247017002649645518334492025038133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7825717605332724539247017002649645518334492025038133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1153726385357458521942474895533822179681910840971375 : Int) * 7825717605332724539247017002649645518334492025038133 = (1153726385357458521942474895533822179681910840971375 : Int) * 7825717605332724539247017002649645518334492025038133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082P08LogY ^ 2) * q11EdgeS002G004082P08LogH4)) = q11EdgeS002G004082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P08LogY ^ 2) 3 2 q11EdgeS002G004082P08LogH4 q11EdgeS002G004082P08LogH3 q11EdgeS002G004082P08LogH4_exact hBridge32
theorem q11EdgeS002G004082P08LogH2_exact : hsum (q11EdgeS002G004082P08LogY ^ 2) 2 4 = q11EdgeS002G004082P08LogH2 := by
  have hBridge1 : q11EdgeS002G004082P08LogY = N3.frac (-365874390049) (1833148865503) := rfl
  have hInt2 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365874390049 : Int) * (-365874390049 : Int) * (3360434763094935983443009 : Int) = (133864069293727790222401 : Int) * 1833148865503 * 1833148865503 := rfl
  have hBridge6 : (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogY) = N3.frac (133864069293727790222401) (3360434763094935983443009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P08LogY ^ 2) = (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogY) := pow_two q11EdgeS002G004082P08LogY
  have hBridge8 : (q11EdgeS002G004082P08LogY ^ 2) = N3.frac (133864069293727790222401) (3360434763094935983443009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P08LogH2 = N3.frac (3867146575871658359269959355899217184136294709442413788995907881590068731296) (18784152490802959942998832397556010367007085942925610620322842675971326615855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P08LogH3 = N3.frac (1153726385357458521942474895533822179681910840971375) (7825717605332724539247017002649645518334492025038133) := rfl
  have hInt19 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7825717605332724539247017002649645518334492025038133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3756830498160591988599766479511202073401417188585122124064568535194265323171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133864069293727790222401 : Int) * (1153726385357458521942474895533822179681910840971375 : Int) * (3756830498160591988599766479511202073401417188585122124064568535194265323171 : Int) = (22063215542213274134038575277603022146975504171458332986267869279160681625 : Int) * 3360434763094935983443009 * 7825717605332724539247017002649645518334492025038133 := rfl
  have hBridge23 : ((q11EdgeS002G004082P08LogY ^ 2) * q11EdgeS002G004082P08LogH3) = N3.frac (22063215542213274134038575277603022146975504171458332986267869279160681625) (3756830498160591988599766479511202073401417188585122124064568535194265323171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3756830498160591988599766479511202073401417188585122124064568535194265323171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18784152490802959942998832397556010367007085942925610620322842675971326615855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3756830498160591988599766479511202073401417188585122124064568535194265323171 + (22063215542213274134038575277603022146975504171458332986267869279160681625 : Int) * 5) * (18784152490802959942998832397556010367007085942925610620322842675971326615855 : Int) = (3867146575871658359269959355899217184136294709442413788995907881590068731296 : Int) * 5 * 3756830498160591988599766479511202073401417188585122124064568535194265323171 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082P08LogY ^ 2) * q11EdgeS002G004082P08LogH3)) = N3.frac (3867146575871658359269959355899217184136294709442413788995907881590068731296) (18784152490802959942998832397556010367007085942925610620322842675971326615855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18784152490802959942998832397556010367007085942925610620322842675971326615855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18784152490802959942998832397556010367007085942925610620322842675971326615855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3867146575871658359269959355899217184136294709442413788995907881590068731296 : Int) * 18784152490802959942998832397556010367007085942925610620322842675971326615855 = (3867146575871658359269959355899217184136294709442413788995907881590068731296 : Int) * 18784152490802959942998832397556010367007085942925610620322842675971326615855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082P08LogY ^ 2) * q11EdgeS002G004082P08LogH3)) = q11EdgeS002G004082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P08LogY ^ 2) 2 3 q11EdgeS002G004082P08LogH3 q11EdgeS002G004082P08LogH2 q11EdgeS002G004082P08LogH3_exact hBridge32
theorem q11EdgeS002G004082P08LogH1_exact : hsum (q11EdgeS002G004082P08LogY ^ 2) 1 5 = q11EdgeS002G004082P08LogH1 := by
  have hBridge1 : q11EdgeS002G004082P08LogY = N3.frac (-365874390049) (1833148865503) := rfl
  have hInt2 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365874390049 : Int) * (-365874390049 : Int) * (3360434763094935983443009 : Int) = (133864069293727790222401 : Int) * 1833148865503 * 1833148865503 := rfl
  have hBridge6 : (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogY) = N3.frac (133864069293727790222401) (3360434763094935983443009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P08LogY ^ 2) = (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogY) := pow_two q11EdgeS002G004082P08LogY
  have hBridge8 : (q11EdgeS002G004082P08LogY ^ 2) = N3.frac (133864069293727790222401) (3360434763094935983443009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P08LogH1 = N3.frac (21558644985658351283149181071120512258535037501758437909128821963533850544964654870087403872825064261) (63122919025370596365607600929454200079781196253294754920169441687919111433242579550494639243228307695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P08LogH2 = N3.frac (3867146575871658359269959355899217184136294709442413788995907881590068731296) (18784152490802959942998832397556010367007085942925610620322842675971326615855) := rfl
  have hInt19 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18784152490802959942998832397556010367007085942925610620322842675971326615855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63122919025370596365607600929454200079781196253294754920169441687919111433242579550494639243228307695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133864069293727790222401 : Int) * (3867146575871658359269959355899217184136294709442413788995907881590068731296 : Int) * (63122919025370596365607600929454200079781196253294754920169441687919111433242579550494639243228307695 : Int) = (517671977201485827946647427969112231941305417326852935739008067560813400550461686589190791748961696 : Int) * 3360434763094935983443009 * 18784152490802959942998832397556010367007085942925610620322842675971326615855 := rfl
  have hBridge23 : ((q11EdgeS002G004082P08LogY ^ 2) * q11EdgeS002G004082P08LogH2) = N3.frac (517671977201485827946647427969112231941305417326852935739008067560813400550461686589190791748961696) (63122919025370596365607600929454200079781196253294754920169441687919111433242579550494639243228307695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63122919025370596365607600929454200079781196253294754920169441687919111433242579550494639243228307695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (63122919025370596365607600929454200079781196253294754920169441687919111433242579550494639243228307695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63122919025370596365607600929454200079781196253294754920169441687919111433242579550494639243228307695 + (517671977201485827946647427969112231941305417326852935739008067560813400550461686589190791748961696 : Int) * 3) * (63122919025370596365607600929454200079781196253294754920169441687919111433242579550494639243228307695 : Int) = (21558644985658351283149181071120512258535037501758437909128821963533850544964654870087403872825064261 : Int) * 3 * 63122919025370596365607600929454200079781196253294754920169441687919111433242579550494639243228307695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082P08LogY ^ 2) * q11EdgeS002G004082P08LogH2)) = N3.frac (21558644985658351283149181071120512258535037501758437909128821963533850544964654870087403872825064261) (63122919025370596365607600929454200079781196253294754920169441687919111433242579550494639243228307695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63122919025370596365607600929454200079781196253294754920169441687919111433242579550494639243228307695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63122919025370596365607600929454200079781196253294754920169441687919111433242579550494639243228307695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21558644985658351283149181071120512258535037501758437909128821963533850544964654870087403872825064261 : Int) * 63122919025370596365607600929454200079781196253294754920169441687919111433242579550494639243228307695 = (21558644985658351283149181071120512258535037501758437909128821963533850544964654870087403872825064261 : Int) * 63122919025370596365607600929454200079781196253294754920169441687919111433242579550494639243228307695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082P08LogY ^ 2) * q11EdgeS002G004082P08LogH2)) = q11EdgeS002G004082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P08LogY ^ 2) 1 4 q11EdgeS002G004082P08LogH2 q11EdgeS002G004082P08LogH1 q11EdgeS002G004082P08LogH2_exact hBridge32
theorem q11EdgeS002G004082P08LogH0_exact : hsum (q11EdgeS002G004082P08LogY ^ 2) 0 6 = q11EdgeS002G004082P08LogH0 := by
  have hBridge1 : q11EdgeS002G004082P08LogY = N3.frac (-365874390049) (1833148865503) := rfl
  have hInt2 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365874390049 : Int) * (-365874390049 : Int) * (3360434763094935983443009 : Int) = (133864069293727790222401 : Int) * 1833148865503 * 1833148865503 := rfl
  have hBridge6 : (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogY) = N3.frac (133864069293727790222401) (3360434763094935983443009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P08LogY ^ 2) = (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogY) := pow_two q11EdgeS002G004082P08LogY
  have hBridge8 : (q11EdgeS002G004082P08LogY ^ 2) = N3.frac (133864069293727790222401) (3360434763094935983443009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P08LogH0 = N3.frac (215006379387121114078916614453241038416640613149324987137037838525995426651239496200765102228316602242138330305666298855364916) (212120451440882067380496220520144592076295011141506329733668924216451007747972242394399880362099686160809736405954618548654255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P08LogH1 = N3.frac (21558644985658351283149181071120512258535037501758437909128821963533850544964654870087403872825064261) (63122919025370596365607600929454200079781196253294754920169441687919111433242579550494639243228307695) := rfl
  have hInt19 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (63122919025370596365607600929454200079781196253294754920169441687919111433242579550494639243228307695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212120451440882067380496220520144592076295011141506329733668924216451007747972242394399880362099686160809736405954618548654255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133864069293727790222401 : Int) * (21558644985658351283149181071120512258535037501758437909128821963533850544964654870087403872825064261 : Int) * (212120451440882067380496220520144592076295011141506329733668924216451007747972242394399880362099686160809736405954618548654255 : Int) = (2885927946239046698420393933096446340345602007818657403368914309544418903267253806365221866216916081328593899711680306710661 : Int) * 3360434763094935983443009 * 63122919025370596365607600929454200079781196253294754920169441687919111433242579550494639243228307695 := rfl
  have hBridge23 : ((q11EdgeS002G004082P08LogY ^ 2) * q11EdgeS002G004082P08LogH1) = N3.frac (2885927946239046698420393933096446340345602007818657403368914309544418903267253806365221866216916081328593899711680306710661) (212120451440882067380496220520144592076295011141506329733668924216451007747972242394399880362099686160809736405954618548654255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212120451440882067380496220520144592076295011141506329733668924216451007747972242394399880362099686160809736405954618548654255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (212120451440882067380496220520144592076295011141506329733668924216451007747972242394399880362099686160809736405954618548654255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 212120451440882067380496220520144592076295011141506329733668924216451007747972242394399880362099686160809736405954618548654255 + (2885927946239046698420393933096446340345602007818657403368914309544418903267253806365221866216916081328593899711680306710661 : Int) * 1) * (212120451440882067380496220520144592076295011141506329733668924216451007747972242394399880362099686160809736405954618548654255 : Int) = (215006379387121114078916614453241038416640613149324987137037838525995426651239496200765102228316602242138330305666298855364916 : Int) * 1 * 212120451440882067380496220520144592076295011141506329733668924216451007747972242394399880362099686160809736405954618548654255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082P08LogY ^ 2) * q11EdgeS002G004082P08LogH1)) = N3.frac (215006379387121114078916614453241038416640613149324987137037838525995426651239496200765102228316602242138330305666298855364916) (212120451440882067380496220520144592076295011141506329733668924216451007747972242394399880362099686160809736405954618548654255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (212120451440882067380496220520144592076295011141506329733668924216451007747972242394399880362099686160809736405954618548654255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (212120451440882067380496220520144592076295011141506329733668924216451007747972242394399880362099686160809736405954618548654255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (215006379387121114078916614453241038416640613149324987137037838525995426651239496200765102228316602242138330305666298855364916 : Int) * 212120451440882067380496220520144592076295011141506329733668924216451007747972242394399880362099686160809736405954618548654255 = (215006379387121114078916614453241038416640613149324987137037838525995426651239496200765102228316602242138330305666298855364916 : Int) * 212120451440882067380496220520144592076295011141506329733668924216451007747972242394399880362099686160809736405954618548654255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082P08LogY ^ 2) * q11EdgeS002G004082P08LogH1)) = q11EdgeS002G004082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P08LogY ^ 2) 0 5 q11EdgeS002G004082P08LogH1 q11EdgeS002G004082P08LogH0 q11EdgeS002G004082P08LogH1_exact hBridge32
theorem q11EdgeS002G004082P08LogP0_exact : (q11EdgeS002G004082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G004082P08LogP0 := by
  have hBridge1 : q11EdgeS002G004082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G004082P08LogP1_exact : (q11EdgeS002G004082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G004082P08LogP1 := by
  have hBridge1 : q11EdgeS002G004082P08LogP1 = N3.frac (133864069293727790222401) (3360434763094935983443009) := rfl
  have hBridge2 : q11EdgeS002G004082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082P08LogY = N3.frac (-365874390049) (1833148865503) := rfl
  have hInt4 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365874390049 : Int) * (-365874390049 : Int) * (3360434763094935983443009 : Int) = (133864069293727790222401 : Int) * 1833148865503 * 1833148865503 := rfl
  have hBridge8 : (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogY) = N3.frac (133864069293727790222401) (3360434763094935983443009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P08LogY ^ 2) = (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogY) := pow_two q11EdgeS002G004082P08LogY
  have hBridge10 : (q11EdgeS002G004082P08LogY ^ 2) = N3.frac (133864069293727790222401) (3360434763094935983443009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133864069293727790222401 : Int) * (3360434763094935983443009 : Int) = (133864069293727790222401 : Int) * 1 * 3360434763094935983443009 := rfl
  have hBridge15 : (q11EdgeS002G004082P08LogP0 * (q11EdgeS002G004082P08LogY ^ 2)) = N3.frac (133864069293727790222401) (3360434763094935983443009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133864069293727790222401 : Int) * 3360434763094935983443009 = (133864069293727790222401 : Int) * 3360434763094935983443009 := rfl
  have hBridge19 : (q11EdgeS002G004082P08LogP0 * (q11EdgeS002G004082P08LogY ^ 2)) = q11EdgeS002G004082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P08LogY ^ 2) 0 q11EdgeS002G004082P08LogP0 q11EdgeS002G004082P08LogP1 q11EdgeS002G004082P08LogP0_exact hBridge19
theorem q11EdgeS002G004082P08LogP2_exact : (q11EdgeS002G004082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G004082P08LogP2 := by
  have hBridge1 : q11EdgeS002G004082P08LogP2 = N3.frac (17919589047875955441374040368272808497042204801) (11292521797016918527051972586796025278981950974081) := rfl
  have hBridge2 : q11EdgeS002G004082P08LogP1 = N3.frac (133864069293727790222401) (3360434763094935983443009) := rfl
  have hBridge3 : q11EdgeS002G004082P08LogY = N3.frac (-365874390049) (1833148865503) := rfl
  have hInt4 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365874390049 : Int) * (-365874390049 : Int) * (3360434763094935983443009 : Int) = (133864069293727790222401 : Int) * 1833148865503 * 1833148865503 := rfl
  have hBridge8 : (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogY) = N3.frac (133864069293727790222401) (3360434763094935983443009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P08LogY ^ 2) = (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogY) := pow_two q11EdgeS002G004082P08LogY
  have hBridge10 : (q11EdgeS002G004082P08LogY ^ 2) = N3.frac (133864069293727790222401) (3360434763094935983443009) := hBridge9.trans hBridge8
  have hInt11 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11292521797016918527051972586796025278981950974081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133864069293727790222401 : Int) * (133864069293727790222401 : Int) * (11292521797016918527051972586796025278981950974081 : Int) = (17919589047875955441374040368272808497042204801 : Int) * 3360434763094935983443009 * 3360434763094935983443009 := rfl
  have hBridge15 : (q11EdgeS002G004082P08LogP1 * (q11EdgeS002G004082P08LogY ^ 2)) = N3.frac (17919589047875955441374040368272808497042204801) (11292521797016918527051972586796025278981950974081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11292521797016918527051972586796025278981950974081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11292521797016918527051972586796025278981950974081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17919589047875955441374040368272808497042204801 : Int) * 11292521797016918527051972586796025278981950974081 = (17919589047875955441374040368272808497042204801 : Int) * 11292521797016918527051972586796025278981950974081 := rfl
  have hBridge19 : (q11EdgeS002G004082P08LogP1 * (q11EdgeS002G004082P08LogY ^ 2)) = q11EdgeS002G004082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P08LogY ^ 2) 1 q11EdgeS002G004082P08LogP1 q11EdgeS002G004082P08LogP2 q11EdgeS002G004082P08LogP1_exact hBridge19
theorem q11EdgeS002G004082P08LogP3_exact : (q11EdgeS002G004082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G004082P08LogP3 := by
  have hBridge1 : q11EdgeS002G004082P08LogP3 = N3.frac (2398789110019992495371163104437188454332430108266864504475803179947201) (37947782809702949379795621005163657307085022106920425495601702375699649729) := rfl
  have hBridge2 : q11EdgeS002G004082P08LogP2 = N3.frac (17919589047875955441374040368272808497042204801) (11292521797016918527051972586796025278981950974081) := rfl
  have hBridge3 : q11EdgeS002G004082P08LogY = N3.frac (-365874390049) (1833148865503) := rfl
  have hInt4 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365874390049 : Int) * (-365874390049 : Int) * (3360434763094935983443009 : Int) = (133864069293727790222401 : Int) * 1833148865503 * 1833148865503 := rfl
  have hBridge8 : (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogY) = N3.frac (133864069293727790222401) (3360434763094935983443009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P08LogY ^ 2) = (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogY) := pow_two q11EdgeS002G004082P08LogY
  have hBridge10 : (q11EdgeS002G004082P08LogY ^ 2) = N3.frac (133864069293727790222401) (3360434763094935983443009) := hBridge9.trans hBridge8
  have hInt11 : (11292521797016918527051972586796025278981950974081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37947782809702949379795621005163657307085022106920425495601702375699649729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17919589047875955441374040368272808497042204801 : Int) * (133864069293727790222401 : Int) * (37947782809702949379795621005163657307085022106920425495601702375699649729 : Int) = (2398789110019992495371163104437188454332430108266864504475803179947201 : Int) * 11292521797016918527051972586796025278981950974081 * 3360434763094935983443009 := rfl
  have hBridge15 : (q11EdgeS002G004082P08LogP2 * (q11EdgeS002G004082P08LogY ^ 2)) = N3.frac (2398789110019992495371163104437188454332430108266864504475803179947201) (37947782809702949379795621005163657307085022106920425495601702375699649729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37947782809702949379795621005163657307085022106920425495601702375699649729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37947782809702949379795621005163657307085022106920425495601702375699649729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2398789110019992495371163104437188454332430108266864504475803179947201 : Int) * 37947782809702949379795621005163657307085022106920425495601702375699649729 = (2398789110019992495371163104437188454332430108266864504475803179947201 : Int) * 37947782809702949379795621005163657307085022106920425495601702375699649729 := rfl
  have hBridge19 : (q11EdgeS002G004082P08LogP2 * (q11EdgeS002G004082P08LogY ^ 2)) = q11EdgeS002G004082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P08LogY ^ 2) 2 q11EdgeS002G004082P08LogP2 q11EdgeS002G004082P08LogP3 q11EdgeS002G004082P08LogP2_exact hBridge19
theorem q11EdgeS002G004082P08LogP4_exact : (q11EdgeS002G004082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G004082P08LogP4 := by
  have hBridge1 : q11EdgeS002G004082P08LogP4 = N3.frac (321111671644755891275579906762147320775676377045228790903473355348653240201655769439227449601) (127521048536102214880015355413038788039962012632918696808423114521048709966146625354534624733794561) := rfl
  have hBridge2 : q11EdgeS002G004082P08LogP3 = N3.frac (2398789110019992495371163104437188454332430108266864504475803179947201) (37947782809702949379795621005163657307085022106920425495601702375699649729) := rfl
  have hBridge3 : q11EdgeS002G004082P08LogY = N3.frac (-365874390049) (1833148865503) := rfl
  have hInt4 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365874390049 : Int) * (-365874390049 : Int) * (3360434763094935983443009 : Int) = (133864069293727790222401 : Int) * 1833148865503 * 1833148865503 := rfl
  have hBridge8 : (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogY) = N3.frac (133864069293727790222401) (3360434763094935983443009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P08LogY ^ 2) = (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogY) := pow_two q11EdgeS002G004082P08LogY
  have hBridge10 : (q11EdgeS002G004082P08LogY ^ 2) = N3.frac (133864069293727790222401) (3360434763094935983443009) := hBridge9.trans hBridge8
  have hInt11 : (37947782809702949379795621005163657307085022106920425495601702375699649729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127521048536102214880015355413038788039962012632918696808423114521048709966146625354534624733794561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2398789110019992495371163104437188454332430108266864504475803179947201 : Int) * (133864069293727790222401 : Int) * (127521048536102214880015355413038788039962012632918696808423114521048709966146625354534624733794561 : Int) = (321111671644755891275579906762147320775676377045228790903473355348653240201655769439227449601 : Int) * 37947782809702949379795621005163657307085022106920425495601702375699649729 * 3360434763094935983443009 := rfl
  have hBridge15 : (q11EdgeS002G004082P08LogP3 * (q11EdgeS002G004082P08LogY ^ 2)) = N3.frac (321111671644755891275579906762147320775676377045228790903473355348653240201655769439227449601) (127521048536102214880015355413038788039962012632918696808423114521048709966146625354534624733794561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127521048536102214880015355413038788039962012632918696808423114521048709966146625354534624733794561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127521048536102214880015355413038788039962012632918696808423114521048709966146625354534624733794561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (321111671644755891275579906762147320775676377045228790903473355348653240201655769439227449601 : Int) * 127521048536102214880015355413038788039962012632918696808423114521048709966146625354534624733794561 = (321111671644755891275579906762147320775676377045228790903473355348653240201655769439227449601 : Int) * 127521048536102214880015355413038788039962012632918696808423114521048709966146625354534624733794561 := rfl
  have hBridge19 : (q11EdgeS002G004082P08LogP3 * (q11EdgeS002G004082P08LogY ^ 2)) = q11EdgeS002G004082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P08LogY ^ 2) 3 q11EdgeS002G004082P08LogP3 q11EdgeS002G004082P08LogP4 q11EdgeS002G004082P08LogP3_exact hBridge19
theorem q11EdgeS002G004082P08LogP5_exact : (q11EdgeS002G004082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G004082P08LogP5 := by
  have hBridge1 : q11EdgeS002G004082P08LogP5 = N3.frac (42985315064078367844706096573143377493712111088121357258822114307738896719595995258128167392304549326691735808712001) (428526164527034479556558021252817357729888911396982484310442271144345470197923722008888647196160982143049972537282057674049) := rfl
  have hBridge2 : q11EdgeS002G004082P08LogP4 = N3.frac (321111671644755891275579906762147320775676377045228790903473355348653240201655769439227449601) (127521048536102214880015355413038788039962012632918696808423114521048709966146625354534624733794561) := rfl
  have hBridge3 : q11EdgeS002G004082P08LogY = N3.frac (-365874390049) (1833148865503) := rfl
  have hInt4 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365874390049 : Int) * (-365874390049 : Int) * (3360434763094935983443009 : Int) = (133864069293727790222401 : Int) * 1833148865503 * 1833148865503 := rfl
  have hBridge8 : (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogY) = N3.frac (133864069293727790222401) (3360434763094935983443009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P08LogY ^ 2) = (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogY) := pow_two q11EdgeS002G004082P08LogY
  have hBridge10 : (q11EdgeS002G004082P08LogY ^ 2) = N3.frac (133864069293727790222401) (3360434763094935983443009) := hBridge9.trans hBridge8
  have hInt11 : (127521048536102214880015355413038788039962012632918696808423114521048709966146625354534624733794561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (428526164527034479556558021252817357729888911396982484310442271144345470197923722008888647196160982143049972537282057674049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (321111671644755891275579906762147320775676377045228790903473355348653240201655769439227449601 : Int) * (133864069293727790222401 : Int) * (428526164527034479556558021252817357729888911396982484310442271144345470197923722008888647196160982143049972537282057674049 : Int) = (42985315064078367844706096573143377493712111088121357258822114307738896719595995258128167392304549326691735808712001 : Int) * 127521048536102214880015355413038788039962012632918696808423114521048709966146625354534624733794561 * 3360434763094935983443009 := rfl
  have hBridge15 : (q11EdgeS002G004082P08LogP4 * (q11EdgeS002G004082P08LogY ^ 2)) = N3.frac (42985315064078367844706096573143377493712111088121357258822114307738896719595995258128167392304549326691735808712001) (428526164527034479556558021252817357729888911396982484310442271144345470197923722008888647196160982143049972537282057674049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (428526164527034479556558021252817357729888911396982484310442271144345470197923722008888647196160982143049972537282057674049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (428526164527034479556558021252817357729888911396982484310442271144345470197923722008888647196160982143049972537282057674049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42985315064078367844706096573143377493712111088121357258822114307738896719595995258128167392304549326691735808712001 : Int) * 428526164527034479556558021252817357729888911396982484310442271144345470197923722008888647196160982143049972537282057674049 = (42985315064078367844706096573143377493712111088121357258822114307738896719595995258128167392304549326691735808712001 : Int) * 428526164527034479556558021252817357729888911396982484310442271144345470197923722008888647196160982143049972537282057674049 := rfl
  have hBridge19 : (q11EdgeS002G004082P08LogP4 * (q11EdgeS002G004082P08LogY ^ 2)) = q11EdgeS002G004082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P08LogY ^ 2) 4 q11EdgeS002G004082P08LogP4 q11EdgeS002G004082P08LogP5 q11EdgeS002G004082P08LogP4_exact hBridge19
theorem q11EdgeS002G004082P08LogP6_exact : (q11EdgeS002G004082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G004082P08LogP6 := by
  have hBridge1 : q11EdgeS002G004082P08LogP6 = N3.frac (5754189194350507660356542625786606664697783313163400032596063105960602518914695035998361560002341346376806900918269748154476535801147734401) (1440034220172386671261905095257012518203367781799385850693745083988990036502409058063240040548866413160270853932197916443205484142704322493289773441) := rfl
  have hBridge2 : q11EdgeS002G004082P08LogP5 = N3.frac (42985315064078367844706096573143377493712111088121357258822114307738896719595995258128167392304549326691735808712001) (428526164527034479556558021252817357729888911396982484310442271144345470197923722008888647196160982143049972537282057674049) := rfl
  have hBridge3 : q11EdgeS002G004082P08LogY = N3.frac (-365874390049) (1833148865503) := rfl
  have hInt4 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365874390049 : Int) * (-365874390049 : Int) * (3360434763094935983443009 : Int) = (133864069293727790222401 : Int) * 1833148865503 * 1833148865503 := rfl
  have hBridge8 : (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogY) = N3.frac (133864069293727790222401) (3360434763094935983443009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P08LogY ^ 2) = (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogY) := pow_two q11EdgeS002G004082P08LogY
  have hBridge10 : (q11EdgeS002G004082P08LogY ^ 2) = N3.frac (133864069293727790222401) (3360434763094935983443009) := hBridge9.trans hBridge8
  have hInt11 : (428526164527034479556558021252817357729888911396982484310442271144345470197923722008888647196160982143049972537282057674049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1440034220172386671261905095257012518203367781799385850693745083988990036502409058063240040548866413160270853932197916443205484142704322493289773441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42985315064078367844706096573143377493712111088121357258822114307738896719595995258128167392304549326691735808712001 : Int) * (133864069293727790222401 : Int) * (1440034220172386671261905095257012518203367781799385850693745083988990036502409058063240040548866413160270853932197916443205484142704322493289773441 : Int) = (5754189194350507660356542625786606664697783313163400032596063105960602518914695035998361560002341346376806900918269748154476535801147734401 : Int) * 428526164527034479556558021252817357729888911396982484310442271144345470197923722008888647196160982143049972537282057674049 * 3360434763094935983443009 := rfl
  have hBridge15 : (q11EdgeS002G004082P08LogP5 * (q11EdgeS002G004082P08LogY ^ 2)) = N3.frac (5754189194350507660356542625786606664697783313163400032596063105960602518914695035998361560002341346376806900918269748154476535801147734401) (1440034220172386671261905095257012518203367781799385850693745083988990036502409058063240040548866413160270853932197916443205484142704322493289773441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1440034220172386671261905095257012518203367781799385850693745083988990036502409058063240040548866413160270853932197916443205484142704322493289773441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1440034220172386671261905095257012518203367781799385850693745083988990036502409058063240040548866413160270853932197916443205484142704322493289773441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5754189194350507660356542625786606664697783313163400032596063105960602518914695035998361560002341346376806900918269748154476535801147734401 : Int) * 1440034220172386671261905095257012518203367781799385850693745083988990036502409058063240040548866413160270853932197916443205484142704322493289773441 = (5754189194350507660356542625786606664697783313163400032596063105960602518914695035998361560002341346376806900918269748154476535801147734401 : Int) * 1440034220172386671261905095257012518203367781799385850693745083988990036502409058063240040548866413160270853932197916443205484142704322493289773441 := rfl
  have hBridge19 : (q11EdgeS002G004082P08LogP5 * (q11EdgeS002G004082P08LogY ^ 2)) = q11EdgeS002G004082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P08LogY ^ 2) 5 q11EdgeS002G004082P08LogP5 q11EdgeS002G004082P08LogP6 q11EdgeS002G004082P08LogP5_exact hBridge19
def q11EdgeS002G004082P08LogPositive : QI := ⟨((79313401421 : Rat) / 274877906944), ((79313402335 : Rat) / 274877906944)⟩
theorem q11EdgeS002G004082P08LogPositive_exact : logPos q11EdgeS002G004082P08LogArgument q11EdgeS002G004082P08LogK = q11EdgeS002G004082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G004082P08LogArgument q11EdgeS002G004082P08LogK q11EdgeS002G004082P08LogDown q11EdgeS002G004082P08LogUp q11EdgeS002G004082P08LogY q11EdgeS002G004082P08LogH0 q11EdgeS002G004082P08LogP6 q11EdgeS002G004082P08LogPositive
    q11EdgeS002G004082P08LogDown_exact q11EdgeS002G004082P08LogUp_exact q11EdgeS002G004082P08LogY_exact q11EdgeS002G004082P08LogH0_exact q11EdgeS002G004082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P08LogDown = N3.frac (733637237727) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G004082P08LogUp = N3.frac (22926163679) (34359738368) := rfl
  have hBridge6 : q11EdgeS002G004082P08LogY = N3.frac (-365874390049) (1833148865503) := rfl
  have hBridge7 : q11EdgeS002G004082P08LogH0 = N3.frac (215006379387121114078916614453241038416640613149324987137037838525995426651239496200765102228316602242138330305666298855364916) (212120451440882067380496220520144592076295011141506329733668924216451007747972242394399880362099686160809736405954618548654255) := rfl
  have hBridge8 : q11EdgeS002G004082P08LogP6 = N3.frac (5754189194350507660356542625786606664697783313163400032596063105960602518914695035998361560002341346376806900918269748154476535801147734401) (1440034220172386671261905095257012518203367781799385850693745083988990036502409058063240040548866413160270853932197916443205484142704322493289773441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (733637237727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 733637237726 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G004082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1833148865503 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1833148865502 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-365874390049 : Int) * 1 < (0 : Int) * 1833148865503 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365874390048 rfl
  have hBridge16 : q11EdgeS002G004082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G004082P08LogY) = N3.frac (365874390049) (1833148865503) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-365874390049) (1833148865503))
  have hInt18 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (212120451440882067380496220520144592076295011141506329733668924216451007747972242394399880362099686160809736405954618548654255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (388848364908837163492173849675682367522180922893591073345768624569193648062176379094029060966301968524680717912412185646168667960643665265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-365874390049 : Int) * (215006379387121114078916614453241038416640613149324987137037838525995426651239496200765102228316602242138330305666298855364916 : Int) * (388848364908837163492173849675682367522180922893591073345768624569193648062176379094029060966301968524680717912412185646168667960643665265 : Int) = (-78665327914906824059712962763811662561863761067650648624838489947331929956585769322272984624910467581402507406068948822241985512814120884 : Int) * 1833148865503 * 212120451440882067380496220520144592076295011141506329733668924216451007747972242394399880362099686160809736405954618548654255 := rfl
  have hBridge22 : (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogH0) = N3.frac (-78665327914906824059712962763811662561863761067650648624838489947331929956585769322272984624910467581402507406068948822241985512814120884) (388848364908837163492173849675682367522180922893591073345768624569193648062176379094029060966301968524680717912412185646168667960643665265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (388848364908837163492173849675682367522180922893591073345768624569193648062176379094029060966301968524680717912412185646168667960643665265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (388848364908837163492173849675682367522180922893591073345768624569193648062176379094029060966301968524680717912412185646168667960643665265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-78665327914906824059712962763811662561863761067650648624838489947331929956585769322272984624910467581402507406068948822241985512814120884 : Int) * (388848364908837163492173849675682367522180922893591073345768624569193648062176379094029060966301968524680717912412185646168667960643665265 : Int) = (-157330655829813648119425925527623325123727522135301297249676979894663859913171538644545969249820935162805014812137897644483971025628241768 : Int) * 1 * 388848364908837163492173849675682367522180922893591073345768624569193648062176379094029060966301968524680717912412185646168667960643665265 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogH0)) = N3.frac (-157330655829813648119425925527623325123727522135301297249676979894663859913171538644545969249820935162805014812137897644483971025628241768) (388848364908837163492173849675682367522180922893591073345768624569193648062176379094029060966301968524680717912412185646168667960643665265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1440034220172386671261905095257012518203367781799385850693745083988990036502409058063240040548866413160270853932197916443205484142704322493289773441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2639797096994507943511599938752847643949572785039405824141389346212700535157161722915059334760518182717451384798005637011122522188906285332948392513601050505823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (365874390049 : Int) * (5754189194350507660356542625786606664697783313163400032596063105960602518914695035998361560002341346376806900918269748154476535801147734401 : Int) * (2639797096994507943511599938752847643949572785039405824141389346212700535157161722915059334760518182717451384798005637011122522188906285332948392513601050505823 : Int) = (2105310461709538706946452091076143572279779730626029339597071306892047902832447031758748633529224755117507660993725922106467945965127438878104129375649 : Int) * 1833148865503 * 1440034220172386671261905095257012518203367781799385850693745083988990036502409058063240040548866413160270853932197916443205484142704322493289773441 := rfl
  have hBridge32 : ((-q11EdgeS002G004082P08LogY) * q11EdgeS002G004082P08LogP6) = N3.frac (2105310461709538706946452091076143572279779730626029339597071306892047902832447031758748633529224755117507660993725922106467945965127438878104129375649) (2639797096994507943511599938752847643949572785039405824141389346212700535157161722915059334760518182717451384798005637011122522188906285332948392513601050505823) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1833148865503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-365874390049 : Int) * (-365874390049 : Int) * (3360434763094935983443009 : Int) = (133864069293727790222401 : Int) * 1833148865503 * 1833148865503 := rfl
  have hBridge37 : (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogY) = N3.frac (133864069293727790222401) (3360434763094935983443009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G004082P08LogY ^ 2) = (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogY) := pow_two q11EdgeS002G004082P08LogY
  have hBridge39 : (q11EdgeS002G004082P08LogY ^ 2) = N3.frac (133864069293727790222401) (3360434763094935983443009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3360434763094935983443009 - (133864069293727790222401 : Int) * 1) * (3360434763094935983443009 : Int) = (3226570693801208193220608 : Int) * 1 * 3360434763094935983443009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G004082P08LogY ^ 2)) = N3.frac (3226570693801208193220608) (3360434763094935983443009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2639797096994507943511599938752847643949572785039405824141389346212700535157161722915059334760518182717451384798005637011122522188906285332948392513601050505823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3360434763094935983443009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2534639875853276978421201559198309516218409267890535586199697421793703149242458419275933373852708686657406967220294055989580515407332709174031034970362007781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3226570693801208193220608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2105310461709538706946452091076143572279779730626029339597071306892047902832447031758748633529224755117507660993725922106467945965127438878104129375649 : Int) * 3360434763094935983443009 * (2534639875853276978421201559198309516218409267890535586199697421793703149242458419275933373852708686657406967220294055989580515407332709174031034970362007781376 : Int) = (2105310461709538706946452091076143572279779730626029339597071306892047902832447031758748633529224755117507660993725922106467945965127438878104129375649 : Int) * 2639797096994507943511599938752847643949572785039405824141389346212700535157161722915059334760518182717451384798005637011122522188906285332948392513601050505823 * (3226570693801208193220608 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G004082P08LogY) * q11EdgeS002G004082P08LogP6) / ((1 : Rat) - (q11EdgeS002G004082P08LogY ^ 2))) = N3.frac (2105310461709538706946452091076143572279779730626029339597071306892047902832447031758748633529224755117507660993725922106467945965127438878104129375649) (2534639875853276978421201559198309516218409267890535586199697421793703149242458419275933373852708686657406967220294055989580515407332709174031034970362007781376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2534639875853276978421201559198309516218409267890535586199697421793703149242458419275933373852708686657406967220294055989580515407332709174031034970362007781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1267319937926638489210600779599154758109204633945267793099848710896851574621229209637966686926354343328703483610147027994790257703666354587015517485181003890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2105310461709538706946452091076143572279779730626029339597071306892047902832447031758748633529224755117507660993725922106467945965127438878104129375649 : Int) * (1267319937926638489210600779599154758109204633945267793099848710896851574621229209637966686926354343328703483610147027994790257703666354587015517485181003890688 : Int) = (2105310461709538706946452091076143572279779730626029339597071306892047902832447031758748633529224755117507660993725922106467945965127438878104129375649 : Int) * 1 * 2534639875853276978421201559198309516218409267890535586199697421793703149242458419275933373852708686657406967220294055989580515407332709174031034970362007781376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G004082P08LogY) * q11EdgeS002G004082P08LogP6) / ((1 : Rat) - (q11EdgeS002G004082P08LogY ^ 2)))) = N3.frac (2105310461709538706946452091076143572279779730626029339597071306892047902832447031758748633529224755117507660993725922106467945965127438878104129375649) (1267319937926638489210600779599154758109204633945267793099848710896851574621229209637966686926354343328703483610147027994790257703666354587015517485181003890688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G004082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G004082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G004082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G004082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((22926163679 : Int) * 1099511627776 - (733637237727 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G004082P08LogUp - q11EdgeS002G004082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733637237727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (733637237727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (733637237727 : Int) = (1 : Int) * 1099511627776 * (733637237727 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G004082P08LogUp - q11EdgeS002G004082P08LogDown) / q11EdgeS002G004082P08LogDown) = N3.frac (1) (733637237727) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (388848364908837163492173849675682367522180922893591073345768624569193648062176379094029060966301968524680717912412185646168667960643665265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1267319937926638489210600779599154758109204633945267793099848710896851574621229209637966686926354343328703483610147027994790257703666354587015517485181003890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (209107789757895350719749128633860535088018764600969185861475037297980509812502819590264503342848466649236074795674259619140392521104948506857560385054865641963520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-157330655829813648119425925527623325123727522135301297249676979894663859913171538644545969249820935162805014812137897644483971025628241768 : Int) * 1267319937926638489210600779599154758109204633945267793099848710896851574621229209637966686926354343328703483610147027994790257703666354587015517485181003890688 - (2105310461709538706946452091076143572279779730626029339597071306892047902832447031758748633529224755117507660993725922106467945965127438878104129375649 : Int) * 388848364908837163492173849675682367522180922893591073345768624569193648062176379094029060966301968524680717912412185646168667960643665265) * (209107789757895350719749128633860535088018764600969185861475037297980509812502819590264503342848466649236074795674259619140392521104948506857560385054865641963520 : Int) = (-84606414236876380043602647504437362704413654813680839282290971388194557130663655966728473383010644035578491042038881531913617508531429912280958311675214744307909 : Int) * 388848364908837163492173849675682367522180922893591073345768624569193648062176379094029060966301968524680717912412185646168667960643665265 * 1267319937926638489210600779599154758109204633945267793099848710896851574621229209637966686926354343328703483610147027994790257703666354587015517485181003890688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082P08LogY) * q11EdgeS002G004082P08LogP6) / ((1 : Rat) - (q11EdgeS002G004082P08LogY ^ 2))))) = N3.frac (-84606414236876380043602647504437362704413654813680839282290971388194557130663655966728473383010644035578491042038881531913617508531429912280958311675214744307909) (209107789757895350719749128633860535088018764600969185861475037297980509812502819590264503342848466649236074795674259619140392521104948506857560385054865641963520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G004082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (209107789757895350719749128633860535088018764600969185861475037297980509812502819590264503342848466649236074795674259619140392521104948506857560385054865641963520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (19942072845258269378638184417139104374696613750550192438266280870245028477907449683214617094311567940639121512954164468683280231581206179319149054055677952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-84606414236876380043602647504437362704413654813680839282290971388194557130663655966728473383010644035578491042038881531913617508531429912280958311675214744307909 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 209107789757895350719749128633860535088018764600969185861475037297980509812502819590264503342848466649236074795674259619140392521104948506857560385054865641963520) * (19942072845258269378638184417139104374696613750550192438266280870245028477907449683214617094311567940639121512954164468683280231581206179319149054055677952000000000000000000000 : Int) = (5754095141118105991400921534829709929527356670346320117805299632127921524112159192133848050483792331204095730676870997412090105738402490147162764101742583928423209694311670859 : Int) * 209107789757895350719749128633860535088018764600969185861475037297980509812502819590264503342848466649236074795674259619140392521104948506857560385054865641963520 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082P08LogY) * q11EdgeS002G004082P08LogP6) / ((1 : Rat) - (q11EdgeS002G004082P08LogY ^ 2))))) + ((q11EdgeS002G004082P08LogK : Rat) * L2.lo)) = N3.frac (5754095141118105991400921534829709929527356670346320117805299632127921524112159192133848050483792331204095730676870997412090105738402490147162764101742583928423209694311670859) (19942072845258269378638184417139104374696613750550192438266280870245028477907449683214617094311567940639121512954164468683280231581206179319149054055677952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (388848364908837163492173849675682367522180922893591073345768624569193648062176379094029060966301968524680717912412185646168667960643665265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1267319937926638489210600779599154758109204633945267793099848710896851574621229209637966686926354343328703483610147027994790257703666354587015517485181003890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (209107789757895350719749128633860535088018764600969185861475037297980509812502819590264503342848466649236074795674259619140392521104948506857560385054865641963520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-157330655829813648119425925527623325123727522135301297249676979894663859913171538644545969249820935162805014812137897644483971025628241768 : Int) * 1267319937926638489210600779599154758109204633945267793099848710896851574621229209637966686926354343328703483610147027994790257703666354587015517485181003890688 + (2105310461709538706946452091076143572279779730626029339597071306892047902832447031758748633529224755117507660993725922106467945965127438878104129375649 : Int) * 388848364908837163492173849675682367522180922893591073345768624569193648062176379094029060966301968524680717912412185646168667960643665265) * (209107789757895350719749128633860535088018764600969185861475037297980509812502819590264503342848466649236074795674259619140392521104948506857560385054865641963520 : Int) = (-84606413542123927679454874212108172649286275961353528175701289321161025856287848032020952902623594970934321853261353403984063213397007743788903481900852050343739 : Int) * 388848364908837163492173849675682367522180922893591073345768624569193648062176379094029060966301968524680717912412185646168667960643665265 * 1267319937926638489210600779599154758109204633945267793099848710896851574621229209637966686926354343328703483610147027994790257703666354587015517485181003890688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P08LogY) * q11EdgeS002G004082P08LogP6) / ((1 : Rat) - (q11EdgeS002G004082P08LogY ^ 2))))) = N3.frac (-84606413542123927679454874212108172649286275961353528175701289321161025856287848032020952902623594970934321853261353403984063213397007743788903481900852050343739) (209107789757895350719749128633860535088018764600969185861475037297980509812502819590264503342848466649236074795674259619140392521104948506857560385054865641963520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (209107789757895350719749128633860535088018764600969185861475037297980509812502819590264503342848466649236074795674259619140392521104948506857560385054865641963520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733637237727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (209107789757895350719749128633860535088018764600969185861475037297980509812502819590264503342848466649236074795674259619140392521104948506857560385054865641963520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-84606413542123927679454874212108172649286275961353528175701289321161025856287848032020952902623594970934321853261353403984063213397007743788903481900852050343739 : Int) * 733637237727 + (1 : Int) * 209107789757895350719749128633860535088018764600969185861475037297980509812502819590264503342848466649236074795674259619140392521104948506857560385054865641963520) * (209107789757895350719749128633860535088018764600969185861475037297980509812502819590264503342848466649236074795674259619140392521104948506857560385054865641963520 : Int) = (-84606413541838898813682239820455770842557149394954958427490418477766019811699886208871217423533665938277450239330870195062358811507356534130732165434036703409979 : Int) * 209107789757895350719749128633860535088018764600969185861475037297980509812502819590264503342848466649236074795674259619140392521104948506857560385054865641963520 * 733637237727 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P08LogY) * q11EdgeS002G004082P08LogP6) / ((1 : Rat) - (q11EdgeS002G004082P08LogY ^ 2))))) + ((q11EdgeS002G004082P08LogUp - q11EdgeS002G004082P08LogDown) / q11EdgeS002G004082P08LogDown)) = N3.frac (-84606413541838898813682239820455770842557149394954958427490418477766019811699886208871217423533665938277450239330870195062358811507356534130732165434036703409979) (209107789757895350719749128633860535088018764600969185861475037297980509812502819590264503342848466649236074795674259619140392521104948506857560385054865641963520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G004082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (209107789757895350719749128633860535088018764600969185861475037297980509812502819590264503342848466649236074795674259619140392521104948506857560385054865641963520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (19942072845258269378638184417139104374696613750550192438266280870245028477907449683214617094311567940639121512954164468683280231581206179319149054055677952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-84606413541838898813682239820455770842557149394954958427490418477766019811699886208871217423533665938277450239330870195062358811507356534130732165434036703409979 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 209107789757895350719749128633860535088018764600969185861475037297980509812502819590264503342848466649236074795674259619140392521104948506857560385054865641963520) * (19942072845258269378638184417139104374696613750550192438266280870245028477907449683214617094311567940639121512954164468683280231581206179319149054055677952000000000000000000000 : Int) = (5754095207402045470287479635886713638612463953686749556385676416932218637990909496847596645653763884710117736335102713901929160973287480626571651846863871217545558516433755061 : Int) * 209107789757895350719749128633860535088018764600969185861475037297980509812502819590264503342848466649236074795674259619140392521104948506857560385054865641963520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P08LogY) * q11EdgeS002G004082P08LogP6) / ((1 : Rat) - (q11EdgeS002G004082P08LogY ^ 2))))) + ((q11EdgeS002G004082P08LogUp - q11EdgeS002G004082P08LogDown) / q11EdgeS002G004082P08LogDown)) + ((q11EdgeS002G004082P08LogK : Rat) * L2.hi)) = N3.frac (5754095207402045470287479635886713638612463953686749556385676416932218637990909496847596645653763884710117736335102713901929160973287480626571651846863871217545558516433755061) (19942072845258269378638184417139104374696613750550192438266280870245028477907449683214617094311567940639121512954164468683280231581206179319149054055677952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (19942072845258269378638184417139104374696613750550192438266280870245028477907449683214617094311567940639121512954164468683280231581206179319149054055677952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (317253605684 : Int) * 19942072845258269378638184417139104374696613750550192438266280870245028477907449683214617094311567940639121512954164468683280231581206179319149054055677952000000000000000000000 ≤ (5754095141118105991400921534829709929527356670346320117805299632127921524112159192133848050483792331204095730676870997412090105738402490147162764101742583928423209694311670859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17570204680595243406343852913615292987910772519631895358476348444746239292487559670310715508461239499736536325603122349078691336737222959720832968176220796011208594053434179584 rfl
  have hInt115 : (5754095141118105991400921534829709929527356670346320117805299632127921524112159192133848050483792331204095730676870997412090105738402490147162764101742583928423209694311670859 : Int) * 1099511627776 < ((317253605684 : Int)+1) * 19942072845258269378638184417139104374696613750550192438266280870245028477907449683214617094311567940639121512954164468683280231581206179319149054055677952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2371868164663025972294331503523811386785841230918297079789932425498789185419890012903901585850328440902585187351042119604588894843983219598316085879457155988791405946565820415 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082P08LogY) * q11EdgeS002G004082P08LogP6) / ((1 : Rat) - (q11EdgeS002G004082P08LogY ^ 2))))) + ((q11EdgeS002G004082P08LogK : Rat) * L2.lo))) = N3.frac (317253605684) 1099511627776 := root129_rdn_cert (317253605684 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (19942072845258269378638184417139104374696613750550192438266280870245028477907449683214617094311567940639121512954164468683280231581206179319149054055677952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((317253609340 : Int)-1) * 19942072845258269378638184417139104374696613750550192438266280870245028477907449683214617094311567940639121512954164468683280231581206179319149054055677952000000000000000000000 < (5754095207402045470287479635886713638612463953686749556385676416932218637990909496847596645653763884710117736335102713901929160973287480626571651846863871217545558516433755061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9256147098049346222965462611624672297016333023058426766793748979530741173228691123053909990702151723506043409665469897255814809593766323151005184484758327843137673592188174335 rfl
  have hInt119 : (5754095207402045470287479635886713638612463953686749556385676416932218637990909496847596645653763884710117736335102713901929160973287480626571651846863871217545558516433755061 : Int) * 1099511627776 ≤ (317253609340 : Int) * 19942072845258269378638184417139104374696613750550192438266280870245028477907449683214617094311567940639121512954164468683280231581206179319149054055677952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10685925747208923155672721805514432077680280727491765671472531890714287304678758560160707103609416217133078103288694571427465421987439856168143869570919624156862326407811825664 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P08LogY) * q11EdgeS002G004082P08LogP6) / ((1 : Rat) - (q11EdgeS002G004082P08LogY ^ 2))))) + ((q11EdgeS002G004082P08LogUp - q11EdgeS002G004082P08LogDown) / q11EdgeS002G004082P08LogDown)) + ((q11EdgeS002G004082P08LogK : Rat) * L2.hi))) = N3.frac (317253609340) 1099511627776 := root129_rup_cert (317253609340 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G004082P08LogPositive.lo = N3.frac (79313401421) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G004082P08LogPositive.hi = N3.frac (79313402335) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (317253605684 : Int) * 274877906944 = (79313401421 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082P08LogY) * q11EdgeS002G004082P08LogP6) / ((1 : Rat) - (q11EdgeS002G004082P08LogY ^ 2))))) + ((q11EdgeS002G004082P08LogK : Rat) * L2.lo))) = q11EdgeS002G004082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (317253609340 : Int) * 274877906944 = (79313402335 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G004082P08LogY * q11EdgeS002G004082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P08LogY) * q11EdgeS002G004082P08LogP6) / ((1 : Rat) - (q11EdgeS002G004082P08LogY ^ 2))))) + ((q11EdgeS002G004082P08LogUp - q11EdgeS002G004082P08LogDown) / q11EdgeS002G004082P08LogDown)) + ((q11EdgeS002G004082P08LogK : Rat) * L2.hi))) = q11EdgeS002G004082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G004082P08LogValue : QI := ⟨((79313401421 : Rat) / 274877906944), ((79313402335 : Rat) / 274877906944)⟩
theorem q11EdgeS002G004082P08LogValue_exact : logI q11EdgeS002G004082P08LogArgument = q11EdgeS002G004082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G004082P08LogArgument q11EdgeS002G004082P08LogK q11EdgeS002G004082P08LogPositive q11EdgeS002G004082P08LogValue q11EdgeS002G004082P08LogK_exact q11EdgeS002G004082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P08LogArgument = N3.frac (53829770412430571463499737371994889693121) (40337686969297077871785399324978025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40337686969297077871785399324978025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40337686969297077871785399324978024999999 rfl
  have hInt7 : (0 : Int) * 40337686969297077871785399324978025000000 < (53829770412430571463499737371994889693121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53829770412430571463499737371994889693120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G004082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082P08LogPositive.lo = N3.frac (79313401421) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G004082P08LogPositive.hi = N3.frac (79313402335) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G004082P08LogValue.lo = N3.frac (79313401421) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G004082P08LogValue.hi = N3.frac (79313402335) (274877906944) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79313401421 : Int) * 274877906944 = (79313401421 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G004082P08LogPositive.lo = q11EdgeS002G004082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79313402335 : Int) * 274877906944 = (79313402335 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G004082P08LogPositive.hi = q11EdgeS002G004082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G004082P08AtanMagnitude : Rat := ((32871487300775308073 : Rat) / 4246417990000000000)
def q11EdgeS002G004082P08AtanReduced : Rat := ((4246417990000000000 : Rat) / 32871487300775308073)
def q11EdgeS002G004082P08AtanRatio : Rat := ((-15885815340775308073 : Rat) / 135732367193101232292)
def q11EdgeS002G004082P08AtanDown : Rat := ((-32171100831 : Rat) / 274877906944)
def q11EdgeS002G004082P08AtanUp : Rat := ((-128684403323 : Rat) / 1099511627776)
def q11EdgeS002G004082P08AtanIndex : Nat := 1
theorem q11EdgeS002G004082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G004082P08AtanArgument = q11EdgeS002G004082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G004082P08AtanArgument = N3.frac (32871487300775308073) (4246417990000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4246417990000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4246417989999999999 rfl
  have hInt5 : (0 : Int) * 4246417990000000000 ≤ (32871487300775308073 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32871487300775308073 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G004082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G004082P08AtanMagnitude = N3.frac (32871487300775308073) (4246417990000000000) := rfl
  have hInt8 : (4246417990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4246417990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (32871487300775308073 : Int) * 4246417990000000000 = (32871487300775308073 : Int) * 4246417990000000000 := rfl
  have hBridge11 : q11EdgeS002G004082P08AtanArgument = q11EdgeS002G004082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G004082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G004082P08AtanMagnitude = q11EdgeS002G004082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G004082P08AtanMagnitude = N3.frac (32871487300775308073) (4246417990000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4246417990000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4246417989999999999 rfl
  have hInt5 : (1 : Int) * 4246417990000000000 < (32871487300775308073 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28625069310775308072 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G004082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4246417990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32871487300775308073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (32871487300775308073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4246417990000000000 * (32871487300775308073 : Int) = (4246417990000000000 : Int) * 1 * (32871487300775308073 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G004082P08AtanMagnitude) = N3.frac (4246417990000000000) (32871487300775308073) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G004082P08AtanReduced = N3.frac (4246417990000000000) (32871487300775308073) := rfl
  have hInt14 : (32871487300775308073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (32871487300775308073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4246417990000000000 : Int) * 32871487300775308073 = (4246417990000000000 : Int) * 32871487300775308073 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G004082P08AtanMagnitude) = q11EdgeS002G004082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G004082P08AtanIndex_exact : atIdx q11EdgeS002G004082P08AtanReduced = q11EdgeS002G004082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G004082P08AtanReduced = N3.frac (4246417990000000000) (32871487300775308073) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (32871487300775308073 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32871487300775308072 rfl
  have hInt12 : (1 : Int) * 32871487300775308073 ≤ (4246417990000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1099856619224691927 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G004082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (32871487300775308073 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32871487300775308072 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (4246417990000000000 : Int) * 8 < (3 : Int) * 32871487300775308073 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64643117982325924218 rfl
  have hBridge25 : q11EdgeS002G004082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G004082P08AtanIndex]
theorem q11EdgeS002G004082P08AtanRatio_exact : (q11EdgeS002G004082P08AtanReduced - (q11EdgeS002G004082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G004082P08AtanReduced * ((q11EdgeS002G004082P08AtanIndex : Rat) / 4)) = q11EdgeS002G004082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G004082P08AtanReduced = N3.frac (4246417990000000000) (32871487300775308073) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G004082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G004082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G004082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G004082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (32871487300775308073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131485949203101232292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4246417990000000000 : Int) * 4 - (1 : Int) * 32871487300775308073) * (131485949203101232292 : Int) = (-15885815340775308073 : Int) * 32871487300775308073 * 4 := rfl
  have hBridge16 : (q11EdgeS002G004082P08AtanReduced - ((q11EdgeS002G004082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-15885815340775308073) (131485949203101232292) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (32871487300775308073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32871487300775308073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4246417990000000000 : Int) * (1 : Int) * (32871487300775308073 : Int) = (1061604497500000000 : Int) * 32871487300775308073 * 4 := rfl
  have hBridge22 : (q11EdgeS002G004082P08AtanReduced * ((q11EdgeS002G004082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (1061604497500000000) (32871487300775308073) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (32871487300775308073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32871487300775308073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 32871487300775308073 + (1061604497500000000 : Int) * 1) * (32871487300775308073 : Int) = (33933091798275308073 : Int) * 1 * 32871487300775308073 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G004082P08AtanReduced * ((q11EdgeS002G004082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (33933091798275308073) (32871487300775308073) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (131485949203101232292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (32871487300775308073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (135732367193101232292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33933091798275308073 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-15885815340775308073 : Int) * 32871487300775308073 * (135732367193101232292 : Int) = (-15885815340775308073 : Int) * 131485949203101232292 * (33933091798275308073 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082P08AtanReduced - ((q11EdgeS002G004082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082P08AtanReduced * ((q11EdgeS002G004082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-15885815340775308073) (135732367193101232292) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G004082P08AtanRatio = N3.frac (-15885815340775308073) (135732367193101232292) := rfl
  have hInt35 : (135732367193101232292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (135732367193101232292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-15885815340775308073 : Int) * 135732367193101232292 = (-15885815340775308073 : Int) * 135732367193101232292 := rfl
  have hBridge38 : ((q11EdgeS002G004082P08AtanReduced - ((q11EdgeS002G004082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082P08AtanReduced * ((q11EdgeS002G004082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G004082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G004082P08AtanDown_exact : rdn q11EdgeS002G004082P08AtanRatio = q11EdgeS002G004082P08AtanDown := by
  have hBridge1 : q11EdgeS002G004082P08AtanRatio = N3.frac (-15885815340775308073) (135732367193101232292) := rfl
  have hInt2 : 0 < (135732367193101232292 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-128684403324 : Int) * 135732367193101232292 ≤ (-15885815340775308073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113493641413037102960 rfl
  have hInt4 : (-15885815340775308073 : Int) * 1099511627776 < ((-128684403324 : Int)+1) * 135732367193101232292 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22238725780064129331 rfl
  have hBridge5 : (rdn q11EdgeS002G004082P08AtanRatio) = N3.frac (-128684403324) 1099511627776 := root129_rdn_cert (-128684403324 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082P08AtanDown = N3.frac (-32171100831) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-128684403324 : Int) * 274877906944 = (-32171100831 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G004082P08AtanRatio) = q11EdgeS002G004082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G004082P08AtanUp_exact : rup q11EdgeS002G004082P08AtanRatio = q11EdgeS002G004082P08AtanUp := by
  have hBridge1 : q11EdgeS002G004082P08AtanRatio = N3.frac (-15885815340775308073) (135732367193101232292) := rfl
  have hInt2 : 0 < (135732367193101232292 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-128684403323 : Int)-1) * 135732367193101232292 < (-15885815340775308073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113493641413037102959 rfl
  have hInt4 : (-15885815340775308073 : Int) * 1099511627776 ≤ (-128684403323 : Int) * 135732367193101232292 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22238725780064129332 rfl
  have hBridge5 : (rup q11EdgeS002G004082P08AtanRatio) = N3.frac (-128684403323) 1099511627776 := root129_rup_cert (-128684403323 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082P08AtanUp = N3.frac (-128684403323) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-128684403323 : Int) * 1099511627776 = (-128684403323 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G004082P08AtanRatio) = q11EdgeS002G004082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G004082P08AtanH0 : Rat := ((943816984563606720210491942231173876011489867991064845487122551916250933188922219533276954814492286081330182366415517 : Rat) / (385 * 2 ^ 380))
def q11EdgeS002G004082P08AtanH1 : Rat := ((12446010539602879200795769034261089731807366157178358635191735153175144417719712377271806038889 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS002G004082P08AtanH2 : Rat := ((32893099831682282540341321160409978575645498683939898017956261595915037 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G004082P08AtanH3 : Rat := ((62137344981223724567839483275776560335269281415 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G004082P08AtanH4 : Rat := ((821821683426952237595447 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G004082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082P08AtanP1 : Rat := ((1034979728678368890561 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G004082P08AtanP2 : Rat := ((1071183038775150084133155446496961994894721 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G004082P08AtanP3 : Rat := ((1108652730836375536836969546706818747938774431549601230765628481 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G004082P08AtanP4 : Rat := ((1147433102559564688656275748341362382015821026991502417010611819970872701267873667841 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G004082P08AtanP5 : Rat := ((1187570001163677286040174986774208850560586573207678598698746724749077510758323121574489165372804994148801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G004082P08AtanP6 : Rat := ((1229110877590952945138567744386083232220711445222227440172935777167223064264730490184594925895733270075432232347450230918367361 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G004082P08AtanH6_exact : hsum (-q11EdgeS002G004082P08AtanDown ^ 2) 6 0 = q11EdgeS002G004082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G004082P08AtanDown = N3.frac (-32171100831) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32171100831 : Int) * (-32171100831 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1034979728678368890561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanDown) = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P08AtanDown ^ 2) = (q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanDown) := pow_two q11EdgeS002G004082P08AtanDown
  have hBridge8 : (q11EdgeS002G004082P08AtanDown ^ 2) = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P08AtanDown ^ 2)) = N3.frac (-1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G004082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G004082P08AtanH5_exact : hsum (-q11EdgeS002G004082P08AtanDown ^ 2) 5 1 = q11EdgeS002G004082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G004082P08AtanDown = N3.frac (-32171100831) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32171100831 : Int) * (-32171100831 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1034979728678368890561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanDown) = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P08AtanDown ^ 2) = (q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanDown) := pow_two q11EdgeS002G004082P08AtanDown
  have hBridge8 : (q11EdgeS002G004082P08AtanDown ^ 2) = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P08AtanDown ^ 2)) = N3.frac (-1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1034979728678368890561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P08AtanDown ^ 2)) * q11EdgeS002G004082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082P08AtanDown ^ 2)) * q11EdgeS002G004082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082P08AtanDown ^ 2)) * q11EdgeS002G004082P08AtanH6)) = q11EdgeS002G004082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P08AtanDown ^ 2) 5 0 q11EdgeS002G004082P08AtanH6 q11EdgeS002G004082P08AtanH5 q11EdgeS002G004082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9f68f4a486d16ec2 : q11EdgeS002G004082P08AtanH4 = N3.frac (821821683426952237595447) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G004082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P08AtanH4_exact : hsum (-q11EdgeS002G004082P08AtanDown ^ 2) 4 2 = q11EdgeS002G004082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G004082P08AtanDown = N3.frac (-32171100831) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32171100831 : Int) * (-32171100831 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1034979728678368890561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanDown) = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P08AtanDown ^ 2) = (q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanDown) := pow_two q11EdgeS002G004082P08AtanDown
  have hBridge8 : (q11EdgeS002G004082P08AtanDown ^ 2) = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P08AtanDown ^ 2)) = N3.frac (-1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P08AtanH4 = N3.frac (821821683426952237595447) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9f68f4a486d16ec2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1034979728678368890561 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-1034979728678368890561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P08AtanDown ^ 2)) * q11EdgeS002G004082P08AtanH5) = N3.frac (-1034979728678368890561) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-1034979728678368890561 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (821821683426952237595447 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082P08AtanDown ^ 2)) * q11EdgeS002G004082P08AtanH5)) = N3.frac (821821683426952237595447) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (821821683426952237595447 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (821821683426952237595447 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082P08AtanDown ^ 2)) * q11EdgeS002G004082P08AtanH5)) = q11EdgeS002G004082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P08AtanDown ^ 2) 4 1 q11EdgeS002G004082P08AtanH5 q11EdgeS002G004082P08AtanH4 q11EdgeS002G004082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1bbade2b3004d8fd : q11EdgeS002G004082P08AtanH3 = N3.frac (62137344981223724567839483275776560335269281415) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G004082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P08AtanH3_exact : hsum (-q11EdgeS002G004082P08AtanDown ^ 2) 3 3 = q11EdgeS002G004082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G004082P08AtanDown = N3.frac (-32171100831) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32171100831 : Int) * (-32171100831 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1034979728678368890561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanDown) = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P08AtanDown ^ 2) = (q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanDown) := pow_two q11EdgeS002G004082P08AtanDown
  have hBridge8 : (q11EdgeS002G004082P08AtanDown ^ 2) = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P08AtanDown ^ 2)) = N3.frac (-1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P08AtanH3 = N3.frac (62137344981223724567839483275776560335269281415) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1bbade2b3004d8fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P08AtanH4 = N3.frac (821821683426952237595447) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9f68f4a486d16ec2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1034979728678368890561 : Int) * (821821683426952237595447 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-94507642548358599817871340000175095081652863 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P08AtanDown ^ 2)) * q11EdgeS002G004082P08AtanH4) = N3.frac (-94507642548358599817871340000175095081652863) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-94507642548358599817871340000175095081652863 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62137344981223724567839483275776560335269281415 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082P08AtanDown ^ 2)) * q11EdgeS002G004082P08AtanH4)) = N3.frac (62137344981223724567839483275776560335269281415) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62137344981223724567839483275776560335269281415 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62137344981223724567839483275776560335269281415 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082P08AtanDown ^ 2)) * q11EdgeS002G004082P08AtanH4)) = q11EdgeS002G004082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P08AtanDown ^ 2) 3 2 q11EdgeS002G004082P08AtanH4 q11EdgeS002G004082P08AtanH3 q11EdgeS002G004082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bd2da10e678a0c08 : q11EdgeS002G004082P08AtanH2 = N3.frac (32893099831682282540341321160409978575645498683939898017956261595915037) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G004082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P08AtanH2_exact : hsum (-q11EdgeS002G004082P08AtanDown ^ 2) 2 4 = q11EdgeS002G004082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G004082P08AtanDown = N3.frac (-32171100831) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32171100831 : Int) * (-32171100831 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1034979728678368890561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanDown) = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P08AtanDown ^ 2) = (q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanDown) := pow_two q11EdgeS002G004082P08AtanDown
  have hBridge8 : (q11EdgeS002G004082P08AtanDown ^ 2) = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P08AtanDown ^ 2)) = N3.frac (-1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P08AtanH2 = N3.frac (32893099831682282540341321160409978575645498683939898017956261595915037) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_bd2da10e678a0c08
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P08AtanH3 = N3.frac (62137344981223724567839483275776560335269281415) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1bbade2b3004d8fd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1034979728678368890561 : Int) * (62137344981223724567839483275776560335269281415 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-64310892449461137337688285359641282855092648926017455752677246223815 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P08AtanDown ^ 2)) * q11EdgeS002G004082P08AtanH3) = N3.frac (-64310892449461137337688285359641282855092648926017455752677246223815) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-64310892449461137337688285359641282855092648926017455752677246223815 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (32893099831682282540341321160409978575645498683939898017956261595915037 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082P08AtanDown ^ 2)) * q11EdgeS002G004082P08AtanH3)) = N3.frac (32893099831682282540341321160409978575645498683939898017956261595915037) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (32893099831682282540341321160409978575645498683939898017956261595915037 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (32893099831682282540341321160409978575645498683939898017956261595915037 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082P08AtanDown ^ 2)) * q11EdgeS002G004082P08AtanH3)) = q11EdgeS002G004082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P08AtanDown ^ 2) 2 3 q11EdgeS002G004082P08AtanH3 q11EdgeS002G004082P08AtanH2 q11EdgeS002G004082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cd4b1be825011d72 : q11EdgeS002G004082P08AtanH1 = N3.frac (12446010539602879200795769034261089731807366157178358635191735153175144417719712377271806038889) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G004082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P08AtanH1_exact : hsum (-q11EdgeS002G004082P08AtanDown ^ 2) 1 5 = q11EdgeS002G004082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G004082P08AtanDown = N3.frac (-32171100831) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32171100831 : Int) * (-32171100831 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1034979728678368890561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanDown) = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P08AtanDown ^ 2) = (q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanDown) := pow_two q11EdgeS002G004082P08AtanDown
  have hBridge8 : (q11EdgeS002G004082P08AtanDown ^ 2) = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P08AtanDown ^ 2)) = N3.frac (-1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P08AtanH1 = N3.frac (12446010539602879200795769034261089731807366157178358635191735153175144417719712377271806038889) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_cd4b1be825011d72
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P08AtanH2 = N3.frac (32893099831682282540341321160409978575645498683939898017956261595915037) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_bd2da10e678a0c08
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1034979728678368890561 : Int) * (32893099831682282540341321160409978575645498683939898017956261595915037 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-34043691539185030205952135446893246756559715934602889575630004949281462940813910939307265757 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P08AtanDown ^ 2)) * q11EdgeS002G004082P08AtanH2) = N3.frac (-34043691539185030205952135446893246756559715934602889575630004949281462940813910939307265757) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-34043691539185030205952135446893246756559715934602889575630004949281462940813910939307265757 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12446010539602879200795769034261089731807366157178358635191735153175144417719712377271806038889 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082P08AtanDown ^ 2)) * q11EdgeS002G004082P08AtanH2)) = N3.frac (12446010539602879200795769034261089731807366157178358635191735153175144417719712377271806038889) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12446010539602879200795769034261089731807366157178358635191735153175144417719712377271806038889 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12446010539602879200795769034261089731807366157178358635191735153175144417719712377271806038889 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082P08AtanDown ^ 2)) * q11EdgeS002G004082P08AtanH2)) = q11EdgeS002G004082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P08AtanDown ^ 2) 1 4 q11EdgeS002G004082P08AtanH2 q11EdgeS002G004082P08AtanH1 q11EdgeS002G004082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6be13864e58f4027 : q11EdgeS002G004082P08AtanH0 = N3.frac (943816984563606720210491942231173876011489867991064845487122551916250933188922219533276954814492286081330182366415517) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G004082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P08AtanH0_exact : hsum (-q11EdgeS002G004082P08AtanDown ^ 2) 0 6 = q11EdgeS002G004082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G004082P08AtanDown = N3.frac (-32171100831) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32171100831 : Int) * (-32171100831 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1034979728678368890561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanDown) = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P08AtanDown ^ 2) = (q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanDown) := pow_two q11EdgeS002G004082P08AtanDown
  have hBridge8 : (q11EdgeS002G004082P08AtanDown ^ 2) = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P08AtanDown ^ 2)) = N3.frac (-1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P08AtanH0 = N3.frac (943816984563606720210491942231173876011489867991064845487122551916250933188922219533276954814492286081330182366415517) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6be13864e58f4027
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P08AtanH1 = N3.frac (12446010539602879200795769034261089731807366157178358635191735153175144417719712377271806038889) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_cd4b1be825011d72
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1034979728678368890561 : Int) * (12446010539602879200795769034261089731807366157178358635191735153175144417719712377271806038889 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-4293789537135435834972460178531831173241358204509964960383258123411746937729410803878826943675996525579303650342243 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P08AtanDown ^ 2)) * q11EdgeS002G004082P08AtanH1) = N3.frac (-4293789537135435834972460178531831173241358204509964960383258123411746937729410803878826943675996525579303650342243) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-4293789537135435834972460178531831173241358204509964960383258123411746937729410803878826943675996525579303650342243 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (943816984563606720210491942231173876011489867991064845487122551916250933188922219533276954814492286081330182366415517 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082P08AtanDown ^ 2)) * q11EdgeS002G004082P08AtanH1)) = N3.frac (943816984563606720210491942231173876011489867991064845487122551916250933188922219533276954814492286081330182366415517) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (943816984563606720210491942231173876011489867991064845487122551916250933188922219533276954814492286081330182366415517 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (943816984563606720210491942231173876011489867991064845487122551916250933188922219533276954814492286081330182366415517 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082P08AtanDown ^ 2)) * q11EdgeS002G004082P08AtanH1)) = q11EdgeS002G004082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P08AtanDown ^ 2) 0 5 q11EdgeS002G004082P08AtanH1 q11EdgeS002G004082P08AtanH0 q11EdgeS002G004082P08AtanH1_exact hBridge33
theorem q11EdgeS002G004082P08AtanP0_exact : (q11EdgeS002G004082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G004082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G004082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_79fa1b4354abcda5 : q11EdgeS002G004082P08AtanP1 = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G004082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P08AtanP1_exact : (q11EdgeS002G004082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G004082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G004082P08AtanP1 = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_79fa1b4354abcda5
  have hBridge2 : q11EdgeS002G004082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082P08AtanDown = N3.frac (-32171100831) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32171100831 : Int) * (-32171100831 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1034979728678368890561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanDown) = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P08AtanDown ^ 2) = (q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanDown) := pow_two q11EdgeS002G004082P08AtanDown
  have hBridge10 : (q11EdgeS002G004082P08AtanDown ^ 2) = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1034979728678368890561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1034979728678368890561 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P08AtanP0 * (q11EdgeS002G004082P08AtanDown ^ 2)) = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1034979728678368890561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (1034979728678368890561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P08AtanP0 * (q11EdgeS002G004082P08AtanDown ^ 2)) = q11EdgeS002G004082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P08AtanDown ^ 2) 0 q11EdgeS002G004082P08AtanP0 q11EdgeS002G004082P08AtanP1 q11EdgeS002G004082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_581499f0a6bd9a0f : q11EdgeS002G004082P08AtanP2 = N3.frac (1071183038775150084133155446496961994894721) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G004082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P08AtanP2_exact : (q11EdgeS002G004082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G004082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G004082P08AtanP2 = N3.frac (1071183038775150084133155446496961994894721) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_581499f0a6bd9a0f
  have hBridge2 : q11EdgeS002G004082P08AtanP1 = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_79fa1b4354abcda5
  have hBridge3 : q11EdgeS002G004082P08AtanDown = N3.frac (-32171100831) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32171100831 : Int) * (-32171100831 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1034979728678368890561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanDown) = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P08AtanDown ^ 2) = (q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanDown) := pow_two q11EdgeS002G004082P08AtanDown
  have hBridge10 : (q11EdgeS002G004082P08AtanDown ^ 2) = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1034979728678368890561 : Int) * (1034979728678368890561 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1071183038775150084133155446496961994894721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P08AtanP1 * (q11EdgeS002G004082P08AtanDown ^ 2)) = N3.frac (1071183038775150084133155446496961994894721) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1071183038775150084133155446496961994894721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1071183038775150084133155446496961994894721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P08AtanP1 * (q11EdgeS002G004082P08AtanDown ^ 2)) = q11EdgeS002G004082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P08AtanDown ^ 2) 1 q11EdgeS002G004082P08AtanP1 q11EdgeS002G004082P08AtanP2 q11EdgeS002G004082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ff10a542a600744b : q11EdgeS002G004082P08AtanP3 = N3.frac (1108652730836375536836969546706818747938774431549601230765628481) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G004082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P08AtanP3_exact : (q11EdgeS002G004082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G004082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G004082P08AtanP3 = N3.frac (1108652730836375536836969546706818747938774431549601230765628481) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ff10a542a600744b
  have hBridge2 : q11EdgeS002G004082P08AtanP2 = N3.frac (1071183038775150084133155446496961994894721) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_581499f0a6bd9a0f
  have hBridge3 : q11EdgeS002G004082P08AtanDown = N3.frac (-32171100831) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32171100831 : Int) * (-32171100831 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1034979728678368890561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanDown) = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P08AtanDown ^ 2) = (q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanDown) := pow_two q11EdgeS002G004082P08AtanDown
  have hBridge10 : (q11EdgeS002G004082P08AtanDown ^ 2) = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1071183038775150084133155446496961994894721 : Int) * (1034979728678368890561 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1108652730836375536836969546706818747938774431549601230765628481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P08AtanP2 * (q11EdgeS002G004082P08AtanDown ^ 2)) = N3.frac (1108652730836375536836969546706818747938774431549601230765628481) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1108652730836375536836969546706818747938774431549601230765628481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1108652730836375536836969546706818747938774431549601230765628481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P08AtanP2 * (q11EdgeS002G004082P08AtanDown ^ 2)) = q11EdgeS002G004082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P08AtanDown ^ 2) 2 q11EdgeS002G004082P08AtanP2 q11EdgeS002G004082P08AtanP3 q11EdgeS002G004082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_69c4f47819ec8c71 : q11EdgeS002G004082P08AtanP4 = N3.frac (1147433102559564688656275748341362382015821026991502417010611819970872701267873667841) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G004082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P08AtanP4_exact : (q11EdgeS002G004082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G004082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G004082P08AtanP4 = N3.frac (1147433102559564688656275748341362382015821026991502417010611819970872701267873667841) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_69c4f47819ec8c71
  have hBridge2 : q11EdgeS002G004082P08AtanP3 = N3.frac (1108652730836375536836969546706818747938774431549601230765628481) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ff10a542a600744b
  have hBridge3 : q11EdgeS002G004082P08AtanDown = N3.frac (-32171100831) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32171100831 : Int) * (-32171100831 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1034979728678368890561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanDown) = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P08AtanDown ^ 2) = (q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanDown) := pow_two q11EdgeS002G004082P08AtanDown
  have hBridge10 : (q11EdgeS002G004082P08AtanDown ^ 2) = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1108652730836375536836969546706818747938774431549601230765628481 : Int) * (1034979728678368890561 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1147433102559564688656275748341362382015821026991502417010611819970872701267873667841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P08AtanP3 * (q11EdgeS002G004082P08AtanDown ^ 2)) = N3.frac (1147433102559564688656275748341362382015821026991502417010611819970872701267873667841) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1147433102559564688656275748341362382015821026991502417010611819970872701267873667841 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1147433102559564688656275748341362382015821026991502417010611819970872701267873667841 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P08AtanP3 * (q11EdgeS002G004082P08AtanDown ^ 2)) = q11EdgeS002G004082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P08AtanDown ^ 2) 3 q11EdgeS002G004082P08AtanP3 q11EdgeS002G004082P08AtanP4 q11EdgeS002G004082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_09065862ce36e654 : q11EdgeS002G004082P08AtanP5 = N3.frac (1187570001163677286040174986774208850560586573207678598698746724749077510758323121574489165372804994148801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G004082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P08AtanP5_exact : (q11EdgeS002G004082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G004082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G004082P08AtanP5 = N3.frac (1187570001163677286040174986774208850560586573207678598698746724749077510758323121574489165372804994148801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_09065862ce36e654
  have hBridge2 : q11EdgeS002G004082P08AtanP4 = N3.frac (1147433102559564688656275748341362382015821026991502417010611819970872701267873667841) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_69c4f47819ec8c71
  have hBridge3 : q11EdgeS002G004082P08AtanDown = N3.frac (-32171100831) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32171100831 : Int) * (-32171100831 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1034979728678368890561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanDown) = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P08AtanDown ^ 2) = (q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanDown) := pow_two q11EdgeS002G004082P08AtanDown
  have hBridge10 : (q11EdgeS002G004082P08AtanDown ^ 2) = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1147433102559564688656275748341362382015821026991502417010611819970872701267873667841 : Int) * (1034979728678368890561 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1187570001163677286040174986774208850560586573207678598698746724749077510758323121574489165372804994148801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P08AtanP4 * (q11EdgeS002G004082P08AtanDown ^ 2)) = N3.frac (1187570001163677286040174986774208850560586573207678598698746724749077510758323121574489165372804994148801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1187570001163677286040174986774208850560586573207678598698746724749077510758323121574489165372804994148801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1187570001163677286040174986774208850560586573207678598698746724749077510758323121574489165372804994148801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P08AtanP4 * (q11EdgeS002G004082P08AtanDown ^ 2)) = q11EdgeS002G004082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P08AtanDown ^ 2) 4 q11EdgeS002G004082P08AtanP4 q11EdgeS002G004082P08AtanP5 q11EdgeS002G004082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c31ca350294456f3 : q11EdgeS002G004082P08AtanP6 = N3.frac (1229110877590952945138567744386083232220711445222227440172935777167223064264730490184594925895733270075432232347450230918367361) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G004082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P08AtanP6_exact : (q11EdgeS002G004082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G004082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G004082P08AtanP6 = N3.frac (1229110877590952945138567744386083232220711445222227440172935777167223064264730490184594925895733270075432232347450230918367361) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c31ca350294456f3
  have hBridge2 : q11EdgeS002G004082P08AtanP5 = N3.frac (1187570001163677286040174986774208850560586573207678598698746724749077510758323121574489165372804994148801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_09065862ce36e654
  have hBridge3 : q11EdgeS002G004082P08AtanDown = N3.frac (-32171100831) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32171100831 : Int) * (-32171100831 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1034979728678368890561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanDown) = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P08AtanDown ^ 2) = (q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanDown) := pow_two q11EdgeS002G004082P08AtanDown
  have hBridge10 : (q11EdgeS002G004082P08AtanDown ^ 2) = N3.frac (1034979728678368890561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1187570001163677286040174986774208850560586573207678598698746724749077510758323121574489165372804994148801 : Int) * (1034979728678368890561 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1229110877590952945138567744386083232220711445222227440172935777167223064264730490184594925895733270075432232347450230918367361 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P08AtanP5 * (q11EdgeS002G004082P08AtanDown ^ 2)) = N3.frac (1229110877590952945138567744386083232220711445222227440172935777167223064264730490184594925895733270075432232347450230918367361) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1229110877590952945138567744386083232220711445222227440172935777167223064264730490184594925895733270075432232347450230918367361 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1229110877590952945138567744386083232220711445222227440172935777167223064264730490184594925895733270075432232347450230918367361 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P08AtanP5 * (q11EdgeS002G004082P08AtanDown ^ 2)) = q11EdgeS002G004082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P08AtanDown ^ 2) 5 q11EdgeS002G004082P08AtanP5 q11EdgeS002G004082P08AtanP6 q11EdgeS002G004082P08AtanP5_exact hBridge19
def q11EdgeS002G004082P08AtanSeries : QI := ⟨((-29824744582926334858072424600389632011106986594806889410339848397562689011498245156304372569975000924929271768862979651642289427356970300011991791911071 : Rat) / (5005 * 2 ^ 494)), ((-29824744582663066653424953568118872067852192915612894219802370667114553797434011537359367280318043540008449415363862075022847169513736143240828555018081 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G004082P08AtanShifted : QI := ⟨((3136366868078614419289353311938095925024131606966670477357591336856948723037176114085462669601450000072739465914046849763930808216499024452041165082064934520263260049 : Rat) / (477313995361328125 * 2 ^ 494)), ((3136366868103721631848047176954748593272455441406275891790008433992688842617860266639620996346566807487798919532760803134866546616248813606804255542329129700893673583 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS002G004082P08AtanPositive : QI := ⟨((35211561156659307734838841073862110640321208486062591141744210974493957495329557450553290356532717931156623548675600356312679616683980787801412055294235941218773874577 : Rat) / (477313995361328125 * 2 ^ 494)), ((35211561156684414947519600184928228473554414305932780910553750991192495900926257857661550132909029480202168408902382882462169525320157453109235435741022307242826025071 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS002G004082P08AtanValue : QI := ⟨((1585853556883 : Rat) / 1099511627776), ((792926778443 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_8b7c3e234a51ec67 : q11EdgeS002G004082P08AtanSeries.lo = N3.frac (-29824744582926334858072424600389632011106986594806889410339848397562689011498245156304372569975000924929271768862979651642289427356970300011991791911071) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G004082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d91469db928d0eb3 : q11EdgeS002G004082P08AtanSeries.hi = N3.frac (-29824744582663066653424953568118872067852192915612894219802370667114553797434011537359367280318043540008449415363862075022847169513736143240828555018081) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G004082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P08AtanSeries_exact : atser q11EdgeS002G004082P08AtanRatio = q11EdgeS002G004082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G004082P08AtanRatio q11EdgeS002G004082P08AtanDown q11EdgeS002G004082P08AtanUp q11EdgeS002G004082P08AtanH0 q11EdgeS002G004082P08AtanP6 q11EdgeS002G004082P08AtanSeries
    q11EdgeS002G004082P08AtanDown_exact q11EdgeS002G004082P08AtanUp_exact q11EdgeS002G004082P08AtanH0_exact q11EdgeS002G004082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P08AtanDown = N3.frac (-32171100831) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G004082P08AtanUp = N3.frac (-128684403323) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G004082P08AtanH0 = N3.frac (943816984563606720210491942231173876011489867991064845487122551916250933188922219533276954814492286081330182366415517) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6be13864e58f4027
  have hBridge7 : q11EdgeS002G004082P08AtanP6 = N3.frac (1229110877590952945138567744386083232220711445222227440172935777167223064264730490184594925895733270075432232347450230918367361) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c31ca350294456f3
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-32171100831 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32171100830 rfl
  have hBridge11 : q11EdgeS002G004082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-32171100831 : Int) * (943816984563606720210491942231173876011489867991064845487122551916250933188922219533276954814492286081330182366415517 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-30363631376406162328920941817632121876658732657675426551225654929751741039118661096821370673185662235594171163513571785449994627 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanH0) = N3.frac (-30363631376406162328920941817632121876658732657675426551225654929751741039118661096821370673185662235594171163513571785449994627) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G004082P08AtanDown) = N3.frac (32171100831) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-32171100831) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (32171100831 : Int) * (1229110877590952945138567744386083232220711445222227440172935777167223064264730490184594925895733270075432232347450230918367361 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (39541849975457445571429274171568917856930895950800012180218536964534080748729437476768659163882608024278085322757241204629030100630376991 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G004082P08AtanDown) * q11EdgeS002G004082P08AtanP6) = N3.frac (39541849975457445571429274171568917856930895950800012180218536964534080748729437476768659163882608024278085322757241204629030100630376991) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (39541849975457445571429274171568917856930895950800012180218536964534080748729437476768659163882608024278085322757241204629030100630376991 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (39541849975457445571429274171568917856930895950800012180218536964534080748729437476768659163882608024278085322757241204629030100630376991 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G004082P08AtanDown) * q11EdgeS002G004082P08AtanP6) / (13 : Rat)) = N3.frac (39541849975457445571429274171568917856930895950800012180218536964534080748729437476768659163882608024278085322757241204629030100630376991) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-30363631376406162328920941817632121876658732657675426551225654929751741039118661096821370673185662235594171163513571785449994627 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (39541849975457445571429274171568917856930895950800012180218536964534080748729437476768659163882608024278085322757241204629030100630376991 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-29824744582926334858072424600389632011106986594806889410339848397562689011498245156304372569975000924929271768862979651642289427356970300011991791911071 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanH0) - (((-q11EdgeS002G004082P08AtanDown) * q11EdgeS002G004082P08AtanP6) / (13 : Rat))) = N3.frac (-29824744582926334858072424600389632011106986594806889410339848397562689011498245156304372569975000924929271768862979651642289427356970300011991791911071) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-30363631376406162328920941817632121876658732657675426551225654929751741039118661096821370673185662235594171163513571785449994627 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (39541849975457445571429274171568917856930895950800012180218536964534080748729437476768659163882608024278085322757241204629030100630376991 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-29824744582895887633591322367299631469994878528057052620457732388183920738035553914127850903117889057373082160684285525943766351629405946834506401628001 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanH0) + (((-q11EdgeS002G004082P08AtanDown) * q11EdgeS002G004082P08AtanP6) / (13 : Rat))) = N3.frac (-29824744582895887633591322367299631469994878528057052620457732388183920738035553914127850903117889057373082160684285525943766351629405946834506401628001) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-128684403323 : Int) * 274877906944 - (-32171100831 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS002G004082P08AtanUp - q11EdgeS002G004082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-29824744582895887633591322367299631469994878528057052620457732388183920738035553914127850903117889057373082160684285525943766351629405946834506401628001 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-29824744582663066653424953568118872067852192915612894219802370667114553797434011537359367280318043540008449415363862075022847169513736143240828555018081 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanH0) + (((-q11EdgeS002G004082P08AtanDown) * q11EdgeS002G004082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G004082P08AtanUp - q11EdgeS002G004082P08AtanDown)) = N3.frac (-29824744582663066653424953568118872067852192915612894219802370667114553797434011537359367280318043540008449415363862075022847169513736143240828555018081) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G004082P08AtanSeries.lo = N3.frac (-29824744582926334858072424600389632011106986594806889410339848397562689011498245156304372569975000924929271768862979651642289427356970300011991791911071) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8b7c3e234a51ec67
  have hBridge53 : q11EdgeS002G004082P08AtanSeries.hi = N3.frac (-29824744582663066653424953568118872067852192915612894219802370667114553797434011537359367280318043540008449415363862075022847169513736143240828555018081) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d91469db928d0eb3
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-29824744582926334858072424600389632011106986594806889410339848397562689011498245156304372569975000924929271768862979651642289427356970300011991791911071 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-29824744582926334858072424600389632011106986594806889410339848397562689011498245156304372569975000924929271768862979651642289427356970300011991791911071 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanH0) - (((-q11EdgeS002G004082P08AtanDown) * q11EdgeS002G004082P08AtanP6) / (13 : Rat))) = q11EdgeS002G004082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-29824744582663066653424953568118872067852192915612894219802370667114553797434011537359367280318043540008449415363862075022847169513736143240828555018081 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-29824744582663066653424953568118872067852192915612894219802370667114553797434011537359367280318043540008449415363862075022847169513736143240828555018081 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G004082P08AtanDown * q11EdgeS002G004082P08AtanH0) + (((-q11EdgeS002G004082P08AtanDown) * q11EdgeS002G004082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G004082P08AtanUp - q11EdgeS002G004082P08AtanDown)) = q11EdgeS002G004082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a25fc4537e83e43d : q11EdgeS002G004082P08AtanShifted.lo = N3.frac (3136366868078614419289353311938095925024131606966670477357591336856948723037176114085462669601450000072739465914046849763930808216499024452041165082064934520263260049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G004082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_14e86bc9370c1459 : q11EdgeS002G004082P08AtanShifted.hi = N3.frac (3136366868103721631848047176954748593272455441406275891790008433992688842617860266639620996346566807487798919532760803134866546616248813606804255542329129700893673583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G004082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P08AtanShifted_exact : atanS q11EdgeS002G004082P08AtanReduced = q11EdgeS002G004082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G004082P08AtanReduced q11EdgeS002G004082P08AtanRatio q11EdgeS002G004082P08AtanIndex q11EdgeS002G004082P08AtanSeries q11EdgeS002G004082P08AtanShifted
    q11EdgeS002G004082P08AtanIndex_exact q11EdgeS002G004082P08AtanRatio_exact q11EdgeS002G004082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G004082P08AtanSeries.lo = N3.frac (-29824744582926334858072424600389632011106986594806889410339848397562689011498245156304372569975000924929271768862979651642289427356970300011991791911071) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8b7c3e234a51ec67
  have hBridge9 : q11EdgeS002G004082P08AtanSeries.hi = N3.frac (-29824744582663066653424953568118872067852192915612894219802370667114553797434011537359367280318043540008449415363862075022847169513736143240828555018081) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d91469db928d0eb3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-29824744582926334858072424600389632011106986594806889410339848397562689011498245156304372569975000924929271768862979651642289427356970300011991791911071 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (3136366868078614419289353311938095925024131606966670477357591336856948723037176114085462669601450000072739465914046849763930808216499024452041165082064934520263260049 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G004082P08AtanSeries.lo) = N3.frac (3136366868078614419289353311938095925024131606966670477357591336856948723037176114085462669601450000072739465914046849763930808216499024452041165082064934520263260049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-29824744582663066653424953568118872067852192915612894219802370667114553797434011537359367280318043540008449415363862075022847169513736143240828555018081 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (3136366868103721631848047176954748593272455441406275891790008433992688842617860266639620996346566807487798919532760803134866546616248813606804255542329129700893673583 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G004082P08AtanSeries.hi) = N3.frac (3136366868103721631848047176954748593272455441406275891790008433992688842617860266639620996346566807487798919532760803134866546616248813606804255542329129700893673583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G004082P08AtanShifted.lo = N3.frac (3136366868078614419289353311938095925024131606966670477357591336856948723037176114085462669601450000072739465914046849763930808216499024452041165082064934520263260049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a25fc4537e83e43d
  have hBridge21 : q11EdgeS002G004082P08AtanShifted.hi = N3.frac (3136366868103721631848047176954748593272455441406275891790008433992688842617860266639620996346566807487798919532760803134866546616248813606804255542329129700893673583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_14e86bc9370c1459
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (3136366868078614419289353311938095925024131606966670477357591336856948723037176114085462669601450000072739465914046849763930808216499024452041165082064934520263260049 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (3136366868078614419289353311938095925024131606966670477357591336856948723037176114085462669601450000072739465914046849763930808216499024452041165082064934520263260049 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G004082P08AtanSeries.lo) = q11EdgeS002G004082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (3136366868103721631848047176954748593272455441406275891790008433992688842617860266639620996346566807487798919532760803134866546616248813606804255542329129700893673583 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (3136366868103721631848047176954748593272455441406275891790008433992688842617860266639620996346566807487798919532760803134866546616248813606804255542329129700893673583 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G004082P08AtanSeries.hi) = q11EdgeS002G004082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G004082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6cfb8c6e3338c0f9 : q11EdgeS002G004082P08AtanPositive.lo = N3.frac (35211561156659307734838841073862110640321208486062591141744210974493957495329557450553290356532717931156623548675600356312679616683980787801412055294235941218773874577) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G004082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1ffa042bcd857091 : q11EdgeS002G004082P08AtanPositive.hi = N3.frac (35211561156684414947519600184928228473554414305932780910553750991192495900926257857661550132909029480202168408902382882462169525320157453109235435741022307242826025071) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G004082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P08AtanPositive_exact : atanP q11EdgeS002G004082P08AtanMagnitude = q11EdgeS002G004082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G004082P08AtanMagnitude q11EdgeS002G004082P08AtanReduced q11EdgeS002G004082P08AtanShifted q11EdgeS002G004082P08AtanPositive
    q11EdgeS002G004082P08AtanReduced_exact q11EdgeS002G004082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P08AtanMagnitude = N3.frac (32871487300775308073) (4246417990000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4246417990000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4246417989999999999 rfl
  have hInt7 : (1 : Int) * 4246417990000000000 < (32871487300775308073 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28625069310775308072 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G004082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G004082P08AtanShifted.lo = N3.frac (3136366868078614419289353311938095925024131606966670477357591336856948723037176114085462669601450000072739465914046849763930808216499024452041165082064934520263260049) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a25fc4537e83e43d
  have hBridge24 : q11EdgeS002G004082P08AtanShifted.hi = N3.frac (3136366868103721631848047176954748593272455441406275891790008433992688842617860266639620996346566807487798919532760803134866546616248813606804255542329129700893673583) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_14e86bc9370c1459
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (3136366868103721631848047176954748593272455441406275891790008433992688842617860266639620996346566807487798919532760803134866546616248813606804255542329129700893673583 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (35211561156659307734838841073862110640321208486062591141744210974493957495329557450553290356532717931156623548675600356312679616683980787801412055294235941218773874577 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082P08AtanShifted.hi) = N3.frac (35211561156659307734838841073862110640321208486062591141744210974493957495329557450553290356532717931156623548675600356312679616683980787801412055294235941218773874577) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (3136366868078614419289353311938095925024131606966670477357591336856948723037176114085462669601450000072739465914046849763930808216499024452041165082064934520263260049 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (35211561156684414947519600184928228473554414305932780910553750991192495900926257857661550132909029480202168408902382882462169525320157453109235435741022307242826025071 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082P08AtanShifted.lo) = N3.frac (35211561156684414947519600184928228473554414305932780910553750991192495900926257857661550132909029480202168408902382882462169525320157453109235435741022307242826025071) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G004082P08AtanPositive.lo = N3.frac (35211561156659307734838841073862110640321208486062591141744210974493957495329557450553290356532717931156623548675600356312679616683980787801412055294235941218773874577) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6cfb8c6e3338c0f9
  have hBridge46 : q11EdgeS002G004082P08AtanPositive.hi = N3.frac (35211561156684414947519600184928228473554414305932780910553750991192495900926257857661550132909029480202168408902382882462169525320157453109235435741022307242826025071) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1ffa042bcd857091
  have hInt47 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (35211561156659307734838841073862110640321208486062591141744210974493957495329557450553290356532717931156623548675600356312679616683980787801412055294235941218773874577 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (35211561156659307734838841073862110640321208486062591141744210974493957495329557450553290356532717931156623548675600356312679616683980787801412055294235941218773874577 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082P08AtanShifted.hi) = q11EdgeS002G004082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (35211561156684414947519600184928228473554414305932780910553750991192495900926257857661550132909029480202168408902382882462169525320157453109235435741022307242826025071 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (35211561156684414947519600184928228473554414305932780910553750991192495900926257857661550132909029480202168408902382882462169525320157453109235435741022307242826025071 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082P08AtanShifted.lo) = q11EdgeS002G004082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G004082P08AtanValue_exact : atanI q11EdgeS002G004082P08AtanArgument = q11EdgeS002G004082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G004082P08AtanArgument q11EdgeS002G004082P08AtanMagnitude q11EdgeS002G004082P08AtanPositive q11EdgeS002G004082P08AtanValue
    q11EdgeS002G004082P08AtanMagnitude_exact q11EdgeS002G004082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P08AtanArgument = N3.frac (32871487300775308073) (4246417990000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4246417990000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4246417989999999999 rfl
  have hInt7 : (0 : Int) * 4246417990000000000 ≤ (32871487300775308073 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32871487300775308073 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G004082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082P08AtanPositive.lo = N3.frac (35211561156659307734838841073862110640321208486062591141744210974493957495329557450553290356532717931156623548675600356312679616683980787801412055294235941218773874577) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6cfb8c6e3338c0f9
  have hBridge10 : q11EdgeS002G004082P08AtanPositive.hi = N3.frac (35211561156684414947519600184928228473554414305932780910553750991192495900926257857661550132909029480202168408902382882462169525320157453109235435741022307242826025071) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1ffa042bcd857091
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1585853556883 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (35211561156659307734838841073862110640321208486062591141744210974493957495329557450553290356532717931156623548675600356312679616683980787801412055294235941218773874577 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24069579578056830734860580684475211453111162648468394277548212834627716513261524698040394359586030102311996729961402434656890783249889057070379223657516167019733450752 rfl
  have hInt13 : (35211561156659307734838841073862110640321208486062591141744210974493957495329557450553290356532717931156623548675600356312679616683980787801412055294235941218773874577 : Int) * 1099511627776 < ((1585853556883 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 343469631836202262115816401641659422313421264091262925655038076192573412977423628056686962027684453398837317323972795955167214054545111613968168342483832980266549247 rfl
  have hBridge14 : (rdn q11EdgeS002G004082P08AtanPositive.lo) = N3.frac (1585853556883) 1099511627776 := root129_rdn_cert (1585853556883 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1585853556886 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (35211561156684414947519600184928228473554414305932780910553750991192495900926257857661550132909029480202168408902382882462169525320157453109235435741022307242826025071 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2849153441810443584557780091505709722570992545147537349161894830666909854988215824030293734333689419670384473169586930080900222353453862258691894886837324190995972095 rfl
  have hInt17 : (35211561156684414947519600184928228473554414305932780910553750991192495900926257857661550132909029480202168408902382882462169525320157453109235435741022307242826025071 : Int) * 1099511627776 ≤ (1585853556886 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21563895768082589412418616994611161152853591367412119854041356080153380071250732502066787587280025136040449574115788300531157774950980306425655497113162675809004027904 rfl
  have hBridge18 : (rup q11EdgeS002G004082P08AtanPositive.hi) = N3.frac (1585853556886) 1099511627776 := root129_rup_cert (1585853556886 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G004082P08AtanValue.lo = N3.frac (1585853556883) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G004082P08AtanValue.hi = N3.frac (792926778443) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1585853556883 : Int) * 1099511627776 = (1585853556883 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G004082P08AtanPositive.lo) = q11EdgeS002G004082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1585853556886 : Int) * 549755813888 = (792926778443 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G004082P08AtanPositive.hi) = q11EdgeS002G004082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G004082P08 : EV := ⟨⟨((-843241114041 : Rat) / 1099511627776), ((-843241111945 : Rat) / 1099511627776)⟩, ⟨((79313401421 : Rat) / 549755813888), ((79313402335 : Rat) / 549755813888)⟩, ⟨((1585853556883 : Rat) / 1099511627776), ((792926778443 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G004082P08AtU_exact : edge q11EdgeS002G004082P08U q11EdgeS002G004082Y = q11EdgeS002G004082P08 := by
  refine q11Edge082_exact q11EdgeS002G004082P08U q11EdgeS002G004082Y q11EdgeS002G004082P08LogArgument q11EdgeS002G004082P08AtanArgument q11EdgeS002G004082P08LogValue q11EdgeS002G004082P08AtanValue q11EdgeS002G004082P08
    q11EdgeS002G004082P08LogArgument_exact q11EdgeS002G004082P08AtanArgument_exact q11EdgeS002G004082P08LogValue_exact q11EdgeS002G004082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P08U = N3.frac (230100411105427156511) (200842443147102445000) := rfl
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
  have hInt18 : (0 : Int) * 200842443147102445000 ≤ (230100411105427156511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230100411105427156511 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G004082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40168488629420489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40168488629420488 rfl
  have hInt22 : (0 : Int) * 40168488629420489 ≤ (5944985186000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5944985186000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G004082P08LogValue.lo = N3.frac (79313401421) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G004082P08LogValue.hi = N3.frac (79313402335) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (79313401421 : Int) * (549755813888 : Int) = (79313401421 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P08LogValue.lo) = N3.frac (79313401421) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (79313402335 : Int) * (549755813888 : Int) = (79313402335 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P08LogValue.hi) = N3.frac (79313402335) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G004082P08AtanValue.lo = N3.frac (1585853556883) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G004082P08AtanValue.hi = N3.frac (792926778443) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((79313401421 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-470442412467 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P08LogValue.lo) - (1 : Rat)) = N3.frac (-470442412467) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110414300795589672759889756160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (230100411105427156511 : Int) * (-470442412467 : Int) * (110414300795589672759889756160000 : Int) = (-108248992510085629785570826622637 : Int) * 200842443147102445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P08LogValue.lo) - (1 : Rat))) = N3.frac (-108248992510085629785570826622637) (110414300795589672759889756160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5944985186000000 : Int) * (1585853556883 : Int) * (345044689986217727374655488 : Int) = (73655280490897213556546875 : Int) * 40168488629420489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G004082Y * q11EdgeS002G004082P08AtanValue.lo) = N3.frac (73655280490897213556546875) (345044689986217727374655488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110414300795589672759889756160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110414300795589672759889756160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-108248992510085629785570826622637 : Int) * 345044689986217727374655488 + (73655280490897213556546875 : Int) * 110414300795589672759889756160000) * (110414300795589672759889756160000 : Int) = (-84679302752998521447475826622637 : Int) * 110414300795589672759889756160000 * 345044689986217727374655488 := rfl
  have hBridge57 : ((q11EdgeS002G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P08AtanValue.lo)) = N3.frac (-84679302752998521447475826622637) (110414300795589672759889756160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((79313402335 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-470442411553 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P08LogValue.hi) - (1 : Rat)) = N3.frac (-470442411553) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110414300795589672759889756160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (230100411105427156511 : Int) * (-470442411553 : Int) * (110414300795589672759889756160000 : Int) = (-108248992299773854035210405571583 : Int) * 200842443147102445000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P08LogValue.hi) - (1 : Rat))) = N3.frac (-108248992299773854035210405571583) (110414300795589672759889756160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172522344993108863687327744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5944985186000000 : Int) * (792926778443 : Int) * (172522344993108863687327744 : Int) = (36827640245518274573421875 : Int) * 40168488629420489 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G004082Y * q11EdgeS002G004082P08AtanValue.hi) = N3.frac (36827640245518274573421875) (172522344993108863687327744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110414300795589672759889756160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172522344993108863687327744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110414300795589672759889756160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-108248992299773854035210405571583 : Int) * 172522344993108863687327744 + (36827640245518274573421875 : Int) * 110414300795589672759889756160000) * (110414300795589672759889756160000 : Int) = (-84679302542642158308220405571583 : Int) * 110414300795589672759889756160000 * 172522344993108863687327744 := rfl
  have hBridge77 : ((q11EdgeS002G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P08AtanValue.hi)) = N3.frac (-84679302542642158308220405571583) (110414300795589672759889756160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110414300795589672759889756160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-843241114041 : Int) * 110414300795589672759889756160000 ≤ (-84679302752998521447475826622637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44985895928675268435477882994688 rfl
  have hInt80 : (-84679302752998521447475826622637 : Int) * 1099511627776 < ((-843241114041 : Int)+1) * 110414300795589672759889756160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65428404866914404324411873165311 rfl
  have hBridge81 : (rdn ((q11EdgeS002G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P08AtanValue.lo))) = N3.frac (-843241114041) 1099511627776 := root129_rdn_cert (-843241114041 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110414300795589672759889756160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-843241111945 : Int)-1) * 110414300795589672759889756160000 < (-84679302542642158308220405571583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16292977450404200943079068270591 rfl
  have hInt84 : (-84679302542642158308220405571583 : Int) * 1099511627776 ≤ (-843241111945 : Int) * 110414300795589672759889756160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94121323345185471816810687889408 rfl
  have hBridge85 : (rup ((q11EdgeS002G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P08AtanValue.hi))) = N3.frac (-843241111945) 1099511627776 := root129_rup_cert (-843241111945 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G004082P08.g.lo = N3.frac (-843241114041) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-843241114041 : Int) * 1099511627776 = (-843241114041 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P08AtanValue.lo))) = q11EdgeS002G004082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G004082P08.g.hi = N3.frac (-843241111945) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-843241111945 : Int) * 1099511627776 = (-843241111945 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G004082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P08AtanValue.hi))) = q11EdgeS002G004082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G004082P08.l.lo = N3.frac (79313401421) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (79313401421 : Int) * 549755813888 = (79313401421 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P08LogValue.lo) = q11EdgeS002G004082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G004082P08.l.hi = N3.frac (79313402335) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (79313402335 : Int) * 549755813888 = (79313402335 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P08LogValue.hi) = q11EdgeS002G004082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G004082P08.a.lo = N3.frac (1585853556883) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1585853556883 : Int) * 1099511627776 = (1585853556883 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G004082P08AtanValue.lo = q11EdgeS002G004082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G004082P08.a.hi = N3.frac (792926778443) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (792926778443 : Int) * 549755813888 = (792926778443 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G004082P08AtanValue.hi = q11EdgeS002G004082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G004082P08_exact : edge (q11EdgeS002G004082X - pinnedEdge 8) q11EdgeS002G004082Y = q11EdgeS002G004082P08 := by
  rw [q11EdgeS002G004082P08U_exact]
  exact q11EdgeS002G004082P08AtU_exact

end Li2Lean.P0.Q11Data
end
