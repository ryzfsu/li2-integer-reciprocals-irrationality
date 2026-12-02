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
def q11EdgeS002G004082E0U : Rat := ((481153465039305212761 : Rat) / 200842443147102445000)
def q11EdgeS002G004082E0LogArgument : Rat := ((232392228140873889991479633480187477243121 : Rat) / 40337686969297077871785399324978025000000)
def q11EdgeS002G004082E0AtanArgument : Rat := ((481153465039305212761 : Rat) / 29724925930000000000)
theorem q11EdgeS002G004082E0U_exact : q11EdgeS002G004082X = q11EdgeS002G004082E0U := by
  have hBridge1 : q11EdgeS002G004082X = N3.frac (481153465039305212761) (200842443147102445000) := rfl
  have hBridge2 : q11EdgeS002G004082E0U = N3.frac (481153465039305212761) (200842443147102445000) := rfl
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481153465039305212761 : Int) * 200842443147102445000 = (481153465039305212761 : Int) * 200842443147102445000 := rfl
  have hBridge6 : q11EdgeS002G004082X = q11EdgeS002G004082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G004082E0LogArgument_exact : q11EdgeS002G004082E0U ^ 2 + q11EdgeS002G004082Y ^ 2 = q11EdgeS002G004082E0LogArgument := by
  have hBridge1 : q11EdgeS002G004082E0U = N3.frac (481153465039305212761) (200842443147102445000) := rfl
  have hInt2 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481153465039305212761 : Int) * (481153465039305212761 : Int) * (40337686969297077871785399324978025000000 : Int) = (231508656919329903626579633480187477243121 : Int) * 200842443147102445000 * 200842443147102445000 := rfl
  have hBridge6 : (q11EdgeS002G004082E0U * q11EdgeS002G004082E0U) = N3.frac (231508656919329903626579633480187477243121) (40337686969297077871785399324978025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E0U ^ 2) = (q11EdgeS002G004082E0U * q11EdgeS002G004082E0U) := pow_two q11EdgeS002G004082E0U
  have hBridge8 : (q11EdgeS002G004082E0U ^ 2) = N3.frac (231508656919329903626579633480187477243121) (40337686969297077871785399324978025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((231508656919329903626579633480187477243121 : Int) * 1613507478771883114871415972999121 + (35342848861759454596000000000000 : Int) * 40337686969297077871785399324978025000000) * (40337686969297077871785399324978025000000 : Int) = (232392228140873889991479633480187477243121 : Int) * 40337686969297077871785399324978025000000 * 1613507478771883114871415972999121 := rfl
  have hBridge21 : ((q11EdgeS002G004082E0U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = N3.frac (232392228140873889991479633480187477243121) (40337686969297077871785399324978025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G004082E0LogArgument = N3.frac (232392228140873889991479633480187477243121) (40337686969297077871785399324978025000000) := rfl
  have hInt23 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (232392228140873889991479633480187477243121 : Int) * 40337686969297077871785399324978025000000 = (232392228140873889991479633480187477243121 : Int) * 40337686969297077871785399324978025000000 := rfl
  have hBridge26 : ((q11EdgeS002G004082E0U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = q11EdgeS002G004082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G004082E0AtanArgument_exact : q11EdgeS002G004082E0U / q11EdgeS002G004082Y = q11EdgeS002G004082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G004082E0U = N3.frac (481153465039305212761) (200842443147102445000) := rfl
  have hBridge2 : q11EdgeS002G004082Y = N3.frac (5944985186000000) (40168488629420489) := rfl
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5944985186000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (481153465039305212761 : Int) * 40168488629420489 * (29724925930000000000 : Int) = (481153465039305212761 : Int) * 200842443147102445000 * (5944985186000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G004082E0U / q11EdgeS002G004082Y) = N3.frac (481153465039305212761) (29724925930000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G004082E0AtanArgument = N3.frac (481153465039305212761) (29724925930000000000) := rfl
  have hInt10 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (481153465039305212761 : Int) * 29724925930000000000 = (481153465039305212761 : Int) * 29724925930000000000 := rfl
  have hBridge13 : (q11EdgeS002G004082E0U / q11EdgeS002G004082Y) = q11EdgeS002G004082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G004082E0LogK : Int := 3
def q11EdgeS002G004082E0LogDown : Rat := ((791809026011 : Rat) / 1099511627776)
def q11EdgeS002G004082E0LogUp : Rat := ((197952256503 : Rat) / 274877906944)
def q11EdgeS002G004082E0LogY : Rat := ((-307702601765 : Rat) / 1891320653787)
theorem q11EdgeS002G004082E0LogK_exact : logRed q11EdgeS002G004082E0LogArgument = q11EdgeS002G004082E0LogK := by
  have hBridge1 : q11EdgeS002G004082E0LogArgument = N3.frac (232392228140873889991479633480187477243121) (40337686969297077871785399324978025000000) := rfl
  have hInt2 : (40337686969297077871785399324978025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-14171320121899520582591067091165610076719 : Int) * 232392228140873889991479633480187477243121 + (81643368925256427583563598401713005769177 : Int) * 40337686969297077871785399324978025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G004082E0LogArgument.num = (232392228140873889991479633480187477243121 : Int) ∧ q11EdgeS002G004082E0LogArgument.den = (40337686969297077871785399324978025000000 : Nat) := N3.canonical hInt2 (-14171320121899520582591067091165610076719) (81643368925256427583563598401713005769177) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 232392228140873889991479633480187477243121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (232392228140873889991479633480187477243121 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 232392228140873889991479633480187477243121 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40337686969297077871785399324978025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40337686969297077871785399324978025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40337686969297077871785399324978025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (322701495754376622974283194599824200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (232392228140873889991479633480187477243121 : Int) * 1 * (322701495754376622974283194599824200000000 : Int) = (232392228140873889991479633480187477243121 : Int) * 40337686969297077871785399324978025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G004082E0LogArgument / pow2z (3 : Int)) = N3.frac (232392228140873889991479633480187477243121) (322701495754376622974283194599824200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (322701495754376622974283194599824200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322701495754376622974283194599824199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (232392228140873889991479633480187477243121 : Int) * 3 ≤ (4 : Int) * 322701495754376622974283194599824200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 593629298594884821922693877958734368270637 rfl
  have hBridge42 : (q11EdgeS002G004082E0LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (322701495754376622974283194599824200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322701495754376622974283194599824199999999 rfl
  have hInt45 : (2 : Int) * 322701495754376622974283194599824200000000 ≤ (232392228140873889991479633480187477243121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51773692913868424025872511240914031729363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G004082E0LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G004082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G004082E0LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 232392228140873889991479633480187477243121 : Int) - (Nat.log2 40337686969297077871785399324978025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G004082E0LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G004082E0LogDown_exact : rdn (q11EdgeS002G004082E0LogArgument / pow2z q11EdgeS002G004082E0LogK) = q11EdgeS002G004082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G004082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G004082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082E0LogArgument = N3.frac (232392228140873889991479633480187477243121) (40337686969297077871785399324978025000000) := rfl
  have hInt10 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (322701495754376622974283194599824200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (232392228140873889991479633480187477243121 : Int) * 1 * (322701495754376622974283194599824200000000 : Int) = (232392228140873889991479633480187477243121 : Int) * 40337686969297077871785399324978025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082E0LogArgument / pow2z q11EdgeS002G004082E0LogK) = N3.frac (232392228140873889991479633480187477243121) (322701495754376622974283194599824200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (322701495754376622974283194599824200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (791809026011 : Int) * 322701495754376622974283194599824200000000 ≤ (232392228140873889991479633480187477243121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97999495934384361580426235407661408528896 rfl
  have hInt18 : (232392228140873889991479633480187477243121 : Int) * 1099511627776 < ((791809026011 : Int)+1) * 322701495754376622974283194599824200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 224701999819992261393856959192162791471103 rfl
  have hBridge19 : (rdn (q11EdgeS002G004082E0LogArgument / pow2z q11EdgeS002G004082E0LogK)) = N3.frac (791809026011) 1099511627776 := root129_rdn_cert (791809026011 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082E0LogDown = N3.frac (791809026011) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (791809026011 : Int) * 1099511627776 = (791809026011 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G004082E0LogArgument / pow2z q11EdgeS002G004082E0LogK)) = q11EdgeS002G004082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082E0LogUp_exact : rup (q11EdgeS002G004082E0LogArgument / pow2z q11EdgeS002G004082E0LogK) = q11EdgeS002G004082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G004082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G004082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082E0LogArgument = N3.frac (232392228140873889991479633480187477243121) (40337686969297077871785399324978025000000) := rfl
  have hInt10 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (322701495754376622974283194599824200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (232392228140873889991479633480187477243121 : Int) * 1 * (322701495754376622974283194599824200000000 : Int) = (232392228140873889991479633480187477243121 : Int) * 40337686969297077871785399324978025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082E0LogArgument / pow2z q11EdgeS002G004082E0LogK) = N3.frac (232392228140873889991479633480187477243121) (322701495754376622974283194599824200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (322701495754376622974283194599824200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((791809026012 : Int)-1) * 322701495754376622974283194599824200000000 < (232392228140873889991479633480187477243121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97999495934384361580426235407661408528895 rfl
  have hInt18 : (232392228140873889991479633480187477243121 : Int) * 1099511627776 ≤ (791809026012 : Int) * 322701495754376622974283194599824200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224701999819992261393856959192162791471104 rfl
  have hBridge19 : (rup (q11EdgeS002G004082E0LogArgument / pow2z q11EdgeS002G004082E0LogK)) = N3.frac (791809026012) 1099511627776 := root129_rup_cert (791809026012 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082E0LogUp = N3.frac (197952256503) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (791809026012 : Int) * 274877906944 = (197952256503 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G004082E0LogArgument / pow2z q11EdgeS002G004082E0LogK)) = q11EdgeS002G004082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082E0LogY_exact : logCoordinate q11EdgeS002G004082E0LogDown = q11EdgeS002G004082E0LogY := by
  have hBridge1 : q11EdgeS002G004082E0LogDown = N3.frac (791809026011) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((791809026011 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-307702601765 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G004082E0LogDown - (1 : Rat)) = N3.frac (-307702601765) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((791809026011 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1891320653787 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G004082E0LogDown + (1 : Rat)) = N3.frac (1891320653787) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-307702601765 : Int) * 1099511627776 * (1891320653787 : Int) = (-307702601765 : Int) * 1099511627776 * (1891320653787 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G004082E0LogDown - (1 : Rat)) / (q11EdgeS002G004082E0LogDown + (1 : Rat))) = N3.frac (-307702601765) (1891320653787) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G004082E0LogDown = ((q11EdgeS002G004082E0LogDown - (1 : Rat)) / (q11EdgeS002G004082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G004082E0LogDown = N3.frac (-307702601765) (1891320653787) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G004082E0LogY = N3.frac (-307702601765) (1891320653787) := rfl
  have hInt23 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-307702601765 : Int) * 1891320653787 = (-307702601765 : Int) * 1891320653787 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G004082E0LogDown = q11EdgeS002G004082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G004082E0LogH0 : Rat := ((5055641555409422827671675932268696718268667333400506364915246370018840048258094208637807710418846789495323401849178005636572 : Rat) / 5010716917897646116142644862395870520788510354756767130138508047780745291439710809304583994729465414757303746626037259841597)
def q11EdgeS002G004082E0LogH1 : Rat := ((474484734714778720368102071065514819152973110916808418663003924721571927143095957863209904583977911 : Rat) / 1400778726089828122523178442632709659002757952215001818281425835803534947273187594986455830421070213)
def q11EdgeS002G004082E0LogH2 : Rat := ((399156186342946192113067690927541374742365481276752970537540493043457453152 : Rat) / 1957984328008213356988074359491028896182478686877421803889494941323351096385)
def q11EdgeS002G004082E0LogH3 : Rat := ((15967996605965147732716196409563013294718279536719 : Rat) / 109473468073784265337184348520048320885777416638933)
def q11EdgeS002G004082E0LogH4 : Rat := ((496298271482107258294964 : Rat) / 4372003552206015143539451)
def q11EdgeS002G004082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082E0LogP1 : Rat := ((94680891132950181115225 : Rat) / 3577093815441285117441369)
def q11EdgeS002G004082E0LogP2 : Rat := ((8964471145729564230877503989521130224726800625 : Rat) / 12795600164468290753696871904940712830805152594161)
def q11EdgeS002G004082E0LogP3 : Rat := ((848764116613294048848165918896894255742080478648927923788808727015625 : Rat) / 45771062213179013539980959053037039131538462810121548662351829797169246409)
def q11EdgeS002G004082E0LogP4 : Rat := ((80361742922617926017783269054344992480345375555851501589927332178414191971547419148500390625 : Rat) / 163727383568940949385826051736290739363958721687467744993932889899114474356606342271144187971293921)
def q11EdgeS002G004082E0LogP5 : Rat := ((7608721432910517564233005845125656674373342908850098815433465079830842523577824259574229794020591058550410634765625 : Rat) / 585668211182841753834854594306010840092163547958583171055150291299048150947498666022613713669677775750853684670575783617849)
def q11EdgeS002G004082E0LogP6 : Rat := ((720400525650345418813478319100276820512027094364856932894640601027787711242047885453580690212455668130256974292766247409760801718994140625 : Rat) / 2094990136122703737119907725151424283791283722178692117869141749693508361515409042150112358330664880687598945218264189363300662584471542292959395281)
theorem q11EdgeS002G004082E0LogH6_exact : hsum (q11EdgeS002G004082E0LogY ^ 2) 6 0 = q11EdgeS002G004082E0LogH6 := by
  have hBridge1 : q11EdgeS002G004082E0LogY = N3.frac (-307702601765) (1891320653787) := rfl
  have hInt2 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307702601765 : Int) * (-307702601765 : Int) * (3577093815441285117441369 : Int) = (94680891132950181115225 : Int) * 1891320653787 * 1891320653787 := rfl
  have hBridge6 : (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogY) = N3.frac (94680891132950181115225) (3577093815441285117441369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E0LogY ^ 2) = (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogY) := pow_two q11EdgeS002G004082E0LogY
  have hBridge8 : (q11EdgeS002G004082E0LogY ^ 2) = N3.frac (94680891132950181115225) (3577093815441285117441369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G004082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G004082E0LogH5_exact : hsum (q11EdgeS002G004082E0LogY ^ 2) 5 1 = q11EdgeS002G004082E0LogH5 := by
  have hBridge1 : q11EdgeS002G004082E0LogY = N3.frac (-307702601765) (1891320653787) := rfl
  have hInt2 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307702601765 : Int) * (-307702601765 : Int) * (3577093815441285117441369 : Int) = (94680891132950181115225 : Int) * 1891320653787 * 1891320653787 := rfl
  have hBridge6 : (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogY) = N3.frac (94680891132950181115225) (3577093815441285117441369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E0LogY ^ 2) = (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogY) := pow_two q11EdgeS002G004082E0LogY
  have hBridge8 : (q11EdgeS002G004082E0LogY ^ 2) = N3.frac (94680891132950181115225) (3577093815441285117441369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94680891132950181115225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3577093815441285117441369 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G004082E0LogY ^ 2) * q11EdgeS002G004082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082E0LogY ^ 2) * q11EdgeS002G004082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082E0LogY ^ 2) * q11EdgeS002G004082E0LogH6)) = q11EdgeS002G004082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082E0LogY ^ 2) 5 0 q11EdgeS002G004082E0LogH6 q11EdgeS002G004082E0LogH5 q11EdgeS002G004082E0LogH6_exact hBridge32
theorem q11EdgeS002G004082E0LogH4_exact : hsum (q11EdgeS002G004082E0LogY ^ 2) 4 2 = q11EdgeS002G004082E0LogH4 := by
  have hBridge1 : q11EdgeS002G004082E0LogY = N3.frac (-307702601765) (1891320653787) := rfl
  have hInt2 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307702601765 : Int) * (-307702601765 : Int) * (3577093815441285117441369 : Int) = (94680891132950181115225 : Int) * 1891320653787 * 1891320653787 := rfl
  have hBridge6 : (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogY) = N3.frac (94680891132950181115225) (3577093815441285117441369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E0LogY ^ 2) = (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogY) := pow_two q11EdgeS002G004082E0LogY
  have hBridge8 : (q11EdgeS002G004082E0LogY ^ 2) = N3.frac (94680891132950181115225) (3577093815441285117441369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082E0LogH4 = N3.frac (496298271482107258294964) (4372003552206015143539451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39348031969854136291855059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94680891132950181115225 : Int) * (1 : Int) * (39348031969854136291855059 : Int) = (94680891132950181115225 : Int) * 3577093815441285117441369 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G004082E0LogY ^ 2) * q11EdgeS002G004082E0LogH5) = N3.frac (94680891132950181115225) (39348031969854136291855059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39348031969854136291855059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4372003552206015143539451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39348031969854136291855059 + (94680891132950181115225 : Int) * 9) * (4372003552206015143539451 : Int) = (496298271482107258294964 : Int) * 9 * 39348031969854136291855059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082E0LogY ^ 2) * q11EdgeS002G004082E0LogH5)) = N3.frac (496298271482107258294964) (4372003552206015143539451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4372003552206015143539451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4372003552206015143539451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (496298271482107258294964 : Int) * 4372003552206015143539451 = (496298271482107258294964 : Int) * 4372003552206015143539451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082E0LogY ^ 2) * q11EdgeS002G004082E0LogH5)) = q11EdgeS002G004082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082E0LogY ^ 2) 4 1 q11EdgeS002G004082E0LogH5 q11EdgeS002G004082E0LogH4 q11EdgeS002G004082E0LogH5_exact hBridge32
theorem q11EdgeS002G004082E0LogH3_exact : hsum (q11EdgeS002G004082E0LogY ^ 2) 3 3 = q11EdgeS002G004082E0LogH3 := by
  have hBridge1 : q11EdgeS002G004082E0LogY = N3.frac (-307702601765) (1891320653787) := rfl
  have hInt2 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307702601765 : Int) * (-307702601765 : Int) * (3577093815441285117441369 : Int) = (94680891132950181115225 : Int) * 1891320653787 * 1891320653787 := rfl
  have hBridge6 : (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogY) = N3.frac (94680891132950181115225) (3577093815441285117441369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E0LogY ^ 2) = (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogY) := pow_two q11EdgeS002G004082E0LogY
  have hBridge8 : (q11EdgeS002G004082E0LogY ^ 2) = N3.frac (94680891132950181115225) (3577093815441285117441369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082E0LogH3 = N3.frac (15967996605965147732716196409563013294718279536719) (109473468073784265337184348520048320885777416638933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082E0LogH4 = N3.frac (496298271482107258294964) (4372003552206015143539451) := rfl
  have hInt19 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4372003552206015143539451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15639066867683466476740621217149760126539630948419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94680891132950181115225 : Int) * (496298271482107258294964 : Int) * (15639066867683466476740621217149760126539630948419 : Int) = (46989962611668750853653598916179024025521226900 : Int) * 3577093815441285117441369 * 4372003552206015143539451 := rfl
  have hBridge23 : ((q11EdgeS002G004082E0LogY ^ 2) * q11EdgeS002G004082E0LogH4) = N3.frac (46989962611668750853653598916179024025521226900) (15639066867683466476740621217149760126539630948419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15639066867683466476740621217149760126539630948419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (109473468073784265337184348520048320885777416638933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15639066867683466476740621217149760126539630948419 + (46989962611668750853653598916179024025521226900 : Int) * 7) * (109473468073784265337184348520048320885777416638933 : Int) = (15967996605965147732716196409563013294718279536719 : Int) * 7 * 15639066867683466476740621217149760126539630948419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082E0LogY ^ 2) * q11EdgeS002G004082E0LogH4)) = N3.frac (15967996605965147732716196409563013294718279536719) (109473468073784265337184348520048320885777416638933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109473468073784265337184348520048320885777416638933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109473468073784265337184348520048320885777416638933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15967996605965147732716196409563013294718279536719 : Int) * 109473468073784265337184348520048320885777416638933 = (15967996605965147732716196409563013294718279536719 : Int) * 109473468073784265337184348520048320885777416638933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082E0LogY ^ 2) * q11EdgeS002G004082E0LogH4)) = q11EdgeS002G004082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082E0LogY ^ 2) 3 2 q11EdgeS002G004082E0LogH4 q11EdgeS002G004082E0LogH3 q11EdgeS002G004082E0LogH4_exact hBridge32
theorem q11EdgeS002G004082E0LogH2_exact : hsum (q11EdgeS002G004082E0LogY ^ 2) 2 4 = q11EdgeS002G004082E0LogH2 := by
  have hBridge1 : q11EdgeS002G004082E0LogY = N3.frac (-307702601765) (1891320653787) := rfl
  have hInt2 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307702601765 : Int) * (-307702601765 : Int) * (3577093815441285117441369 : Int) = (94680891132950181115225 : Int) * 1891320653787 * 1891320653787 := rfl
  have hBridge6 : (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogY) = N3.frac (94680891132950181115225) (3577093815441285117441369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E0LogY ^ 2) = (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogY) := pow_two q11EdgeS002G004082E0LogY
  have hBridge8 : (q11EdgeS002G004082E0LogY ^ 2) = N3.frac (94680891132950181115225) (3577093815441285117441369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082E0LogH2 = N3.frac (399156186342946192113067690927541374742365481276752970537540493043457453152) (1957984328008213356988074359491028896182478686877421803889494941323351096385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082E0LogH3 = N3.frac (15967996605965147732716196409563013294718279536719) (109473468073784265337184348520048320885777416638933) := rfl
  have hInt19 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (109473468073784265337184348520048320885777416638933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (391596865601642671397614871898205779236495737375484360777898988264670219277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94680891132950181115225 : Int) * (15967996605965147732716196409563013294718279536719 : Int) * (391596865601642671397614871898205779236495737375484360777898988264670219277 : Int) = (1511864148260704143090563805867119101173948780253721951928300955757446775 : Int) * 3577093815441285117441369 * 109473468073784265337184348520048320885777416638933 := rfl
  have hBridge23 : ((q11EdgeS002G004082E0LogY ^ 2) * q11EdgeS002G004082E0LogH3) = N3.frac (1511864148260704143090563805867119101173948780253721951928300955757446775) (391596865601642671397614871898205779236495737375484360777898988264670219277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (391596865601642671397614871898205779236495737375484360777898988264670219277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1957984328008213356988074359491028896182478686877421803889494941323351096385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 391596865601642671397614871898205779236495737375484360777898988264670219277 + (1511864148260704143090563805867119101173948780253721951928300955757446775 : Int) * 5) * (1957984328008213356988074359491028896182478686877421803889494941323351096385 : Int) = (399156186342946192113067690927541374742365481276752970537540493043457453152 : Int) * 5 * 391596865601642671397614871898205779236495737375484360777898988264670219277 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082E0LogY ^ 2) * q11EdgeS002G004082E0LogH3)) = N3.frac (399156186342946192113067690927541374742365481276752970537540493043457453152) (1957984328008213356988074359491028896182478686877421803889494941323351096385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1957984328008213356988074359491028896182478686877421803889494941323351096385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1957984328008213356988074359491028896182478686877421803889494941323351096385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (399156186342946192113067690927541374742365481276752970537540493043457453152 : Int) * 1957984328008213356988074359491028896182478686877421803889494941323351096385 = (399156186342946192113067690927541374742365481276752970537540493043457453152 : Int) * 1957984328008213356988074359491028896182478686877421803889494941323351096385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082E0LogY ^ 2) * q11EdgeS002G004082E0LogH3)) = q11EdgeS002G004082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082E0LogY ^ 2) 2 3 q11EdgeS002G004082E0LogH3 q11EdgeS002G004082E0LogH2 q11EdgeS002G004082E0LogH3_exact hBridge32
theorem q11EdgeS002G004082E0LogH1_exact : hsum (q11EdgeS002G004082E0LogY ^ 2) 1 5 = q11EdgeS002G004082E0LogH1 := by
  have hBridge1 : q11EdgeS002G004082E0LogY = N3.frac (-307702601765) (1891320653787) := rfl
  have hInt2 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307702601765 : Int) * (-307702601765 : Int) * (3577093815441285117441369 : Int) = (94680891132950181115225 : Int) * 1891320653787 * 1891320653787 := rfl
  have hBridge6 : (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogY) = N3.frac (94680891132950181115225) (3577093815441285117441369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E0LogY ^ 2) = (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogY) := pow_two q11EdgeS002G004082E0LogY
  have hBridge8 : (q11EdgeS002G004082E0LogY ^ 2) = N3.frac (94680891132950181115225) (3577093815441285117441369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082E0LogH1 = N3.frac (474484734714778720368102071065514819152973110916808418663003924721571927143095957863209904583977911) (1400778726089828122523178442632709659002757952215001818281425835803534947273187594986455830421070213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082E0LogH2 = N3.frac (399156186342946192113067690927541374742365481276752970537540493043457453152) (1957984328008213356988074359491028896182478686877421803889494941323351096385) := rfl
  have hInt19 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1957984328008213356988074359491028896182478686877421803889494941323351096385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1400778726089828122523178442632709659002757952215001818281425835803534947273187594986455830421070213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94680891132950181115225 : Int) * (399156186342946192113067690927541374742365481276752970537540493043457453152 : Int) * (1400778726089828122523178442632709659002757952215001818281425835803534947273187594986455830421070213 : Int) = (7558492684836012860375923521278266152053793511807812569195312787060278052033426201057961110287840 : Int) * 3577093815441285117441369 * 1957984328008213356988074359491028896182478686877421803889494941323351096385 := rfl
  have hBridge23 : ((q11EdgeS002G004082E0LogY ^ 2) * q11EdgeS002G004082E0LogH2) = N3.frac (7558492684836012860375923521278266152053793511807812569195312787060278052033426201057961110287840) (1400778726089828122523178442632709659002757952215001818281425835803534947273187594986455830421070213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1400778726089828122523178442632709659002757952215001818281425835803534947273187594986455830421070213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1400778726089828122523178442632709659002757952215001818281425835803534947273187594986455830421070213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1400778726089828122523178442632709659002757952215001818281425835803534947273187594986455830421070213 + (7558492684836012860375923521278266152053793511807812569195312787060278052033426201057961110287840 : Int) * 3) * (1400778726089828122523178442632709659002757952215001818281425835803534947273187594986455830421070213 : Int) = (474484734714778720368102071065514819152973110916808418663003924721571927143095957863209904583977911 : Int) * 3 * 1400778726089828122523178442632709659002757952215001818281425835803534947273187594986455830421070213 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082E0LogY ^ 2) * q11EdgeS002G004082E0LogH2)) = N3.frac (474484734714778720368102071065514819152973110916808418663003924721571927143095957863209904583977911) (1400778726089828122523178442632709659002757952215001818281425835803534947273187594986455830421070213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1400778726089828122523178442632709659002757952215001818281425835803534947273187594986455830421070213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1400778726089828122523178442632709659002757952215001818281425835803534947273187594986455830421070213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (474484734714778720368102071065514819152973110916808418663003924721571927143095957863209904583977911 : Int) * 1400778726089828122523178442632709659002757952215001818281425835803534947273187594986455830421070213 = (474484734714778720368102071065514819152973110916808418663003924721571927143095957863209904583977911 : Int) * 1400778726089828122523178442632709659002757952215001818281425835803534947273187594986455830421070213 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082E0LogY ^ 2) * q11EdgeS002G004082E0LogH2)) = q11EdgeS002G004082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082E0LogY ^ 2) 1 4 q11EdgeS002G004082E0LogH2 q11EdgeS002G004082E0LogH1 q11EdgeS002G004082E0LogH2_exact hBridge32
theorem q11EdgeS002G004082E0LogH0_exact : hsum (q11EdgeS002G004082E0LogY ^ 2) 0 6 = q11EdgeS002G004082E0LogH0 := by
  have hBridge1 : q11EdgeS002G004082E0LogY = N3.frac (-307702601765) (1891320653787) := rfl
  have hInt2 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307702601765 : Int) * (-307702601765 : Int) * (3577093815441285117441369 : Int) = (94680891132950181115225 : Int) * 1891320653787 * 1891320653787 := rfl
  have hBridge6 : (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogY) = N3.frac (94680891132950181115225) (3577093815441285117441369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E0LogY ^ 2) = (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogY) := pow_two q11EdgeS002G004082E0LogY
  have hBridge8 : (q11EdgeS002G004082E0LogY ^ 2) = N3.frac (94680891132950181115225) (3577093815441285117441369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082E0LogH0 = N3.frac (5055641555409422827671675932268696718268667333400506364915246370018840048258094208637807710418846789495323401849178005636572) (5010716917897646116142644862395870520788510354756767130138508047780745291439710809304583994729465414757303746626037259841597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082E0LogH1 = N3.frac (474484734714778720368102071065514819152973110916808418663003924721571927143095957863209904583977911) (1400778726089828122523178442632709659002757952215001818281425835803534947273187594986455830421070213) := rfl
  have hInt19 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1400778726089828122523178442632709659002757952215001818281425835803534947273187594986455830421070213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5010716917897646116142644862395870520788510354756767130138508047780745291439710809304583994729465414757303746626037259841597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94680891132950181115225 : Int) * (474484734714778720368102071065514819152973110916808418663003924721571927143095957863209904583977911 : Int) * (5010716917897646116142644862395870520788510354756767130138508047780745291439710809304583994729465414757303746626037259841597 : Int) = (44924637511776711529031069872826197480156978643739234776738322238094756818383399333223715689381374738019655223140745794975 : Int) * 3577093815441285117441369 * 1400778726089828122523178442632709659002757952215001818281425835803534947273187594986455830421070213 := rfl
  have hBridge23 : ((q11EdgeS002G004082E0LogY ^ 2) * q11EdgeS002G004082E0LogH1) = N3.frac (44924637511776711529031069872826197480156978643739234776738322238094756818383399333223715689381374738019655223140745794975) (5010716917897646116142644862395870520788510354756767130138508047780745291439710809304583994729465414757303746626037259841597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5010716917897646116142644862395870520788510354756767130138508047780745291439710809304583994729465414757303746626037259841597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5010716917897646116142644862395870520788510354756767130138508047780745291439710809304583994729465414757303746626037259841597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5010716917897646116142644862395870520788510354756767130138508047780745291439710809304583994729465414757303746626037259841597 + (44924637511776711529031069872826197480156978643739234776738322238094756818383399333223715689381374738019655223140745794975 : Int) * 1) * (5010716917897646116142644862395870520788510354756767130138508047780745291439710809304583994729465414757303746626037259841597 : Int) = (5055641555409422827671675932268696718268667333400506364915246370018840048258094208637807710418846789495323401849178005636572 : Int) * 1 * 5010716917897646116142644862395870520788510354756767130138508047780745291439710809304583994729465414757303746626037259841597 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082E0LogY ^ 2) * q11EdgeS002G004082E0LogH1)) = N3.frac (5055641555409422827671675932268696718268667333400506364915246370018840048258094208637807710418846789495323401849178005636572) (5010716917897646116142644862395870520788510354756767130138508047780745291439710809304583994729465414757303746626037259841597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5010716917897646116142644862395870520788510354756767130138508047780745291439710809304583994729465414757303746626037259841597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5010716917897646116142644862395870520788510354756767130138508047780745291439710809304583994729465414757303746626037259841597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5055641555409422827671675932268696718268667333400506364915246370018840048258094208637807710418846789495323401849178005636572 : Int) * 5010716917897646116142644862395870520788510354756767130138508047780745291439710809304583994729465414757303746626037259841597 = (5055641555409422827671675932268696718268667333400506364915246370018840048258094208637807710418846789495323401849178005636572 : Int) * 5010716917897646116142644862395870520788510354756767130138508047780745291439710809304583994729465414757303746626037259841597 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082E0LogY ^ 2) * q11EdgeS002G004082E0LogH1)) = q11EdgeS002G004082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082E0LogY ^ 2) 0 5 q11EdgeS002G004082E0LogH1 q11EdgeS002G004082E0LogH0 q11EdgeS002G004082E0LogH1_exact hBridge32
theorem q11EdgeS002G004082E0LogP0_exact : (q11EdgeS002G004082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G004082E0LogP0 := by
  have hBridge1 : q11EdgeS002G004082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G004082E0LogP1_exact : (q11EdgeS002G004082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G004082E0LogP1 := by
  have hBridge1 : q11EdgeS002G004082E0LogP1 = N3.frac (94680891132950181115225) (3577093815441285117441369) := rfl
  have hBridge2 : q11EdgeS002G004082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082E0LogY = N3.frac (-307702601765) (1891320653787) := rfl
  have hInt4 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307702601765 : Int) * (-307702601765 : Int) * (3577093815441285117441369 : Int) = (94680891132950181115225 : Int) * 1891320653787 * 1891320653787 := rfl
  have hBridge8 : (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogY) = N3.frac (94680891132950181115225) (3577093815441285117441369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082E0LogY ^ 2) = (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogY) := pow_two q11EdgeS002G004082E0LogY
  have hBridge10 : (q11EdgeS002G004082E0LogY ^ 2) = N3.frac (94680891132950181115225) (3577093815441285117441369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (94680891132950181115225 : Int) * (3577093815441285117441369 : Int) = (94680891132950181115225 : Int) * 1 * 3577093815441285117441369 := rfl
  have hBridge15 : (q11EdgeS002G004082E0LogP0 * (q11EdgeS002G004082E0LogY ^ 2)) = N3.frac (94680891132950181115225) (3577093815441285117441369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94680891132950181115225 : Int) * 3577093815441285117441369 = (94680891132950181115225 : Int) * 3577093815441285117441369 := rfl
  have hBridge19 : (q11EdgeS002G004082E0LogP0 * (q11EdgeS002G004082E0LogY ^ 2)) = q11EdgeS002G004082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082E0LogY ^ 2) 0 q11EdgeS002G004082E0LogP0 q11EdgeS002G004082E0LogP1 q11EdgeS002G004082E0LogP0_exact hBridge19
theorem q11EdgeS002G004082E0LogP2_exact : (q11EdgeS002G004082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G004082E0LogP2 := by
  have hBridge1 : q11EdgeS002G004082E0LogP2 = N3.frac (8964471145729564230877503989521130224726800625) (12795600164468290753696871904940712830805152594161) := rfl
  have hBridge2 : q11EdgeS002G004082E0LogP1 = N3.frac (94680891132950181115225) (3577093815441285117441369) := rfl
  have hBridge3 : q11EdgeS002G004082E0LogY = N3.frac (-307702601765) (1891320653787) := rfl
  have hInt4 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307702601765 : Int) * (-307702601765 : Int) * (3577093815441285117441369 : Int) = (94680891132950181115225 : Int) * 1891320653787 * 1891320653787 := rfl
  have hBridge8 : (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogY) = N3.frac (94680891132950181115225) (3577093815441285117441369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082E0LogY ^ 2) = (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogY) := pow_two q11EdgeS002G004082E0LogY
  have hBridge10 : (q11EdgeS002G004082E0LogY ^ 2) = N3.frac (94680891132950181115225) (3577093815441285117441369) := hBridge9.trans hBridge8
  have hInt11 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12795600164468290753696871904940712830805152594161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94680891132950181115225 : Int) * (94680891132950181115225 : Int) * (12795600164468290753696871904940712830805152594161 : Int) = (8964471145729564230877503989521130224726800625 : Int) * 3577093815441285117441369 * 3577093815441285117441369 := rfl
  have hBridge15 : (q11EdgeS002G004082E0LogP1 * (q11EdgeS002G004082E0LogY ^ 2)) = N3.frac (8964471145729564230877503989521130224726800625) (12795600164468290753696871904940712830805152594161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12795600164468290753696871904940712830805152594161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12795600164468290753696871904940712830805152594161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8964471145729564230877503989521130224726800625 : Int) * 12795600164468290753696871904940712830805152594161 = (8964471145729564230877503989521130224726800625 : Int) * 12795600164468290753696871904940712830805152594161 := rfl
  have hBridge19 : (q11EdgeS002G004082E0LogP1 * (q11EdgeS002G004082E0LogY ^ 2)) = q11EdgeS002G004082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082E0LogY ^ 2) 1 q11EdgeS002G004082E0LogP1 q11EdgeS002G004082E0LogP2 q11EdgeS002G004082E0LogP1_exact hBridge19
theorem q11EdgeS002G004082E0LogP3_exact : (q11EdgeS002G004082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G004082E0LogP3 := by
  have hBridge1 : q11EdgeS002G004082E0LogP3 = N3.frac (848764116613294048848165918896894255742080478648927923788808727015625) (45771062213179013539980959053037039131538462810121548662351829797169246409) := rfl
  have hBridge2 : q11EdgeS002G004082E0LogP2 = N3.frac (8964471145729564230877503989521130224726800625) (12795600164468290753696871904940712830805152594161) := rfl
  have hBridge3 : q11EdgeS002G004082E0LogY = N3.frac (-307702601765) (1891320653787) := rfl
  have hInt4 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307702601765 : Int) * (-307702601765 : Int) * (3577093815441285117441369 : Int) = (94680891132950181115225 : Int) * 1891320653787 * 1891320653787 := rfl
  have hBridge8 : (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogY) = N3.frac (94680891132950181115225) (3577093815441285117441369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082E0LogY ^ 2) = (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogY) := pow_two q11EdgeS002G004082E0LogY
  have hBridge10 : (q11EdgeS002G004082E0LogY ^ 2) = N3.frac (94680891132950181115225) (3577093815441285117441369) := hBridge9.trans hBridge8
  have hInt11 : (12795600164468290753696871904940712830805152594161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45771062213179013539980959053037039131538462810121548662351829797169246409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8964471145729564230877503989521130224726800625 : Int) * (94680891132950181115225 : Int) * (45771062213179013539980959053037039131538462810121548662351829797169246409 : Int) = (848764116613294048848165918896894255742080478648927923788808727015625 : Int) * 12795600164468290753696871904940712830805152594161 * 3577093815441285117441369 := rfl
  have hBridge15 : (q11EdgeS002G004082E0LogP2 * (q11EdgeS002G004082E0LogY ^ 2)) = N3.frac (848764116613294048848165918896894255742080478648927923788808727015625) (45771062213179013539980959053037039131538462810121548662351829797169246409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45771062213179013539980959053037039131538462810121548662351829797169246409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45771062213179013539980959053037039131538462810121548662351829797169246409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (848764116613294048848165918896894255742080478648927923788808727015625 : Int) * 45771062213179013539980959053037039131538462810121548662351829797169246409 = (848764116613294048848165918896894255742080478648927923788808727015625 : Int) * 45771062213179013539980959053037039131538462810121548662351829797169246409 := rfl
  have hBridge19 : (q11EdgeS002G004082E0LogP2 * (q11EdgeS002G004082E0LogY ^ 2)) = q11EdgeS002G004082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082E0LogY ^ 2) 2 q11EdgeS002G004082E0LogP2 q11EdgeS002G004082E0LogP3 q11EdgeS002G004082E0LogP2_exact hBridge19
theorem q11EdgeS002G004082E0LogP4_exact : (q11EdgeS002G004082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G004082E0LogP4 := by
  have hBridge1 : q11EdgeS002G004082E0LogP4 = N3.frac (80361742922617926017783269054344992480345375555851501589927332178414191971547419148500390625) (163727383568940949385826051736290739363958721687467744993932889899114474356606342271144187971293921) := rfl
  have hBridge2 : q11EdgeS002G004082E0LogP3 = N3.frac (848764116613294048848165918896894255742080478648927923788808727015625) (45771062213179013539980959053037039131538462810121548662351829797169246409) := rfl
  have hBridge3 : q11EdgeS002G004082E0LogY = N3.frac (-307702601765) (1891320653787) := rfl
  have hInt4 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307702601765 : Int) * (-307702601765 : Int) * (3577093815441285117441369 : Int) = (94680891132950181115225 : Int) * 1891320653787 * 1891320653787 := rfl
  have hBridge8 : (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogY) = N3.frac (94680891132950181115225) (3577093815441285117441369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082E0LogY ^ 2) = (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogY) := pow_two q11EdgeS002G004082E0LogY
  have hBridge10 : (q11EdgeS002G004082E0LogY ^ 2) = N3.frac (94680891132950181115225) (3577093815441285117441369) := hBridge9.trans hBridge8
  have hInt11 : (45771062213179013539980959053037039131538462810121548662351829797169246409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (163727383568940949385826051736290739363958721687467744993932889899114474356606342271144187971293921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (848764116613294048848165918896894255742080478648927923788808727015625 : Int) * (94680891132950181115225 : Int) * (163727383568940949385826051736290739363958721687467744993932889899114474356606342271144187971293921 : Int) = (80361742922617926017783269054344992480345375555851501589927332178414191971547419148500390625 : Int) * 45771062213179013539980959053037039131538462810121548662351829797169246409 * 3577093815441285117441369 := rfl
  have hBridge15 : (q11EdgeS002G004082E0LogP3 * (q11EdgeS002G004082E0LogY ^ 2)) = N3.frac (80361742922617926017783269054344992480345375555851501589927332178414191971547419148500390625) (163727383568940949385826051736290739363958721687467744993932889899114474356606342271144187971293921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (163727383568940949385826051736290739363958721687467744993932889899114474356606342271144187971293921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (163727383568940949385826051736290739363958721687467744993932889899114474356606342271144187971293921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80361742922617926017783269054344992480345375555851501589927332178414191971547419148500390625 : Int) * 163727383568940949385826051736290739363958721687467744993932889899114474356606342271144187971293921 = (80361742922617926017783269054344992480345375555851501589927332178414191971547419148500390625 : Int) * 163727383568940949385826051736290739363958721687467744993932889899114474356606342271144187971293921 := rfl
  have hBridge19 : (q11EdgeS002G004082E0LogP3 * (q11EdgeS002G004082E0LogY ^ 2)) = q11EdgeS002G004082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082E0LogY ^ 2) 3 q11EdgeS002G004082E0LogP3 q11EdgeS002G004082E0LogP4 q11EdgeS002G004082E0LogP3_exact hBridge19
theorem q11EdgeS002G004082E0LogP5_exact : (q11EdgeS002G004082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G004082E0LogP5 := by
  have hBridge1 : q11EdgeS002G004082E0LogP5 = N3.frac (7608721432910517564233005845125656674373342908850098815433465079830842523577824259574229794020591058550410634765625) (585668211182841753834854594306010840092163547958583171055150291299048150947498666022613713669677775750853684670575783617849) := rfl
  have hBridge2 : q11EdgeS002G004082E0LogP4 = N3.frac (80361742922617926017783269054344992480345375555851501589927332178414191971547419148500390625) (163727383568940949385826051736290739363958721687467744993932889899114474356606342271144187971293921) := rfl
  have hBridge3 : q11EdgeS002G004082E0LogY = N3.frac (-307702601765) (1891320653787) := rfl
  have hInt4 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307702601765 : Int) * (-307702601765 : Int) * (3577093815441285117441369 : Int) = (94680891132950181115225 : Int) * 1891320653787 * 1891320653787 := rfl
  have hBridge8 : (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogY) = N3.frac (94680891132950181115225) (3577093815441285117441369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082E0LogY ^ 2) = (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogY) := pow_two q11EdgeS002G004082E0LogY
  have hBridge10 : (q11EdgeS002G004082E0LogY ^ 2) = N3.frac (94680891132950181115225) (3577093815441285117441369) := hBridge9.trans hBridge8
  have hInt11 : (163727383568940949385826051736290739363958721687467744993932889899114474356606342271144187971293921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (585668211182841753834854594306010840092163547958583171055150291299048150947498666022613713669677775750853684670575783617849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80361742922617926017783269054344992480345375555851501589927332178414191971547419148500390625 : Int) * (94680891132950181115225 : Int) * (585668211182841753834854594306010840092163547958583171055150291299048150947498666022613713669677775750853684670575783617849 : Int) = (7608721432910517564233005845125656674373342908850098815433465079830842523577824259574229794020591058550410634765625 : Int) * 163727383568940949385826051736290739363958721687467744993932889899114474356606342271144187971293921 * 3577093815441285117441369 := rfl
  have hBridge15 : (q11EdgeS002G004082E0LogP4 * (q11EdgeS002G004082E0LogY ^ 2)) = N3.frac (7608721432910517564233005845125656674373342908850098815433465079830842523577824259574229794020591058550410634765625) (585668211182841753834854594306010840092163547958583171055150291299048150947498666022613713669677775750853684670575783617849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (585668211182841753834854594306010840092163547958583171055150291299048150947498666022613713669677775750853684670575783617849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (585668211182841753834854594306010840092163547958583171055150291299048150947498666022613713669677775750853684670575783617849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7608721432910517564233005845125656674373342908850098815433465079830842523577824259574229794020591058550410634765625 : Int) * 585668211182841753834854594306010840092163547958583171055150291299048150947498666022613713669677775750853684670575783617849 = (7608721432910517564233005845125656674373342908850098815433465079830842523577824259574229794020591058550410634765625 : Int) * 585668211182841753834854594306010840092163547958583171055150291299048150947498666022613713669677775750853684670575783617849 := rfl
  have hBridge19 : (q11EdgeS002G004082E0LogP4 * (q11EdgeS002G004082E0LogY ^ 2)) = q11EdgeS002G004082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082E0LogY ^ 2) 4 q11EdgeS002G004082E0LogP4 q11EdgeS002G004082E0LogP5 q11EdgeS002G004082E0LogP4_exact hBridge19
theorem q11EdgeS002G004082E0LogP6_exact : (q11EdgeS002G004082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G004082E0LogP6 := by
  have hBridge1 : q11EdgeS002G004082E0LogP6 = N3.frac (720400525650345418813478319100276820512027094364856932894640601027787711242047885453580690212455668130256974292766247409760801718994140625) (2094990136122703737119907725151424283791283722178692117869141749693508361515409042150112358330664880687598945218264189363300662584471542292959395281) := rfl
  have hBridge2 : q11EdgeS002G004082E0LogP5 = N3.frac (7608721432910517564233005845125656674373342908850098815433465079830842523577824259574229794020591058550410634765625) (585668211182841753834854594306010840092163547958583171055150291299048150947498666022613713669677775750853684670575783617849) := rfl
  have hBridge3 : q11EdgeS002G004082E0LogY = N3.frac (-307702601765) (1891320653787) := rfl
  have hInt4 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307702601765 : Int) * (-307702601765 : Int) * (3577093815441285117441369 : Int) = (94680891132950181115225 : Int) * 1891320653787 * 1891320653787 := rfl
  have hBridge8 : (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogY) = N3.frac (94680891132950181115225) (3577093815441285117441369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082E0LogY ^ 2) = (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogY) := pow_two q11EdgeS002G004082E0LogY
  have hBridge10 : (q11EdgeS002G004082E0LogY ^ 2) = N3.frac (94680891132950181115225) (3577093815441285117441369) := hBridge9.trans hBridge8
  have hInt11 : (585668211182841753834854594306010840092163547958583171055150291299048150947498666022613713669677775750853684670575783617849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2094990136122703737119907725151424283791283722178692117869141749693508361515409042150112358330664880687598945218264189363300662584471542292959395281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7608721432910517564233005845125656674373342908850098815433465079830842523577824259574229794020591058550410634765625 : Int) * (94680891132950181115225 : Int) * (2094990136122703737119907725151424283791283722178692117869141749693508361515409042150112358330664880687598945218264189363300662584471542292959395281 : Int) = (720400525650345418813478319100276820512027094364856932894640601027787711242047885453580690212455668130256974292766247409760801718994140625 : Int) * 585668211182841753834854594306010840092163547958583171055150291299048150947498666022613713669677775750853684670575783617849 * 3577093815441285117441369 := rfl
  have hBridge15 : (q11EdgeS002G004082E0LogP5 * (q11EdgeS002G004082E0LogY ^ 2)) = N3.frac (720400525650345418813478319100276820512027094364856932894640601027787711242047885453580690212455668130256974292766247409760801718994140625) (2094990136122703737119907725151424283791283722178692117869141749693508361515409042150112358330664880687598945218264189363300662584471542292959395281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2094990136122703737119907725151424283791283722178692117869141749693508361515409042150112358330664880687598945218264189363300662584471542292959395281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2094990136122703737119907725151424283791283722178692117869141749693508361515409042150112358330664880687598945218264189363300662584471542292959395281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (720400525650345418813478319100276820512027094364856932894640601027787711242047885453580690212455668130256974292766247409760801718994140625 : Int) * 2094990136122703737119907725151424283791283722178692117869141749693508361515409042150112358330664880687598945218264189363300662584471542292959395281 = (720400525650345418813478319100276820512027094364856932894640601027787711242047885453580690212455668130256974292766247409760801718994140625 : Int) * 2094990136122703737119907725151424283791283722178692117869141749693508361515409042150112358330664880687598945218264189363300662584471542292959395281 := rfl
  have hBridge19 : (q11EdgeS002G004082E0LogP5 * (q11EdgeS002G004082E0LogY ^ 2)) = q11EdgeS002G004082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082E0LogY ^ 2) 5 q11EdgeS002G004082E0LogP5 q11EdgeS002G004082E0LogP6 q11EdgeS002G004082E0LogP5_exact hBridge19
def q11EdgeS002G004082E0LogPositive : QI := ⟨((60168725649 : Rat) / 34359738368), ((1925399221023 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G004082E0LogPositive_exact : logPos q11EdgeS002G004082E0LogArgument q11EdgeS002G004082E0LogK = q11EdgeS002G004082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G004082E0LogArgument q11EdgeS002G004082E0LogK q11EdgeS002G004082E0LogDown q11EdgeS002G004082E0LogUp q11EdgeS002G004082E0LogY q11EdgeS002G004082E0LogH0 q11EdgeS002G004082E0LogP6 q11EdgeS002G004082E0LogPositive
    q11EdgeS002G004082E0LogDown_exact q11EdgeS002G004082E0LogUp_exact q11EdgeS002G004082E0LogY_exact q11EdgeS002G004082E0LogH0_exact q11EdgeS002G004082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082E0LogDown = N3.frac (791809026011) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G004082E0LogUp = N3.frac (197952256503) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G004082E0LogY = N3.frac (-307702601765) (1891320653787) := rfl
  have hBridge7 : q11EdgeS002G004082E0LogH0 = N3.frac (5055641555409422827671675932268696718268667333400506364915246370018840048258094208637807710418846789495323401849178005636572) (5010716917897646116142644862395870520788510354756767130138508047780745291439710809304583994729465414757303746626037259841597) := rfl
  have hBridge8 : q11EdgeS002G004082E0LogP6 = N3.frac (720400525650345418813478319100276820512027094364856932894640601027787711242047885453580690212455668130256974292766247409760801718994140625) (2094990136122703737119907725151424283791283722178692117869141749693508361515409042150112358330664880687598945218264189363300662584471542292959395281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (791809026011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 791809026010 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G004082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1891320653787 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1891320653786 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-307702601765 : Int) * 1 < (0 : Int) * 1891320653787 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307702601764 rfl
  have hBridge16 : q11EdgeS002G004082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G004082E0LogY) = N3.frac (307702601765) (1891320653787) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-307702601765) (1891320653787))
  have hInt18 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5010716917897646116142644862395870520788510354756767130138508047780745291439710809304583994729465414757303746626037259841597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9476872397099757653931268415697914484586725578916388113936074752793440219035875702348156683727788690431788840002101385680631238098177839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-307702601765 : Int) * (5055641555409422827671675932268696718268667333400506364915246370018840048258094208637807710418846789495323401849178005636572 : Int) * (9476872397099757653931268415697914484586725578916388113936074752793440219035875702348156683727788690431788840002101385680631238098177839 : Int) = (-1555634060190730813871557921557009899276986144766600493252863821770768974916393744218332169041656855018628282049082684460987039435749580 : Int) * 1891320653787 * 5010716917897646116142644862395870520788510354756767130138508047780745291439710809304583994729465414757303746626037259841597 := rfl
  have hBridge22 : (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogH0) = N3.frac (-1555634060190730813871557921557009899276986144766600493252863821770768974916393744218332169041656855018628282049082684460987039435749580) (9476872397099757653931268415697914484586725578916388113936074752793440219035875702348156683727788690431788840002101385680631238098177839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9476872397099757653931268415697914484586725578916388113936074752793440219035875702348156683727788690431788840002101385680631238098177839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9476872397099757653931268415697914484586725578916388113936074752793440219035875702348156683727788690431788840002101385680631238098177839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1555634060190730813871557921557009899276986144766600493252863821770768974916393744218332169041656855018628282049082684460987039435749580 : Int) * (9476872397099757653931268415697914484586725578916388113936074752793440219035875702348156683727788690431788840002101385680631238098177839 : Int) = (-3111268120381461627743115843114019798553972289533200986505727643541537949832787488436664338083313710037256564098165368921974078871499160 : Int) * 1 * 9476872397099757653931268415697914484586725578916388113936074752793440219035875702348156683727788690431788840002101385680631238098177839 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogH0)) = N3.frac (-3111268120381461627743115843114019798553972289533200986505727643541537949832787488436664338083313710037256564098165368921974078871499160) (9476872397099757653931268415697914484586725578916388113936074752793440219035875702348156683727788690431788840002101385680631238098177839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2094990136122703737119907725151424283791283722178692117869141749693508361515409042150112358330664880687598945218264189363300662584471542292959395281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3962298113928908157343732059146503679994358956483014848408848839342903341171074579674081945753461518072469987173459024039887380423513006483416184569905082579147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (307702601765 : Int) * (720400525650345418813478319100276820512027094364856932894640601027787711242047885453580690212455668130256974292766247409760801718994140625 : Int) * (3962298113928908157343732059146503679994358956483014848408848839342903341171074579674081945753461518072469987173459024039887380423513006483416184569905082579147 : Int) = (221669116055484904039855858036574071603272656410239648433678925560853611811272674020783475513737079693401463907920895146959090745246781489102783203125 : Int) * 1891320653787 * 2094990136122703737119907725151424283791283722178692117869141749693508361515409042150112358330664880687598945218264189363300662584471542292959395281 := rfl
  have hBridge32 : ((-q11EdgeS002G004082E0LogY) * q11EdgeS002G004082E0LogP6) = N3.frac (221669116055484904039855858036574071603272656410239648433678925560853611811272674020783475513737079693401463907920895146959090745246781489102783203125) (3962298113928908157343732059146503679994358956483014848408848839342903341171074579674081945753461518072469987173459024039887380423513006483416184569905082579147) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1891320653787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-307702601765 : Int) * (-307702601765 : Int) * (3577093815441285117441369 : Int) = (94680891132950181115225 : Int) * 1891320653787 * 1891320653787 := rfl
  have hBridge37 : (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogY) = N3.frac (94680891132950181115225) (3577093815441285117441369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G004082E0LogY ^ 2) = (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogY) := pow_two q11EdgeS002G004082E0LogY
  have hBridge39 : (q11EdgeS002G004082E0LogY ^ 2) = N3.frac (94680891132950181115225) (3577093815441285117441369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3577093815441285117441369 - (94680891132950181115225 : Int) * 1) * (3577093815441285117441369 : Int) = (3482412924308334936326144 : Int) * 1 * 3577093815441285117441369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G004082E0LogY ^ 2)) = N3.frac (3482412924308334936326144) (3577093815441285117441369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3962298113928908157343732059146503679994358956483014848408848839342903341171074579674081945753461518072469987173459024039887380423513006483416184569905082579147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3577093815441285117441369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3857421379988700820338184749910854510772411490528693788385856436515163027389031878800195197345169893172241870109770162660656836763089456085534507870217905897472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3482412924308334936326144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (221669116055484904039855858036574071603272656410239648433678925560853611811272674020783475513737079693401463907920895146959090745246781489102783203125 : Int) * 3577093815441285117441369 * (3857421379988700820338184749910854510772411490528693788385856436515163027389031878800195197345169893172241870109770162660656836763089456085534507870217905897472 : Int) = (221669116055484904039855858036574071603272656410239648433678925560853611811272674020783475513737079693401463907920895146959090745246781489102783203125 : Int) * 3962298113928908157343732059146503679994358956483014848408848839342903341171074579674081945753461518072469987173459024039887380423513006483416184569905082579147 * (3482412924308334936326144 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G004082E0LogY) * q11EdgeS002G004082E0LogP6) / ((1 : Rat) - (q11EdgeS002G004082E0LogY ^ 2))) = N3.frac (221669116055484904039855858036574071603272656410239648433678925560853611811272674020783475513737079693401463907920895146959090745246781489102783203125) (3857421379988700820338184749910854510772411490528693788385856436515163027389031878800195197345169893172241870109770162660656836763089456085534507870217905897472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3857421379988700820338184749910854510772411490528693788385856436515163027389031878800195197345169893172241870109770162660656836763089456085534507870217905897472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1928710689994350410169092374955427255386205745264346894192928218257581513694515939400097598672584946586120935054885081330328418381544728042767253935108952948736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (221669116055484904039855858036574071603272656410239648433678925560853611811272674020783475513737079693401463907920895146959090745246781489102783203125 : Int) * (1928710689994350410169092374955427255386205745264346894192928218257581513694515939400097598672584946586120935054885081330328418381544728042767253935108952948736 : Int) = (221669116055484904039855858036574071603272656410239648433678925560853611811272674020783475513737079693401463907920895146959090745246781489102783203125 : Int) * 1 * 3857421379988700820338184749910854510772411490528693788385856436515163027389031878800195197345169893172241870109770162660656836763089456085534507870217905897472 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G004082E0LogY) * q11EdgeS002G004082E0LogP6) / ((1 : Rat) - (q11EdgeS002G004082E0LogY ^ 2)))) = N3.frac (221669116055484904039855858036574071603272656410239648433678925560853611811272674020783475513737079693401463907920895146959090745246781489102783203125) (1928710689994350410169092374955427255386205745264346894192928218257581513694515939400097598672584946586120935054885081330328418381544728042767253935108952948736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G004082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G004082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G004082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G004082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((197952256503 : Int) * 1099511627776 - (791809026011 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G004082E0LogUp - q11EdgeS002G004082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (791809026011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (791809026011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (791809026011 : Int) = (1 : Int) * 1099511627776 * (791809026011 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G004082E0LogUp - q11EdgeS002G004082E0LogDown) / q11EdgeS002G004082E0LogDown) = N3.frac (1) (791809026011) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9476872397099757653931268415697914484586725578916388113936074752793440219035875702348156683727788690431788840002101385680631238098177839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1928710689994350410169092374955427255386205745264346894192928218257581513694515939400097598672584946586120935054885081330328418381544728042767253935108952948736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (148510723129564981583020112871567898664737842385354710852855472805833776554477727333807515097789040887131311999226151262435288215378944059293078553003389377052672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3111268120381461627743115843114019798553972289533200986505727643541537949832787488436664338083313710037256564098165368921974078871499160 : Int) * 1928710689994350410169092374955427255386205745264346894192928218257581513694515939400097598672584946586120935054885081330328418381544728042767253935108952948736 - (221669116055484904039855858036574071603272656410239648433678925560853611811272674020783475513737079693401463907920895146959090745246781489102783203125 : Int) * 9476872397099757653931268415697914484586725578916388113936074752793440219035875702348156683727788690431788840002101385680631238098177839) * (148510723129564981583020112871567898664737842385354710852855472805833776554477727333807515097789040887131311999226151262435288215378944059293078553003389377052672 : Int) = (-48756241427390582917415712283407730263865328259908323887108991690923338407354267950069165831626323617311241219823166876603210332797241939639008773320454225816305 : Int) * 9476872397099757653931268415697914484586725578916388113936074752793440219035875702348156683727788690431788840002101385680631238098177839 * 1928710689994350410169092374955427255386205745264346894192928218257581513694515939400097598672584946586120935054885081330328418381544728042767253935108952948736 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082E0LogY) * q11EdgeS002G004082E0LogP6) / ((1 : Rat) - (q11EdgeS002G004082E0LogY ^ 2))))) = N3.frac (-48756241427390582917415712283407730263865328259908323887108991690923338407354267950069165831626323617311241219823166876603210332797241939639008773320454225816305) (148510723129564981583020112871567898664737842385354710852855472805833776554477727333807515097789040887131311999226151262435288215378944059293078553003389377052672) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G004082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (148510723129564981583020112871567898664737842385354710852855472805833776554477727333807515097789040887131311999226151262435288215378944059293078553003389377052672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (70815431179792872230062538562568616230362816994359355379512535479466331746329177538779981182951469844403892516720843917100566966714355497023143078328795136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-48756241427390582917415712283407730263865328259908323887108991690923338407354267950069165831626323617311241219823166876603210332797241939639008773320454225816305 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 148510723129564981583020112871567898664737842385354710852855472805833776554477727333807515097789040887131311999226151262435288215378944059293078553003389377052672) * (70815431179792872230062538562568616230362816994359355379512535479466331746329177538779981182951469844403892516720843917100566966714355497023143078328795136000000000000000000000 : Int) = (124007761780328412227264077976491715371949257185661481094349274078021024670523672484895534988968273457814317189444236719882834407683047802300954585953081130774332248184846834011 : Int) * 148510723129564981583020112871567898664737842385354710852855472805833776554477727333807515097789040887131311999226151262435288215378944059293078553003389377052672 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082E0LogY) * q11EdgeS002G004082E0LogP6) / ((1 : Rat) - (q11EdgeS002G004082E0LogY ^ 2))))) + ((q11EdgeS002G004082E0LogK : Rat) * L2.lo)) = N3.frac (124007761780328412227264077976491715371949257185661481094349274078021024670523672484895534988968273457814317189444236719882834407683047802300954585953081130774332248184846834011) (70815431179792872230062538562568616230362816994359355379512535479466331746329177538779981182951469844403892516720843917100566966714355497023143078328795136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9476872397099757653931268415697914484586725578916388113936074752793440219035875702348156683727788690431788840002101385680631238098177839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1928710689994350410169092374955427255386205745264346894192928218257581513694515939400097598672584946586120935054885081330328418381544728042767253935108952948736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (148510723129564981583020112871567898664737842385354710852855472805833776554477727333807515097789040887131311999226151262435288215378944059293078553003389377052672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3111268120381461627743115843114019798553972289533200986505727643541537949832787488436664338083313710037256564098165368921974078871499160 : Int) * 1928710689994350410169092374955427255386205745264346894192928218257581513694515939400097598672584946586120935054885081330328418381544728042767253935108952948736 + (221669116055484904039855858036574071603272656410239648433678925560853611811272674020783475513737079693401463907920895146959090745246781489102783203125 : Int) * 9476872397099757653931268415697914484586725578916388113936074752793440219035875702348156683727788690431788840002101385680631238098177839) * (148510723129564981583020112871567898664737842385354710852855472805833776554477727333807515097789040887131311999226151262435288215378944059293078553003389377052672 : Int) = (-48756241393253539044871037061269928126232921233004334799932085832136783870982811731133174032425668388195730947039341434783392480165541964871004423998625612535055 : Int) * 9476872397099757653931268415697914484586725578916388113936074752793440219035875702348156683727788690431788840002101385680631238098177839 * 1928710689994350410169092374955427255386205745264346894192928218257581513694515939400097598672584946586120935054885081330328418381544728042767253935108952948736 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082E0LogY) * q11EdgeS002G004082E0LogP6) / ((1 : Rat) - (q11EdgeS002G004082E0LogY ^ 2))))) = N3.frac (-48756241393253539044871037061269928126232921233004334799932085832136783870982811731133174032425668388195730947039341434783392480165541964871004423998625612535055) (148510723129564981583020112871567898664737842385354710852855472805833776554477727333807515097789040887131311999226151262435288215378944059293078553003389377052672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (148510723129564981583020112871567898664737842385354710852855472805833776554477727333807515097789040887131311999226151262435288215378944059293078553003389377052672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (791809026011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (148510723129564981583020112871567898664737842385354710852855472805833776554477727333807515097789040887131311999226151262435288215378944059293078553003389377052672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-48756241393253539044871037061269928126232921233004334799932085832136783870982811731133174032425668388195730947039341434783392480165541964871004423998625612535055 : Int) * 791809026011 + (1 : Int) * 148510723129564981583020112871567898664737842385354710852855472805833776554477727333807515097789040887131311999226151262435288215378944059293078553003389377052672) * (148510723129564981583020112871567898664737842385354710852855472805833776554477727333807515097789040887131311999226151262435288215378944059293078553003389377052672 : Int) = (-48756241393065980279750946304478404617448290202455679623261594702992368093149476950483286562278720665821355517854712283715600496444596636326027032637974051525903 : Int) * 148510723129564981583020112871567898664737842385354710852855472805833776554477727333807515097789040887131311999226151262435288215378944059293078553003389377052672 * 791809026011 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082E0LogY) * q11EdgeS002G004082E0LogP6) / ((1 : Rat) - (q11EdgeS002G004082E0LogY ^ 2))))) + ((q11EdgeS002G004082E0LogUp - q11EdgeS002G004082E0LogDown) / q11EdgeS002G004082E0LogDown)) = N3.frac (-48756241393065980279750946304478404617448290202455679623261594702992368093149476950483286562278720665821355517854712283715600496444596636326027032637974051525903) (148510723129564981583020112871567898664737842385354710852855472805833776554477727333807515097789040887131311999226151262435288215378944059293078553003389377052672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G004082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (148510723129564981583020112871567898664737842385354710852855472805833776554477727333807515097789040887131311999226151262435288215378944059293078553003389377052672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (70815431179792872230062538562568616230362816994359355379512535479466331746329177538779981182951469844403892516720843917100566966714355497023143078328795136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-48756241393065980279750946304478404617448290202455679623261594702992368093149476950483286562278720665821355517854712283715600496444596636326027032637974051525903 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 148510723129564981583020112871567898664737842385354710852855472805833776554477727333807515097789040887131311999226151262435288215378944059293078553003389377052672) * (70815431179792872230062538562568616230362816994359355379512535479466331746329177538779981182951469844403892516720843917100566966714355497023143078328795136000000000000000000000 : Int) = (124007761796695658205672079946934497102203477383371207408818425820520869434643468006633292003724970222517737946385947056352963312192746554275197561821600440041510419180087125669 : Int) * 148510723129564981583020112871567898664737842385354710852855472805833776554477727333807515097789040887131311999226151262435288215378944059293078553003389377052672 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082E0LogY) * q11EdgeS002G004082E0LogP6) / ((1 : Rat) - (q11EdgeS002G004082E0LogY ^ 2))))) + ((q11EdgeS002G004082E0LogUp - q11EdgeS002G004082E0LogDown) / q11EdgeS002G004082E0LogDown)) + ((q11EdgeS002G004082E0LogK : Rat) * L2.hi)) = N3.frac (124007761796695658205672079946934497102203477383371207408818425820520869434643468006633292003724970222517737946385947056352963312192746554275197561821600440041510419180087125669) (70815431179792872230062538562568616230362816994359355379512535479466331746329177538779981182951469844403892516720843917100566966714355497023143078328795136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (70815431179792872230062538562568616230362816994359355379512535479466331746329177538779981182951469844403892516720843917100566966714355497023143078328795136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1925399220768 : Int) * 70815431179792872230062538562568616230362816994359355379512535479466331746329177538779981182951469844403892516720843917100566966714355497023143078328795136000000000000000000000 ≤ (124007761780328412227264077976491715371949257185661481094349274078021024670523672484895534988968273457814317189444236719882834407683047802300954585953081130774332248184846834011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24205164457669850666633727917803635419829026266795453156430051365358142619688577982405667646211102963470792091461775989427222581044988363489395909568193073170563800674689089536 rfl
  have hInt115 : (124007761780328412227264077976491715371949257185661481094349274078021024670523672484895534988968273457814317189444236719882834407683047802300954585953081130774332248184846834011 : Int) * 1099511627776 < ((1925399220768 : Int)+1) * 70815431179792872230062538562568616230362816994359355379512535479466331746329177538779981182951469844403892516720843917100566966714355497023143078328795136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46610266722123021563428810644764980810533790727563902223082484114108189126640599556374313536740366880933100425259067927673344385669367133533747168760602062829436199325310910463 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082E0LogY) * q11EdgeS002G004082E0LogP6) / ((1 : Rat) - (q11EdgeS002G004082E0LogY ^ 2))))) + ((q11EdgeS002G004082E0LogK : Rat) * L2.lo))) = N3.frac (1925399220768) 1099511627776 := root129_rdn_cert (1925399220768 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (70815431179792872230062538562568616230362816994359355379512535479466331746329177538779981182951469844403892516720843917100566966714355497023143078328795136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1925399221023 : Int)-1) * 70815431179792872230062538562568616230362816994359355379512535479466331746329177538779981182951469844403892516720843917100566966714355497023143078328795136000000000000000000000 < (124007761796695658205672079946934497102203477383371207408818425820520869434643468006633292003724970222517737946385947056352963312192746554275197561821600440041510419180087125669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33062912719852299816107312726666508785031236868957480494197155605577013022233890626588559532428780825288076446123510843889754998194280142141007101296461010361686829823262982143 rfl
  have hInt119 : (124007761796695658205672079946934497102203477383371207408818425820520869434643468006633292003724970222517737946385947056352963312192746554275197561821600440041510419180087125669 : Int) * 1099511627776 ≤ (1925399221023 : Int) * 70815431179792872230062538562568616230362816994359355379512535479466331746329177538779981182951469844403892516720843917100566966714355497023143078328795136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37752518459940572413955225835902107445331580125401874885315379873889318724095286912191421650522689019115816070597333073210811968520075354882135977032334125638313170176737017856 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082E0LogY) * q11EdgeS002G004082E0LogP6) / ((1 : Rat) - (q11EdgeS002G004082E0LogY ^ 2))))) + ((q11EdgeS002G004082E0LogUp - q11EdgeS002G004082E0LogDown) / q11EdgeS002G004082E0LogDown)) + ((q11EdgeS002G004082E0LogK : Rat) * L2.hi))) = N3.frac (1925399221023) 1099511627776 := root129_rup_cert (1925399221023 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G004082E0LogPositive.lo = N3.frac (60168725649) (34359738368) := rfl
  have hBridge122 : q11EdgeS002G004082E0LogPositive.hi = N3.frac (1925399221023) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1925399220768 : Int) * 34359738368 = (60168725649 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082E0LogY) * q11EdgeS002G004082E0LogP6) / ((1 : Rat) - (q11EdgeS002G004082E0LogY ^ 2))))) + ((q11EdgeS002G004082E0LogK : Rat) * L2.lo))) = q11EdgeS002G004082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1925399221023 : Int) * 1099511627776 = (1925399221023 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G004082E0LogY * q11EdgeS002G004082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082E0LogY) * q11EdgeS002G004082E0LogP6) / ((1 : Rat) - (q11EdgeS002G004082E0LogY ^ 2))))) + ((q11EdgeS002G004082E0LogUp - q11EdgeS002G004082E0LogDown) / q11EdgeS002G004082E0LogDown)) + ((q11EdgeS002G004082E0LogK : Rat) * L2.hi))) = q11EdgeS002G004082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G004082E0LogValue : QI := ⟨((60168725649 : Rat) / 34359738368), ((1925399221023 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G004082E0LogValue_exact : logI q11EdgeS002G004082E0LogArgument = q11EdgeS002G004082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G004082E0LogArgument q11EdgeS002G004082E0LogK q11EdgeS002G004082E0LogPositive q11EdgeS002G004082E0LogValue q11EdgeS002G004082E0LogK_exact q11EdgeS002G004082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082E0LogArgument = N3.frac (232392228140873889991479633480187477243121) (40337686969297077871785399324978025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40337686969297077871785399324978025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40337686969297077871785399324978024999999 rfl
  have hInt7 : (0 : Int) * 40337686969297077871785399324978025000000 < (232392228140873889991479633480187477243121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232392228140873889991479633480187477243120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G004082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082E0LogPositive.lo = N3.frac (60168725649) (34359738368) := rfl
  have hBridge10 : q11EdgeS002G004082E0LogPositive.hi = N3.frac (1925399221023) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G004082E0LogValue.lo = N3.frac (60168725649) (34359738368) := rfl
  have hBridge12 : q11EdgeS002G004082E0LogValue.hi = N3.frac (1925399221023) (1099511627776) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (60168725649 : Int) * 34359738368 = (60168725649 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS002G004082E0LogPositive.lo = q11EdgeS002G004082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1925399221023 : Int) * 1099511627776 = (1925399221023 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G004082E0LogPositive.hi = q11EdgeS002G004082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G004082E0AtanMagnitude : Rat := ((481153465039305212761 : Rat) / 29724925930000000000)
def q11EdgeS002G004082E0AtanReduced : Rat := ((29724925930000000000 : Rat) / 481153465039305212761)
def q11EdgeS002G004082E0AtanRatio : Rat := ((29724925930000000000 : Rat) / 481153465039305212761)
def q11EdgeS002G004082E0AtanDown : Rat := ((16981537113 : Rat) / 274877906944)
def q11EdgeS002G004082E0AtanUp : Rat := ((67926148453 : Rat) / 1099511627776)
def q11EdgeS002G004082E0AtanIndex : Nat := 0
theorem q11EdgeS002G004082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G004082E0AtanArgument = q11EdgeS002G004082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G004082E0AtanArgument = N3.frac (481153465039305212761) (29724925930000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt5 : (0 : Int) * 29724925930000000000 ≤ (481153465039305212761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481153465039305212761 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G004082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G004082E0AtanMagnitude = N3.frac (481153465039305212761) (29724925930000000000) := rfl
  have hInt8 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (481153465039305212761 : Int) * 29724925930000000000 = (481153465039305212761 : Int) * 29724925930000000000 := rfl
  have hBridge11 : q11EdgeS002G004082E0AtanArgument = q11EdgeS002G004082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G004082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G004082E0AtanMagnitude = q11EdgeS002G004082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G004082E0AtanMagnitude = N3.frac (481153465039305212761) (29724925930000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt5 : (1 : Int) * 29724925930000000000 < (481153465039305212761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451428539109305212760 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G004082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (481153465039305212761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (481153465039305212761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 29724925930000000000 * (481153465039305212761 : Int) = (29724925930000000000 : Int) * 1 * (481153465039305212761 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G004082E0AtanMagnitude) = N3.frac (29724925930000000000) (481153465039305212761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G004082E0AtanReduced = N3.frac (29724925930000000000) (481153465039305212761) := rfl
  have hInt14 : (481153465039305212761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (481153465039305212761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29724925930000000000 : Int) * 481153465039305212761 = (29724925930000000000 : Int) * 481153465039305212761 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G004082E0AtanMagnitude) = q11EdgeS002G004082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G004082E0AtanIndex_exact : atIdx q11EdgeS002G004082E0AtanReduced = q11EdgeS002G004082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G004082E0AtanReduced = N3.frac (29724925930000000000) (481153465039305212761) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (481153465039305212761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481153465039305212760 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (29724925930000000000 : Int) * 8 < (1 : Int) * 481153465039305212761 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243354057599305212760 rfl
  have hBridge13 : q11EdgeS002G004082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G004082E0AtanIndex]
theorem q11EdgeS002G004082E0AtanRatio_exact : (q11EdgeS002G004082E0AtanReduced - (q11EdgeS002G004082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G004082E0AtanReduced * ((q11EdgeS002G004082E0AtanIndex : Rat) / 4)) = q11EdgeS002G004082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G004082E0AtanReduced = N3.frac (29724925930000000000) (481153465039305212761) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G004082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G004082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G004082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G004082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (481153465039305212761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (481153465039305212761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((29724925930000000000 : Int) * 1 - (0 : Int) * 481153465039305212761) * (481153465039305212761 : Int) = (29724925930000000000 : Int) * 481153465039305212761 * 1 := rfl
  have hBridge16 : (q11EdgeS002G004082E0AtanReduced - ((q11EdgeS002G004082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (29724925930000000000) (481153465039305212761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (481153465039305212761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29724925930000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 481153465039305212761 * 1 := rfl
  have hBridge22 : (q11EdgeS002G004082E0AtanReduced * ((q11EdgeS002G004082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G004082E0AtanReduced * ((q11EdgeS002G004082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (481153465039305212761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (481153465039305212761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (29724925930000000000 : Int) * 1 * (481153465039305212761 : Int) = (29724925930000000000 : Int) * 481153465039305212761 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082E0AtanReduced - ((q11EdgeS002G004082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082E0AtanReduced * ((q11EdgeS002G004082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (29724925930000000000) (481153465039305212761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G004082E0AtanRatio = N3.frac (29724925930000000000) (481153465039305212761) := rfl
  have hInt35 : (481153465039305212761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (481153465039305212761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (29724925930000000000 : Int) * 481153465039305212761 = (29724925930000000000 : Int) * 481153465039305212761 := rfl
  have hBridge38 : ((q11EdgeS002G004082E0AtanReduced - ((q11EdgeS002G004082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082E0AtanReduced * ((q11EdgeS002G004082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G004082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G004082E0AtanDown_exact : rdn q11EdgeS002G004082E0AtanRatio = q11EdgeS002G004082E0AtanDown := by
  have hBridge1 : q11EdgeS002G004082E0AtanRatio = N3.frac (29724925930000000000) (481153465039305212761) := rfl
  have hInt2 : 0 < (481153465039305212761 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (67926148452 : Int) * 481153465039305212761 ≤ (29724925930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361292734738869204028 rfl
  have hInt4 : (29724925930000000000 : Int) * 1099511627776 < ((67926148452 : Int)+1) * 481153465039305212761 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119860730300436008732 rfl
  have hBridge5 : (rdn q11EdgeS002G004082E0AtanRatio) = N3.frac (67926148452) 1099511627776 := root129_rdn_cert (67926148452 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082E0AtanDown = N3.frac (16981537113) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67926148452 : Int) * 274877906944 = (16981537113 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G004082E0AtanRatio) = q11EdgeS002G004082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G004082E0AtanUp_exact : rup q11EdgeS002G004082E0AtanRatio = q11EdgeS002G004082E0AtanUp := by
  have hBridge1 : q11EdgeS002G004082E0AtanRatio = N3.frac (29724925930000000000) (481153465039305212761) := rfl
  have hInt2 : 0 < (481153465039305212761 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((67926148453 : Int)-1) * 481153465039305212761 < (29724925930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361292734738869204027 rfl
  have hInt4 : (29724925930000000000 : Int) * 1099511627776 ≤ (67926148453 : Int) * 481153465039305212761 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119860730300436008733 rfl
  have hBridge5 : (rup q11EdgeS002G004082E0AtanRatio) = N3.frac (67926148453) 1099511627776 := root129_rup_cert (67926148453 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082E0AtanUp = N3.frac (67926148453) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67926148453 : Int) * 1099511627776 = (67926148453 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G004082E0AtanRatio) = q11EdgeS002G004082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G004082E0AtanH0 : Rat := ((946907348597081175134920017484293303801514101798185854117669172847808641325184632422739846185071023958957809935175117 : Rat) / (385 * 2 ^ 380))
def q11EdgeS002G004082E0AtanH1 : Rat := ((12519485127669843367127236487279447183929676325000910262649325346715790511099447016765952409641 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS002G004082E0AtanH2 : Rat := ((33124374831123011559880036461490242491976342499755222878851457769591917 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G004082E0AtanH3 : Rat := ((62613065149031151358955290843541271303760827431 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G004082E0AtanH4 : Rat := ((828541147560575790237575 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G004082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082E0AtanP1 : Rat := ((288372602720196374769 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G004082E0AtanP2 : Rat := ((83158757999620209604890176106409899803361 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G004082E0AtanP3 : Rat := ((23980707483329430897166625244313470371072893337235118161798609 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G004082E0AtanP4 : Rat := ((6915379032039398204884819783564863889248756076807145496615868139233327386466896321 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G004082E0AtanP5 : Rat := ((1994205850265873535885095479226130150841809795534060440410965196817485295188890601709781403611183324849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G004082E0AtanP6 : Rat := ((575074331401012167250738711704337491866994865340483537165239438584213036934539950054400160644888771613944022880513874334881 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G004082E0AtanH6_exact : hsum (-q11EdgeS002G004082E0AtanDown ^ 2) 6 0 = q11EdgeS002G004082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G004082E0AtanDown = N3.frac (16981537113) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16981537113 : Int) * (16981537113 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (288372602720196374769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanDown) = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E0AtanDown ^ 2) = (q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanDown) := pow_two q11EdgeS002G004082E0AtanDown
  have hBridge8 : (q11EdgeS002G004082E0AtanDown ^ 2) = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082E0AtanDown ^ 2)) = N3.frac (-288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G004082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G004082E0AtanH5_exact : hsum (-q11EdgeS002G004082E0AtanDown ^ 2) 5 1 = q11EdgeS002G004082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G004082E0AtanDown = N3.frac (16981537113) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16981537113 : Int) * (16981537113 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (288372602720196374769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanDown) = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E0AtanDown ^ 2) = (q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanDown) := pow_two q11EdgeS002G004082E0AtanDown
  have hBridge8 : (q11EdgeS002G004082E0AtanDown ^ 2) = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082E0AtanDown ^ 2)) = N3.frac (-288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-288372602720196374769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082E0AtanDown ^ 2)) * q11EdgeS002G004082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082E0AtanDown ^ 2)) * q11EdgeS002G004082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082E0AtanDown ^ 2)) * q11EdgeS002G004082E0AtanH6)) = q11EdgeS002G004082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082E0AtanDown ^ 2) 5 0 q11EdgeS002G004082E0AtanH6 q11EdgeS002G004082E0AtanH5 q11EdgeS002G004082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e3669a9ea850712c : q11EdgeS002G004082E0AtanH4 = N3.frac (828541147560575790237575) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G004082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082E0AtanH4_exact : hsum (-q11EdgeS002G004082E0AtanDown ^ 2) 4 2 = q11EdgeS002G004082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G004082E0AtanDown = N3.frac (16981537113) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16981537113 : Int) * (16981537113 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (288372602720196374769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanDown) = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E0AtanDown ^ 2) = (q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanDown) := pow_two q11EdgeS002G004082E0AtanDown
  have hBridge8 : (q11EdgeS002G004082E0AtanDown ^ 2) = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082E0AtanDown ^ 2)) = N3.frac (-288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082E0AtanH4 = N3.frac (828541147560575790237575) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e3669a9ea850712c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-288372602720196374769 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-288372602720196374769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082E0AtanDown ^ 2)) * q11EdgeS002G004082E0AtanH5) = N3.frac (-288372602720196374769) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-288372602720196374769 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828541147560575790237575 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082E0AtanDown ^ 2)) * q11EdgeS002G004082E0AtanH5)) = N3.frac (828541147560575790237575) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828541147560575790237575 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828541147560575790237575 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082E0AtanDown ^ 2)) * q11EdgeS002G004082E0AtanH5)) = q11EdgeS002G004082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082E0AtanDown ^ 2) 4 1 q11EdgeS002G004082E0AtanH5 q11EdgeS002G004082E0AtanH4 q11EdgeS002G004082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_46ed6bf6dabc6429 : q11EdgeS002G004082E0AtanH3 = N3.frac (62613065149031151358955290843541271303760827431) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G004082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082E0AtanH3_exact : hsum (-q11EdgeS002G004082E0AtanDown ^ 2) 3 3 = q11EdgeS002G004082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G004082E0AtanDown = N3.frac (16981537113) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16981537113 : Int) * (16981537113 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (288372602720196374769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanDown) = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E0AtanDown ^ 2) = (q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanDown) := pow_two q11EdgeS002G004082E0AtanDown
  have hBridge8 : (q11EdgeS002G004082E0AtanDown ^ 2) = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082E0AtanDown ^ 2)) = N3.frac (-288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082E0AtanH3 = N3.frac (62613065149031151358955290843541271303760827431) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_46ed6bf6dabc6429
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082E0AtanH4 = N3.frac (828541147560575790237575) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e3669a9ea850712c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-288372602720196374769 : Int) * (828541147560575790237575 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-26547618575869058229898830319502099582860575 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082E0AtanDown ^ 2)) * q11EdgeS002G004082E0AtanH4) = N3.frac (-26547618575869058229898830319502099582860575) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-26547618575869058229898830319502099582860575 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62613065149031151358955290843541271303760827431 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082E0AtanDown ^ 2)) * q11EdgeS002G004082E0AtanH4)) = N3.frac (62613065149031151358955290843541271303760827431) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62613065149031151358955290843541271303760827431 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62613065149031151358955290843541271303760827431 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082E0AtanDown ^ 2)) * q11EdgeS002G004082E0AtanH4)) = q11EdgeS002G004082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082E0AtanDown ^ 2) 3 2 q11EdgeS002G004082E0AtanH4 q11EdgeS002G004082E0AtanH3 q11EdgeS002G004082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3028cf2209d865e5 : q11EdgeS002G004082E0AtanH2 = N3.frac (33124374831123011559880036461490242491976342499755222878851457769591917) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G004082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082E0AtanH2_exact : hsum (-q11EdgeS002G004082E0AtanDown ^ 2) 2 4 = q11EdgeS002G004082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G004082E0AtanDown = N3.frac (16981537113) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16981537113 : Int) * (16981537113 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (288372602720196374769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanDown) = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E0AtanDown ^ 2) = (q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanDown) := pow_two q11EdgeS002G004082E0AtanDown
  have hBridge8 : (q11EdgeS002G004082E0AtanDown ^ 2) = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082E0AtanDown ^ 2)) = N3.frac (-288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082E0AtanH2 = N3.frac (33124374831123011559880036461490242491976342499755222878851457769591917) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3028cf2209d865e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082E0AtanH3 = N3.frac (62613065149031151358955290843541271303760827431) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_46ed6bf6dabc6429
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-288372602720196374769 : Int) * (62613065149031151358955290843541271303760827431 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-18055892561315333429945225143588499588923885762952483573638011488439 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082E0AtanDown ^ 2)) * q11EdgeS002G004082E0AtanH3) = N3.frac (-18055892561315333429945225143588499588923885762952483573638011488439) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-18055892561315333429945225143588499588923885762952483573638011488439 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33124374831123011559880036461490242491976342499755222878851457769591917 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082E0AtanDown ^ 2)) * q11EdgeS002G004082E0AtanH3)) = N3.frac (33124374831123011559880036461490242491976342499755222878851457769591917) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33124374831123011559880036461490242491976342499755222878851457769591917 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33124374831123011559880036461490242491976342499755222878851457769591917 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082E0AtanDown ^ 2)) * q11EdgeS002G004082E0AtanH3)) = q11EdgeS002G004082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082E0AtanDown ^ 2) 2 3 q11EdgeS002G004082E0AtanH3 q11EdgeS002G004082E0AtanH2 q11EdgeS002G004082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_84a063d36450ba04 : q11EdgeS002G004082E0AtanH1 = N3.frac (12519485127669843367127236487279447183929676325000910262649325346715790511099447016765952409641) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G004082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082E0AtanH1_exact : hsum (-q11EdgeS002G004082E0AtanDown ^ 2) 1 5 = q11EdgeS002G004082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G004082E0AtanDown = N3.frac (16981537113) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16981537113 : Int) * (16981537113 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (288372602720196374769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanDown) = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E0AtanDown ^ 2) = (q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanDown) := pow_two q11EdgeS002G004082E0AtanDown
  have hBridge8 : (q11EdgeS002G004082E0AtanDown ^ 2) = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082E0AtanDown ^ 2)) = N3.frac (-288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082E0AtanH1 = N3.frac (12519485127669843367127236487279447183929676325000910262649325346715790511099447016765952409641) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_84a063d36450ba04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082E0AtanH2 = N3.frac (33124374831123011559880036461490242491976342499755222878851457769591917) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3028cf2209d865e5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-288372602720196374769 : Int) * (33124374831123011559880036461490242491976342499755222878851457769591917 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-9552162183530308095462984440774096049122993327085680423099940435732765147569031107925142173 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082E0AtanDown ^ 2)) * q11EdgeS002G004082E0AtanH2) = N3.frac (-9552162183530308095462984440774096049122993327085680423099940435732765147569031107925142173) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-9552162183530308095462984440774096049122993327085680423099940435732765147569031107925142173 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12519485127669843367127236487279447183929676325000910262649325346715790511099447016765952409641 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082E0AtanDown ^ 2)) * q11EdgeS002G004082E0AtanH2)) = N3.frac (12519485127669843367127236487279447183929676325000910262649325346715790511099447016765952409641) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12519485127669843367127236487279447183929676325000910262649325346715790511099447016765952409641 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12519485127669843367127236487279447183929676325000910262649325346715790511099447016765952409641 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082E0AtanDown ^ 2)) * q11EdgeS002G004082E0AtanH2)) = q11EdgeS002G004082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082E0AtanDown ^ 2) 1 4 q11EdgeS002G004082E0AtanH2 q11EdgeS002G004082E0AtanH1 q11EdgeS002G004082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d155a13b1080bcbb : q11EdgeS002G004082E0AtanH0 = N3.frac (946907348597081175134920017484293303801514101798185854117669172847808641325184632422739846185071023958957809935175117) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G004082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082E0AtanH0_exact : hsum (-q11EdgeS002G004082E0AtanDown ^ 2) 0 6 = q11EdgeS002G004082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G004082E0AtanDown = N3.frac (16981537113) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16981537113 : Int) * (16981537113 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (288372602720196374769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanDown) = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E0AtanDown ^ 2) = (q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanDown) := pow_two q11EdgeS002G004082E0AtanDown
  have hBridge8 : (q11EdgeS002G004082E0AtanDown ^ 2) = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082E0AtanDown ^ 2)) = N3.frac (-288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082E0AtanH0 = N3.frac (946907348597081175134920017484293303801514101798185854117669172847808641325184632422739846185071023958957809935175117) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d155a13b1080bcbb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082E0AtanH1 = N3.frac (12519485127669843367127236487279447183929676325000910262649325346715790511099447016765952409641) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_84a063d36450ba04
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-288372602720196374769 : Int) * (12519485127669843367127236487279447183929676325000910262649325346715790511099447016765952409641 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-1203425503660980910544384925412403383217124397388956329836637191854038801466997914415935573097258647951676081582643 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082E0AtanDown ^ 2)) * q11EdgeS002G004082E0AtanH1) = N3.frac (-1203425503660980910544384925412403383217124397388956329836637191854038801466997914415935573097258647951676081582643) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-1203425503660980910544384925412403383217124397388956329836637191854038801466997914415935573097258647951676081582643 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (946907348597081175134920017484293303801514101798185854117669172847808641325184632422739846185071023958957809935175117 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082E0AtanDown ^ 2)) * q11EdgeS002G004082E0AtanH1)) = N3.frac (946907348597081175134920017484293303801514101798185854117669172847808641325184632422739846185071023958957809935175117) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (946907348597081175134920017484293303801514101798185854117669172847808641325184632422739846185071023958957809935175117 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (946907348597081175134920017484293303801514101798185854117669172847808641325184632422739846185071023958957809935175117 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082E0AtanDown ^ 2)) * q11EdgeS002G004082E0AtanH1)) = q11EdgeS002G004082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082E0AtanDown ^ 2) 0 5 q11EdgeS002G004082E0AtanH1 q11EdgeS002G004082E0AtanH0 q11EdgeS002G004082E0AtanH1_exact hBridge33
theorem q11EdgeS002G004082E0AtanP0_exact : (q11EdgeS002G004082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G004082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G004082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4404817b867f543d : q11EdgeS002G004082E0AtanP1 = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G004082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082E0AtanP1_exact : (q11EdgeS002G004082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G004082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G004082E0AtanP1 = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4404817b867f543d
  have hBridge2 : q11EdgeS002G004082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082E0AtanDown = N3.frac (16981537113) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16981537113 : Int) * (16981537113 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (288372602720196374769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanDown) = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082E0AtanDown ^ 2) = (q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanDown) := pow_two q11EdgeS002G004082E0AtanDown
  have hBridge10 : (q11EdgeS002G004082E0AtanDown ^ 2) = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (288372602720196374769 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (288372602720196374769 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082E0AtanP0 * (q11EdgeS002G004082E0AtanDown ^ 2)) = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (288372602720196374769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (288372602720196374769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082E0AtanP0 * (q11EdgeS002G004082E0AtanDown ^ 2)) = q11EdgeS002G004082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082E0AtanDown ^ 2) 0 q11EdgeS002G004082E0AtanP0 q11EdgeS002G004082E0AtanP1 q11EdgeS002G004082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6494bc7a5aafc2c3 : q11EdgeS002G004082E0AtanP2 = N3.frac (83158757999620209604890176106409899803361) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G004082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082E0AtanP2_exact : (q11EdgeS002G004082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G004082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G004082E0AtanP2 = N3.frac (83158757999620209604890176106409899803361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6494bc7a5aafc2c3
  have hBridge2 : q11EdgeS002G004082E0AtanP1 = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4404817b867f543d
  have hBridge3 : q11EdgeS002G004082E0AtanDown = N3.frac (16981537113) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16981537113 : Int) * (16981537113 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (288372602720196374769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanDown) = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082E0AtanDown ^ 2) = (q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanDown) := pow_two q11EdgeS002G004082E0AtanDown
  have hBridge10 : (q11EdgeS002G004082E0AtanDown ^ 2) = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (288372602720196374769 : Int) * (288372602720196374769 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (83158757999620209604890176106409899803361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082E0AtanP1 * (q11EdgeS002G004082E0AtanDown ^ 2)) = N3.frac (83158757999620209604890176106409899803361) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83158757999620209604890176106409899803361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (83158757999620209604890176106409899803361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082E0AtanP1 * (q11EdgeS002G004082E0AtanDown ^ 2)) = q11EdgeS002G004082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082E0AtanDown ^ 2) 1 q11EdgeS002G004082E0AtanP1 q11EdgeS002G004082E0AtanP2 q11EdgeS002G004082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1ab91ef99c0903ab : q11EdgeS002G004082E0AtanP3 = N3.frac (23980707483329430897166625244313470371072893337235118161798609) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G004082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082E0AtanP3_exact : (q11EdgeS002G004082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G004082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G004082E0AtanP3 = N3.frac (23980707483329430897166625244313470371072893337235118161798609) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1ab91ef99c0903ab
  have hBridge2 : q11EdgeS002G004082E0AtanP2 = N3.frac (83158757999620209604890176106409899803361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6494bc7a5aafc2c3
  have hBridge3 : q11EdgeS002G004082E0AtanDown = N3.frac (16981537113) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16981537113 : Int) * (16981537113 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (288372602720196374769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanDown) = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082E0AtanDown ^ 2) = (q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanDown) := pow_two q11EdgeS002G004082E0AtanDown
  have hBridge10 : (q11EdgeS002G004082E0AtanDown ^ 2) = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83158757999620209604890176106409899803361 : Int) * (288372602720196374769 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (23980707483329430897166625244313470371072893337235118161798609 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082E0AtanP2 * (q11EdgeS002G004082E0AtanDown ^ 2)) = N3.frac (23980707483329430897166625244313470371072893337235118161798609) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23980707483329430897166625244313470371072893337235118161798609 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (23980707483329430897166625244313470371072893337235118161798609 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082E0AtanP2 * (q11EdgeS002G004082E0AtanDown ^ 2)) = q11EdgeS002G004082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082E0AtanDown ^ 2) 2 q11EdgeS002G004082E0AtanP2 q11EdgeS002G004082E0AtanP3 q11EdgeS002G004082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9dd3ecc68706326c : q11EdgeS002G004082E0AtanP4 = N3.frac (6915379032039398204884819783564863889248756076807145496615868139233327386466896321) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G004082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082E0AtanP4_exact : (q11EdgeS002G004082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G004082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G004082E0AtanP4 = N3.frac (6915379032039398204884819783564863889248756076807145496615868139233327386466896321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9dd3ecc68706326c
  have hBridge2 : q11EdgeS002G004082E0AtanP3 = N3.frac (23980707483329430897166625244313470371072893337235118161798609) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1ab91ef99c0903ab
  have hBridge3 : q11EdgeS002G004082E0AtanDown = N3.frac (16981537113) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16981537113 : Int) * (16981537113 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (288372602720196374769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanDown) = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082E0AtanDown ^ 2) = (q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanDown) := pow_two q11EdgeS002G004082E0AtanDown
  have hBridge10 : (q11EdgeS002G004082E0AtanDown ^ 2) = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23980707483329430897166625244313470371072893337235118161798609 : Int) * (288372602720196374769 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (6915379032039398204884819783564863889248756076807145496615868139233327386466896321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082E0AtanP3 * (q11EdgeS002G004082E0AtanDown ^ 2)) = N3.frac (6915379032039398204884819783564863889248756076807145496615868139233327386466896321) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6915379032039398204884819783564863889248756076807145496615868139233327386466896321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (6915379032039398204884819783564863889248756076807145496615868139233327386466896321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082E0AtanP3 * (q11EdgeS002G004082E0AtanDown ^ 2)) = q11EdgeS002G004082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082E0AtanDown ^ 2) 3 q11EdgeS002G004082E0AtanP3 q11EdgeS002G004082E0AtanP4 q11EdgeS002G004082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c5c9f3c565c05e1c : q11EdgeS002G004082E0AtanP5 = N3.frac (1994205850265873535885095479226130150841809795534060440410965196817485295188890601709781403611183324849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G004082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082E0AtanP5_exact : (q11EdgeS002G004082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G004082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G004082E0AtanP5 = N3.frac (1994205850265873535885095479226130150841809795534060440410965196817485295188890601709781403611183324849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c5c9f3c565c05e1c
  have hBridge2 : q11EdgeS002G004082E0AtanP4 = N3.frac (6915379032039398204884819783564863889248756076807145496615868139233327386466896321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9dd3ecc68706326c
  have hBridge3 : q11EdgeS002G004082E0AtanDown = N3.frac (16981537113) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16981537113 : Int) * (16981537113 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (288372602720196374769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanDown) = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082E0AtanDown ^ 2) = (q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanDown) := pow_two q11EdgeS002G004082E0AtanDown
  have hBridge10 : (q11EdgeS002G004082E0AtanDown ^ 2) = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6915379032039398204884819783564863889248756076807145496615868139233327386466896321 : Int) * (288372602720196374769 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1994205850265873535885095479226130150841809795534060440410965196817485295188890601709781403611183324849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082E0AtanP4 * (q11EdgeS002G004082E0AtanDown ^ 2)) = N3.frac (1994205850265873535885095479226130150841809795534060440410965196817485295188890601709781403611183324849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1994205850265873535885095479226130150841809795534060440410965196817485295188890601709781403611183324849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1994205850265873535885095479226130150841809795534060440410965196817485295188890601709781403611183324849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082E0AtanP4 * (q11EdgeS002G004082E0AtanDown ^ 2)) = q11EdgeS002G004082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082E0AtanDown ^ 2) 4 q11EdgeS002G004082E0AtanP4 q11EdgeS002G004082E0AtanP5 q11EdgeS002G004082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d0305b8b2063457b : q11EdgeS002G004082E0AtanP6 = N3.frac (575074331401012167250738711704337491866994865340483537165239438584213036934539950054400160644888771613944022880513874334881) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G004082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082E0AtanP6_exact : (q11EdgeS002G004082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G004082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G004082E0AtanP6 = N3.frac (575074331401012167250738711704337491866994865340483537165239438584213036934539950054400160644888771613944022880513874334881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d0305b8b2063457b
  have hBridge2 : q11EdgeS002G004082E0AtanP5 = N3.frac (1994205850265873535885095479226130150841809795534060440410965196817485295188890601709781403611183324849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_c5c9f3c565c05e1c
  have hBridge3 : q11EdgeS002G004082E0AtanDown = N3.frac (16981537113) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16981537113 : Int) * (16981537113 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (288372602720196374769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanDown) = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082E0AtanDown ^ 2) = (q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanDown) := pow_two q11EdgeS002G004082E0AtanDown
  have hBridge10 : (q11EdgeS002G004082E0AtanDown ^ 2) = N3.frac (288372602720196374769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1994205850265873535885095479226130150841809795534060440410965196817485295188890601709781403611183324849 : Int) * (288372602720196374769 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (575074331401012167250738711704337491866994865340483537165239438584213036934539950054400160644888771613944022880513874334881 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082E0AtanP5 * (q11EdgeS002G004082E0AtanDown ^ 2)) = N3.frac (575074331401012167250738711704337491866994865340483537165239438584213036934539950054400160644888771613944022880513874334881) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (575074331401012167250738711704337491866994865340483537165239438584213036934539950054400160644888771613944022880513874334881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (575074331401012167250738711704337491866994865340483537165239438584213036934539950054400160644888771613944022880513874334881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082E0AtanP5 * (q11EdgeS002G004082E0AtanDown ^ 2)) = q11EdgeS002G004082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082E0AtanDown ^ 2) 5 q11EdgeS002G004082E0AtanP5 q11EdgeS002G004082E0AtanP6 q11EdgeS002G004082E0AtanP5_exact hBridge19
def q11EdgeS002G004082E0AtanSeries : QI := ⟨((15794559140391035387224859412410688776172786977736275971733403103149098781290116419754744180256799839520012334648774180386583684777525724731949228690823 : Rat) / (5005 * 2 ^ 494)), ((15794559140623863886938726304952489206712081884401677309254668305309562879403480480328582006850678697955921727111528099069429161368187105809543867986553 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G004082E0AtanShifted : QI := ⟨((15794559140391035387224859412410688776172786977736275971733403103149098781290116419754744180256799839520012334648774180386583684777525724731949228690823 : Rat) / (5005 * 2 ^ 494)), ((15794559140623863886938726304952489206712081884401677309254668305309562879403480480328582006850678697955921727111528099069429161368187105809543867986553 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G004082E0AtanPositive : QI := ⟨((7368328297125154856206740933226259244356823264688382527852956928242175556663361250341494753660522652495045044195727863544831705015541619099668014441129065667087806507 : Rat) / (95462799072265625 * 2 ^ 494)), ((7368328297129595707437244278085524386395763141897359379073559452564595140054334659268020873714360913764331925636031189891826060268550973919315004370801396869463560149 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS002G004082E0AtanValue : QI := ⟨((829634447781 : Rat) / 549755813888), ((414817223891 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_0cb660ec9cb7607e : q11EdgeS002G004082E0AtanSeries.lo = N3.frac (15794559140391035387224859412410688776172786977736275971733403103149098781290116419754744180256799839520012334648774180386583684777525724731949228690823) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G004082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b5dcccab4806c246 : q11EdgeS002G004082E0AtanSeries.hi = N3.frac (15794559140623863886938726304952489206712081884401677309254668305309562879403480480328582006850678697955921727111528099069429161368187105809543867986553) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G004082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082E0AtanSeries_exact : atser q11EdgeS002G004082E0AtanRatio = q11EdgeS002G004082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G004082E0AtanRatio q11EdgeS002G004082E0AtanDown q11EdgeS002G004082E0AtanUp q11EdgeS002G004082E0AtanH0 q11EdgeS002G004082E0AtanP6 q11EdgeS002G004082E0AtanSeries
    q11EdgeS002G004082E0AtanDown_exact q11EdgeS002G004082E0AtanUp_exact q11EdgeS002G004082E0AtanH0_exact q11EdgeS002G004082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082E0AtanDown = N3.frac (16981537113) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G004082E0AtanUp = N3.frac (67926148453) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G004082E0AtanH0 = N3.frac (946907348597081175134920017484293303801514101798185854117669172847808641325184632422739846185071023958957809935175117) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d155a13b1080bcbb
  have hBridge7 : q11EdgeS002G004082E0AtanP6 = N3.frac (575074331401012167250738711704337491866994865340483537165239438584213036934539950054400160644888771613944022880513874334881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d0305b8b2063457b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (16981537113 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16981537113 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G004082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (16981537113 : Int) * (946907348597081175134920017484293303801514101798185854117669172847808641325184632422739846185071023958957809935175117 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (16079942282773762459027297059196135633082795705278753117770802927771074343385728337064019803135695059899954238215376373489617221 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanH0) = N3.frac (16079942282773762459027297059196135633082795705278753117770802927771074343385728337064019803135695059899954238215376373489617221) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16981537113 : Int) * (575074331401012167250738711704337491866994865340483537165239438584213036934539950054400160644888771613944022880513874334881 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (9765646101419949403932982609473014601216708965559858567737028339849097862602329913429962696944340688919171332849967521529199891938553 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanP6) = N3.frac (9765646101419949403932982609473014601216708965559858567737028339849097862602329913429962696944340688919171332849967521529199891938553) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9765646101419949403932982609473014601216708965559858567737028339849097862602329913429962696944340688919171332849967521529199891938553 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (9765646101419949403932982609473014601216708965559858567737028339849097862602329913429962696944340688919171332849967521529199891938553 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanP6) / (13 : Rat)) = N3.frac (9765646101419949403932982609473014601216708965559858567737028339849097862602329913429962696944340688919171332849967521529199891938553) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((16079942282773762459027297059196135633082795705278753117770802927771074343385728337064019803135695059899954238215376373489617221 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (9765646101419949403932982609473014601216708965559858567737028339849097862602329913429962696944340688919171332849967521529199891938553 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (15794559140391035387224859412410688776172786977736275971733403103149098781290116419754744180256799839520012334648774180386583684777525724731949228690823 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanH0) - ((q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanP6) / (13 : Rat))) = N3.frac (15794559140391035387224859412410688776172786977736275971733403103149098781290116419754744180256799839520012334648774180386583684777525724731949228690823) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((16079942282773762459027297059196135633082795705278753117770802927771074343385728337064019803135695059899954238215376373489617221 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (9765646101419949403932982609473014601216708965559858567737028339849097862602329913429962696944340688919171332849967521529199891938553 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (15794559140391042906772357505771729804569396271957518908599306584240195938801938103560098384050833180591288981791104648148509979252517302215866021376633 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanH0) + ((q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanP6) / (13 : Rat))) = N3.frac (15794559140391042906772357505771729804569396271957518908599306584240195938801938103560098384050833180591288981791104648148509979252517302215866021376633) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((67926148453 : Int) * 274877906944 - (16981537113 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G004082E0AtanUp - q11EdgeS002G004082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((15794559140391042906772357505771729804569396271957518908599306584240195938801938103560098384050833180591288981791104648148509979252517302215866021376633 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (15794559140623863886938726304952489206712081884401677309254668305309562879403480480328582006850678697955921727111528099069429161368187105809543867986553 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanH0) + ((q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G004082E0AtanUp - q11EdgeS002G004082E0AtanDown)) = N3.frac (15794559140623863886938726304952489206712081884401677309254668305309562879403480480328582006850678697955921727111528099069429161368187105809543867986553) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G004082E0AtanSeries.lo = N3.frac (15794559140391035387224859412410688776172786977736275971733403103149098781290116419754744180256799839520012334648774180386583684777525724731949228690823) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0cb660ec9cb7607e
  have hBridge52 : q11EdgeS002G004082E0AtanSeries.hi = N3.frac (15794559140623863886938726304952489206712081884401677309254668305309562879403480480328582006850678697955921727111528099069429161368187105809543867986553) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b5dcccab4806c246
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (15794559140391035387224859412410688776172786977736275971733403103149098781290116419754744180256799839520012334648774180386583684777525724731949228690823 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (15794559140391035387224859412410688776172786977736275971733403103149098781290116419754744180256799839520012334648774180386583684777525724731949228690823 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanH0) - ((q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanP6) / (13 : Rat))) = q11EdgeS002G004082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (15794559140623863886938726304952489206712081884401677309254668305309562879403480480328582006850678697955921727111528099069429161368187105809543867986553 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (15794559140623863886938726304952489206712081884401677309254668305309562879403480480328582006850678697955921727111528099069429161368187105809543867986553 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanH0) + ((q11EdgeS002G004082E0AtanDown * q11EdgeS002G004082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G004082E0AtanUp - q11EdgeS002G004082E0AtanDown)) = q11EdgeS002G004082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dd85f1034ccbcebd : q11EdgeS002G004082E0AtanShifted.lo = N3.frac (15794559140391035387224859412410688776172786977736275971733403103149098781290116419754744180256799839520012334648774180386583684777525724731949228690823) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G004082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6ecbb01570de136 : q11EdgeS002G004082E0AtanShifted.hi = N3.frac (15794559140623863886938726304952489206712081884401677309254668305309562879403480480328582006850678697955921727111528099069429161368187105809543867986553) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G004082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082E0AtanShifted_exact : atanS q11EdgeS002G004082E0AtanReduced = q11EdgeS002G004082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G004082E0AtanReduced q11EdgeS002G004082E0AtanRatio q11EdgeS002G004082E0AtanIndex q11EdgeS002G004082E0AtanSeries q11EdgeS002G004082E0AtanShifted
    q11EdgeS002G004082E0AtanIndex_exact q11EdgeS002G004082E0AtanRatio_exact q11EdgeS002G004082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082E0AtanSeries.lo = N3.frac (15794559140391035387224859412410688776172786977736275971733403103149098781290116419754744180256799839520012334648774180386583684777525724731949228690823) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0cb660ec9cb7607e
  have hBridge5 : q11EdgeS002G004082E0AtanSeries.hi = N3.frac (15794559140623863886938726304952489206712081884401677309254668305309562879403480480328582006850678697955921727111528099069429161368187105809543867986553) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b5dcccab4806c246
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (15794559140391035387224859412410688776172786977736275971733403103149098781290116419754744180256799839520012334648774180386583684777525724731949228690823 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (15794559140391035387224859412410688776172786977736275971733403103149098781290116419754744180256799839520012334648774180386583684777525724731949228690823 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G004082E0AtanSeries.lo) = N3.frac (15794559140391035387224859412410688776172786977736275971733403103149098781290116419754744180256799839520012334648774180386583684777525724731949228690823) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (15794559140623863886938726304952489206712081884401677309254668305309562879403480480328582006850678697955921727111528099069429161368187105809543867986553 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (15794559140623863886938726304952489206712081884401677309254668305309562879403480480328582006850678697955921727111528099069429161368187105809543867986553 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G004082E0AtanSeries.hi) = N3.frac (15794559140623863886938726304952489206712081884401677309254668305309562879403480480328582006850678697955921727111528099069429161368187105809543867986553) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G004082E0AtanShifted.lo = N3.frac (15794559140391035387224859412410688776172786977736275971733403103149098781290116419754744180256799839520012334648774180386583684777525724731949228690823) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dd85f1034ccbcebd
  have hBridge17 : q11EdgeS002G004082E0AtanShifted.hi = N3.frac (15794559140623863886938726304952489206712081884401677309254668305309562879403480480328582006850678697955921727111528099069429161368187105809543867986553) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a6ecbb01570de136
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (15794559140391035387224859412410688776172786977736275971733403103149098781290116419754744180256799839520012334648774180386583684777525724731949228690823 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (15794559140391035387224859412410688776172786977736275971733403103149098781290116419754744180256799839520012334648774180386583684777525724731949228690823 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G004082E0AtanSeries.lo) = q11EdgeS002G004082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (15794559140623863886938726304952489206712081884401677309254668305309562879403480480328582006850678697955921727111528099069429161368187105809543867986553 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (15794559140623863886938726304952489206712081884401677309254668305309562879403480480328582006850678697955921727111528099069429161368187105809543867986553 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G004082E0AtanSeries.hi) = q11EdgeS002G004082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G004082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d9f981f6b941d5df : q11EdgeS002G004082E0AtanPositive.lo = N3.frac (7368328297125154856206740933226259244356823264688382527852956928242175556663361250341494753660522652495045044195727863544831705015541619099668014441129065667087806507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G004082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a91e79b414154d96 : q11EdgeS002G004082E0AtanPositive.hi = N3.frac (7368328297129595707437244278085524386395763141897359379073559452564595140054334659268020873714360913764331925636031189891826060268550973919315004370801396869463560149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G004082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082E0AtanPositive_exact : atanP q11EdgeS002G004082E0AtanMagnitude = q11EdgeS002G004082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G004082E0AtanMagnitude q11EdgeS002G004082E0AtanReduced q11EdgeS002G004082E0AtanShifted q11EdgeS002G004082E0AtanPositive
    q11EdgeS002G004082E0AtanReduced_exact q11EdgeS002G004082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082E0AtanMagnitude = N3.frac (481153465039305212761) (29724925930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt7 : (1 : Int) * 29724925930000000000 < (481153465039305212761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451428539109305212760 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G004082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G004082E0AtanShifted.lo = N3.frac (15794559140391035387224859412410688776172786977736275971733403103149098781290116419754744180256799839520012334648774180386583684777525724731949228690823) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dd85f1034ccbcebd
  have hBridge24 : q11EdgeS002G004082E0AtanShifted.hi = N3.frac (15794559140623863886938726304952489206712081884401677309254668305309562879403480480328582006850678697955921727111528099069429161368187105809543867986553) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a6ecbb01570de136
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (15794559140623863886938726304952489206712081884401677309254668305309562879403480480328582006850678697955921727111528099069429161368187105809543867986553 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7368328297125154856206740933226259244356823264688382527852956928242175556663361250341494753660522652495045044195727863544831705015541619099668014441129065667087806507 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082E0AtanShifted.hi) = N3.frac (7368328297125154856206740933226259244356823264688382527852956928242175556663361250341494753660522652495045044195727863544831705015541619099668014441129065667087806507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (15794559140391035387224859412410688776172786977736275971733403103149098781290116419754744180256799839520012334648774180386583684777525724731949228690823 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7368328297129595707437244278085524386395763141897359379073559452564595140054334659268020873714360913764331925636031189891826060268550973919315004370801396869463560149 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082E0AtanShifted.lo) = N3.frac (7368328297129595707437244278085524386395763141897359379073559452564595140054334659268020873714360913764331925636031189891826060268550973919315004370801396869463560149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G004082E0AtanPositive.lo = N3.frac (7368328297125154856206740933226259244356823264688382527852956928242175556663361250341494753660522652495045044195727863544831705015541619099668014441129065667087806507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d9f981f6b941d5df
  have hBridge46 : q11EdgeS002G004082E0AtanPositive.hi = N3.frac (7368328297129595707437244278085524386395763141897359379073559452564595140054334659268020873714360913764331925636031189891826060268550973919315004370801396869463560149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a91e79b414154d96
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7368328297125154856206740933226259244356823264688382527852956928242175556663361250341494753660522652495045044195727863544831705015541619099668014441129065667087806507 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7368328297125154856206740933226259244356823264688382527852956928242175556663361250341494753660522652495045044195727863544831705015541619099668014441129065667087806507 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082E0AtanShifted.hi) = q11EdgeS002G004082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7368328297129595707437244278085524386395763141897359379073559452564595140054334659268020873714360913764331925636031189891826060268550973919315004370801396869463560149 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7368328297129595707437244278085524386395763141897359379073559452564595140054334659268020873714360913764331925636031189891826060268550973919315004370801396869463560149 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082E0AtanShifted.lo) = q11EdgeS002G004082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G004082E0AtanValue_exact : atanI q11EdgeS002G004082E0AtanArgument = q11EdgeS002G004082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G004082E0AtanArgument q11EdgeS002G004082E0AtanMagnitude q11EdgeS002G004082E0AtanPositive q11EdgeS002G004082E0AtanValue
    q11EdgeS002G004082E0AtanMagnitude_exact q11EdgeS002G004082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082E0AtanArgument = N3.frac (481153465039305212761) (29724925930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt7 : (0 : Int) * 29724925930000000000 ≤ (481153465039305212761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481153465039305212761 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G004082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082E0AtanPositive.lo = N3.frac (7368328297125154856206740933226259244356823264688382527852956928242175556663361250341494753660522652495045044195727863544831705015541619099668014441129065667087806507) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d9f981f6b941d5df
  have hBridge10 : q11EdgeS002G004082E0AtanPositive.hi = N3.frac (7368328297129595707437244278085524386395763141897359379073559452564595140054334659268020873714360913764331925636031189891826060268550973919315004370801396869463560149) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a91e79b414154d96
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1659268895562 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7368328297125154856206740933226259244356823264688382527852956928242175556663361250341494753660522652495045044195727863544831705015541619099668014441129065667087806507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 47280133655084582914556925915802646618936996887141065420668368264404912200983173107902066420338422672395364812612240168017762908009395252679054125709442032894738432 rfl
  have hInt13 : (7368328297125154856206740933226259244356823264688382527852956928242175556663361250341494753660522652495045044195727863544831705015541619099668014441129065667087806507 : Int) * 1099511627776 < ((1659268895562 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4835329708323522016480722491307571528465979785624790375219981813899653073046806492111514197902404488469771444644462805954393836552877438484190424274290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS002G004082E0AtanPositive.lo) = N3.frac (1659268895562) 1099511627776 := root129_rdn_cert (1659268895562 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1659268895564 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7368328297129595707437244278085524386395763141897359379073559452564595140054334659268020873714360913764331925636031189891826060268550973919315004370801396869463560149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 47437856838263273542575467103060438973721619442863610018205771169293600889616553265789206920790398680862278326648543365538203752735364788514218358469607343075098623 rfl
  have hInt17 : (7368328297129595707437244278085524386395763141897359379073559452564595140054334659268020873714360913764331925636031189891826060268550973919315004370801396869463560149 : Int) * 1099511627776 ≤ (1659268895564 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4835171985140343325852703950120313736111195163069067830622444410994764384358173111953627057401952512461304531130426502756873395708151468948355260041530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS002G004082E0AtanPositive.hi) = N3.frac (1659268895564) 1099511627776 := root129_rup_cert (1659268895564 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G004082E0AtanValue.lo = N3.frac (829634447781) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G004082E0AtanValue.hi = N3.frac (414817223891) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1659268895562 : Int) * 549755813888 = (829634447781 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G004082E0AtanPositive.lo) = q11EdgeS002G004082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1659268895564 : Int) * 274877906944 = (414817223891 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G004082E0AtanPositive.hi) = q11EdgeS002G004082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G004082E0 : EV := ⟨⟨((-41091740745 : Rat) / 549755813888), ((-82183481183 : Rat) / 1099511627776)⟩, ⟨((60168725649 : Rat) / 68719476736), ((1925399221023 : Rat) / 2199023255552)⟩, ⟨((829634447781 : Rat) / 549755813888), ((414817223891 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G004082E0AtU_exact : edge q11EdgeS002G004082E0U q11EdgeS002G004082Y = q11EdgeS002G004082E0 := by
  refine q11Edge082_exact q11EdgeS002G004082E0U q11EdgeS002G004082Y q11EdgeS002G004082E0LogArgument q11EdgeS002G004082E0AtanArgument q11EdgeS002G004082E0LogValue q11EdgeS002G004082E0AtanValue q11EdgeS002G004082E0
    q11EdgeS002G004082E0LogArgument_exact q11EdgeS002G004082E0AtanArgument_exact q11EdgeS002G004082E0LogValue_exact q11EdgeS002G004082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082E0U = N3.frac (481153465039305212761) (200842443147102445000) := rfl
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
  have hInt18 : (0 : Int) * 200842443147102445000 ≤ (481153465039305212761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481153465039305212761 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G004082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40168488629420489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40168488629420488 rfl
  have hInt22 : (0 : Int) * 40168488629420489 ≤ (5944985186000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5944985186000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G004082E0LogValue.lo = N3.frac (60168725649) (34359738368) := rfl
  have hBridge25 : q11EdgeS002G004082E0LogValue.hi = N3.frac (1925399221023) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (60168725649 : Int) * (68719476736 : Int) = (60168725649 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082E0LogValue.lo) = N3.frac (60168725649) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1925399221023 : Int) * (2199023255552 : Int) = (1925399221023 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082E0LogValue.hi) = N3.frac (1925399221023) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G004082E0AtanValue.lo = N3.frac (829634447781) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G004082E0AtanValue.hi = N3.frac (414817223891) (274877906944) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((60168725649 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-8550751087 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082E0LogValue.lo) - (1 : Rat)) = N3.frac (-8550751087) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13801787599448709094986219520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (481153465039305212761 : Int) * (-8550751087 : Int) * (13801787599448709094986219520000 : Int) = (-4114223514198655545740887021207 : Int) * 200842443147102445000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS002G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082E0LogValue.lo) - (1 : Rat))) = N3.frac (-4114223514198655545740887021207) (13801787599448709094986219520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (172522344993108863687327744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5944985186000000 : Int) * (829634447781 : Int) * (172522344993108863687327744 : Int) = (38532535170729184158328125 : Int) * 40168488629420489 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G004082Y * q11EdgeS002G004082E0AtanValue.lo) = N3.frac (38532535170729184158328125) (172522344993108863687327744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13801787599448709094986219520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (172522344993108863687327744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13801787599448709094986219520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4114223514198655545740887021207 : Int) * 172522344993108863687327744 + (38532535170729184158328125 : Int) * 13801787599448709094986219520000) * (13801787599448709094986219520000 : Int) = (-1031620700540320813074637021207 : Int) * 13801787599448709094986219520000 * 172522344993108863687327744 := rfl
  have hBridge57 : ((q11EdgeS002G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082E0AtanValue.lo)) = N3.frac (-1031620700540320813074637021207) (13801787599448709094986219520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1925399221023 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-273624034529 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082E0LogValue.hi) - (1 : Rat)) = N3.frac (-273624034529) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441657203182358691039559024640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (481153465039305212761 : Int) * (-273624034529 : Int) * (441657203182358691039559024640000 : Int) = (-131655152331662843878685555424569 : Int) * 200842443147102445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082E0LogValue.hi) - (1 : Rat))) = N3.frac (-131655152331662843878685555424569) (441657203182358691039559024640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (86261172496554431843663872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5944985186000000 : Int) * (414817223891 : Int) * (86261172496554431843663872 : Int) = (19266267585387814677546875 : Int) * 40168488629420489 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G004082Y * q11EdgeS002G004082E0AtanValue.hi) = N3.frac (19266267585387814677546875) (86261172496554431843663872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441657203182358691039559024640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (86261172496554431843663872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441657203182358691039559024640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-131655152331662843878685555424569 : Int) * 86261172496554431843663872 + (19266267585387814677546875 : Int) * 441657203182358691039559024640000) * (441657203182358691039559024640000 : Int) = (-33011862294477232729645555424569 : Int) * 441657203182358691039559024640000 * 86261172496554431843663872 := rfl
  have hBridge77 : ((q11EdgeS002G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082E0AtanValue.hi)) = N3.frac (-33011862294477232729645555424569) (441657203182358691039559024640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13801787599448709094986219520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-82183481490 : Int) * 13801787599448709094986219520000 ≤ (-1031620700540320813074637021207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9698938207248649159336282554368 rfl
  have hInt80 : (-1031620700540320813074637021207 : Int) * 1099511627776 < ((-82183481490 : Int)+1) * 13801787599448709094986219520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4102849392200059935649936965631 rfl
  have hBridge81 : (rdn ((q11EdgeS002G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082E0AtanValue.lo))) = N3.frac (-82183481490) 1099511627776 := root129_rdn_cert (-82183481490 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441657203182358691039559024640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-82183481183 : Int)-1) * 441657203182358691039559024640000 < (-33011862294477232729645555424569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197619992243900124767344400531455 rfl
  have hInt84 : (-33011862294477232729645555424569 : Int) * 1099511627776 ≤ (-82183481183 : Int) * 441657203182358691039559024640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 244037210938458566272214624108544 rfl
  have hBridge85 : (rup ((q11EdgeS002G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082E0AtanValue.hi))) = N3.frac (-82183481183) 1099511627776 := root129_rup_cert (-82183481183 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G004082E0.g.lo = N3.frac (-41091740745) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-82183481490 : Int) * 549755813888 = (-41091740745 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082E0AtanValue.lo))) = q11EdgeS002G004082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G004082E0.g.hi = N3.frac (-82183481183) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-82183481183 : Int) * 1099511627776 = (-82183481183 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G004082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082E0AtanValue.hi))) = q11EdgeS002G004082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G004082E0.l.lo = N3.frac (60168725649) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (60168725649 : Int) * 68719476736 = (60168725649 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082E0LogValue.lo) = q11EdgeS002G004082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G004082E0.l.hi = N3.frac (1925399221023) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1925399221023 : Int) * 2199023255552 = (1925399221023 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082E0LogValue.hi) = q11EdgeS002G004082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G004082E0.a.lo = N3.frac (829634447781) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (829634447781 : Int) * 549755813888 = (829634447781 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G004082E0AtanValue.lo = q11EdgeS002G004082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G004082E0.a.hi = N3.frac (414817223891) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (414817223891 : Int) * 274877906944 = (414817223891 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G004082E0AtanValue.hi = q11EdgeS002G004082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G004082E0_exact : edge (q11EdgeS002G004082X) q11EdgeS002G004082Y = q11EdgeS002G004082E0 := by
  rw [q11EdgeS002G004082E0U_exact]
  exact q11EdgeS002G004082E0AtU_exact

end Li2Lean.P0.Q11Data
end
