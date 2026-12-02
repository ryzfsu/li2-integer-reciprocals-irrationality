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
def q11EdgeS002G004082E2U : Rat := ((79468578745100322761 : Rat) / 200842443147102445000)
def q11EdgeS002G004082E2LogArgument : Rat := ((7198826229310197154389898694546374663121 : Rat) / 40337686969297077871785399324978025000000)
def q11EdgeS002G004082E2AtanArgument : Rat := ((79468578745100322761 : Rat) / 29724925930000000000)
theorem q11EdgeS002G004082E2U_exact : q11EdgeS002G004082X - 2 = q11EdgeS002G004082E2U := by
  have hBridge1 : q11EdgeS002G004082X = N3.frac (481153465039305212761) (200842443147102445000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481153465039305212761 : Int) * 1 - (2 : Int) * 200842443147102445000) * (200842443147102445000 : Int) = (79468578745100322761 : Int) * 200842443147102445000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G004082X - (2 : Rat)) = N3.frac (79468578745100322761) (200842443147102445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G004082E2U = N3.frac (79468578745100322761) (200842443147102445000) := rfl
  have hInt9 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (79468578745100322761 : Int) * 200842443147102445000 = (79468578745100322761 : Int) * 200842443147102445000 := rfl
  have hBridge12 : (q11EdgeS002G004082X - (2 : Rat)) = q11EdgeS002G004082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G004082E2LogArgument_exact : q11EdgeS002G004082E2U ^ 2 + q11EdgeS002G004082Y ^ 2 = q11EdgeS002G004082E2LogArgument := by
  have hBridge1 : q11EdgeS002G004082E2U = N3.frac (79468578745100322761) (200842443147102445000) := rfl
  have hInt2 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79468578745100322761 : Int) * (79468578745100322761 : Int) * (40337686969297077871785399324978025000000 : Int) = (6315255007766210789489898694546374663121 : Int) * 200842443147102445000 * 200842443147102445000 := rfl
  have hBridge6 : (q11EdgeS002G004082E2U * q11EdgeS002G004082E2U) = N3.frac (6315255007766210789489898694546374663121) (40337686969297077871785399324978025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E2U ^ 2) = (q11EdgeS002G004082E2U * q11EdgeS002G004082E2U) := pow_two q11EdgeS002G004082E2U
  have hBridge8 : (q11EdgeS002G004082E2U ^ 2) = N3.frac (6315255007766210789489898694546374663121) (40337686969297077871785399324978025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((6315255007766210789489898694546374663121 : Int) * 1613507478771883114871415972999121 + (35342848861759454596000000000000 : Int) * 40337686969297077871785399324978025000000) * (40337686969297077871785399324978025000000 : Int) = (7198826229310197154389898694546374663121 : Int) * 40337686969297077871785399324978025000000 * 1613507478771883114871415972999121 := rfl
  have hBridge21 : ((q11EdgeS002G004082E2U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = N3.frac (7198826229310197154389898694546374663121) (40337686969297077871785399324978025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G004082E2LogArgument = N3.frac (7198826229310197154389898694546374663121) (40337686969297077871785399324978025000000) := rfl
  have hInt23 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7198826229310197154389898694546374663121 : Int) * 40337686969297077871785399324978025000000 = (7198826229310197154389898694546374663121 : Int) * 40337686969297077871785399324978025000000 := rfl
  have hBridge26 : ((q11EdgeS002G004082E2U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = q11EdgeS002G004082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G004082E2AtanArgument_exact : q11EdgeS002G004082E2U / q11EdgeS002G004082Y = q11EdgeS002G004082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G004082E2U = N3.frac (79468578745100322761) (200842443147102445000) := rfl
  have hBridge2 : q11EdgeS002G004082Y = N3.frac (5944985186000000) (40168488629420489) := rfl
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5944985186000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79468578745100322761 : Int) * 40168488629420489 * (29724925930000000000 : Int) = (79468578745100322761 : Int) * 200842443147102445000 * (5944985186000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G004082E2U / q11EdgeS002G004082Y) = N3.frac (79468578745100322761) (29724925930000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G004082E2AtanArgument = N3.frac (79468578745100322761) (29724925930000000000) := rfl
  have hInt10 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79468578745100322761 : Int) * 29724925930000000000 = (79468578745100322761 : Int) * 29724925930000000000 := rfl
  have hBridge13 : (q11EdgeS002G004082E2U / q11EdgeS002G004082Y) = q11EdgeS002G004082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G004082E2LogK : Int := -2
def q11EdgeS002G004082E2LogDown : Rat := ((196223277539 : Rat) / 274877906944)
def q11EdgeS002G004082E2LogUp : Rat := ((784893110157 : Rat) / 1099511627776)
def q11EdgeS002G004082E2LogY : Rat := ((-78654629405 : Rat) / 471101184483)
theorem q11EdgeS002G004082E2LogK_exact : logRed q11EdgeS002G004082E2LogArgument = q11EdgeS002G004082E2LogK := by
  have hBridge1 : q11EdgeS002G004082E2LogArgument = N3.frac (7198826229310197154389898694546374663121) (40337686969297077871785399324978025000000) := rfl
  have hInt2 : (40337686969297077871785399324978025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-14467496941966695386416397150685185696719 : Int) * 7198826229310197154389898694546374663121 + (2581927826887239295210940987741372129412 : Int) * 40337686969297077871785399324978025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G004082E2LogArgument.num = (7198826229310197154389898694546374663121 : Int) ∧ q11EdgeS002G004082E2LogArgument.den = (40337686969297077871785399324978025000000 : Nat) := N3.canonical hInt2 (-14467496941966695386416397150685185696719) (2581927826887239295210940987741372129412) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 7198826229310197154389898694546374663121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7198826229310197154389898694546374663121 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7198826229310197154389898694546374663121 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40337686969297077871785399324978025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40337686969297077871785399324978025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40337686969297077871785399324978025000000 = 134 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10084421742324269467946349831244506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7198826229310197154389898694546374663121 : Int) * 4 * (10084421742324269467946349831244506250000 : Int) = (7198826229310197154389898694546374663121 : Int) * 40337686969297077871785399324978025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G004082E2LogArgument / pow2z (-2 : Int)) = N3.frac (7198826229310197154389898694546374663121) (10084421742324269467946349831244506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (10084421742324269467946349831244506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10084421742324269467946349831244506249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (7198826229310197154389898694546374663121 : Int) * 3 ≤ (4 : Int) * 10084421742324269467946349831244506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18741208281366486408615703241338901010637 rfl
  have hBridge43 : (q11EdgeS002G004082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (10084421742324269467946349831244506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10084421742324269467946349831244506249999 rfl
  have hInt46 : (2 : Int) * 10084421742324269467946349831244506250000 ≤ (7198826229310197154389898694546374663121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1427635203282052527276996421150111489363 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G004082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (132 : Int) - 134 = -2 := rfl
  have he : (Nat.log2 q11EdgeS002G004082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G004082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7198826229310197154389898694546374663121 : Int) - (Nat.log2 40337686969297077871785399324978025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS002G004082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS002G004082E2LogDown_exact : rdn (q11EdgeS002G004082E2LogArgument / pow2z q11EdgeS002G004082E2LogK) = q11EdgeS002G004082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G004082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G004082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G004082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G004082E2LogArgument = N3.frac (7198826229310197154389898694546374663121) (40337686969297077871785399324978025000000) := rfl
  have hInt11 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10084421742324269467946349831244506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7198826229310197154389898694546374663121 : Int) * 4 * (10084421742324269467946349831244506250000 : Int) = (7198826229310197154389898694546374663121 : Int) * 40337686969297077871785399324978025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G004082E2LogArgument / pow2z q11EdgeS002G004082E2LogK) = N3.frac (7198826229310197154389898694546374663121) (10084421742324269467946349831244506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (10084421742324269467946349831244506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (784893110156 : Int) * 10084421742324269467946349831244506250000 ≤ (7198826229310197154389898694546374663121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7734831881678828619315565116653871448896 rfl
  have hInt19 : (7198826229310197154389898694546374663121 : Int) * 1099511627776 < ((784893110156 : Int)+1) * 10084421742324269467946349831244506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2349589860645440848630784714590634801103 rfl
  have hBridge20 : (rdn (q11EdgeS002G004082E2LogArgument / pow2z q11EdgeS002G004082E2LogK)) = N3.frac (784893110156) 1099511627776 := root129_rdn_cert (784893110156 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G004082E2LogDown = N3.frac (196223277539) (274877906944) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (784893110156 : Int) * 274877906944 = (196223277539 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G004082E2LogArgument / pow2z q11EdgeS002G004082E2LogK)) = q11EdgeS002G004082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G004082E2LogUp_exact : rup (q11EdgeS002G004082E2LogArgument / pow2z q11EdgeS002G004082E2LogK) = q11EdgeS002G004082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS002G004082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G004082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G004082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G004082E2LogArgument = N3.frac (7198826229310197154389898694546374663121) (40337686969297077871785399324978025000000) := rfl
  have hInt18 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10084421742324269467946349831244506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7198826229310197154389898694546374663121 : Int) * 4 * (10084421742324269467946349831244506250000 : Int) = (7198826229310197154389898694546374663121 : Int) * 40337686969297077871785399324978025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G004082E2LogArgument / pow2z q11EdgeS002G004082E2LogK) = N3.frac (7198826229310197154389898694546374663121) (10084421742324269467946349831244506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (10084421742324269467946349831244506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((784893110157 : Int)-1) * 10084421742324269467946349831244506250000 < (7198826229310197154389898694546374663121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7734831881678828619315565116653871448895 rfl
  have hInt26 : (7198826229310197154389898694546374663121 : Int) * 1099511627776 ≤ (784893110157 : Int) * 10084421742324269467946349831244506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2349589860645440848630784714590634801104 rfl
  have hBridge27 : (rup (q11EdgeS002G004082E2LogArgument / pow2z q11EdgeS002G004082E2LogK)) = N3.frac (784893110157) 1099511627776 := root129_rup_cert (784893110157 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G004082E2LogUp = N3.frac (784893110157) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (784893110157 : Int) * 1099511627776 = (784893110157 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G004082E2LogArgument / pow2z q11EdgeS002G004082E2LogK)) = q11EdgeS002G004082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G004082E2LogY_exact : logCoordinate q11EdgeS002G004082E2LogDown = q11EdgeS002G004082E2LogY := by
  have hBridge1 : q11EdgeS002G004082E2LogDown = N3.frac (196223277539) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((196223277539 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-78654629405 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G004082E2LogDown - (1 : Rat)) = N3.frac (-78654629405) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((196223277539 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (471101184483 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G004082E2LogDown + (1 : Rat)) = N3.frac (471101184483) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-78654629405 : Int) * 274877906944 * (471101184483 : Int) = (-78654629405 : Int) * 274877906944 * (471101184483 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G004082E2LogDown - (1 : Rat)) / (q11EdgeS002G004082E2LogDown + (1 : Rat))) = N3.frac (-78654629405) (471101184483) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G004082E2LogDown = ((q11EdgeS002G004082E2LogDown - (1 : Rat)) / (q11EdgeS002G004082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G004082E2LogDown = N3.frac (-78654629405) (471101184483) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G004082E2LogY = N3.frac (-78654629405) (471101184483) := rfl
  have hInt23 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-78654629405 : Int) * 471101184483 = (-78654629405 : Int) * 471101184483 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G004082E2LogDown = q11EdgeS002G004082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G004082E2LogH0 : Rat := ((1268246609900085297487758871466498622071712134291364258761514105119645770994346902452521950072623098617230941746936956 : Rat) / 1256373441008414969941670823781406892272281932529708434085032202696968618364615367624581076414352668898278184429099381)
def q11EdgeS002G004082E2LogH1 : Rat := ((1919190420627007048216413492781469256512437730542288571528434200631317979349318882207469903823 : Rat) / 5660963500350627438011989305632291995556444000741488228357585682319893552348235997463004622029)
def q11EdgeS002G004082E2LogH2 : Rat := ((26026285565799841407057403567586246902479872988045684571531575871197536 : Rat) / 127535757706642679435523762360760343821931159643629368806516918215533305)
def q11EdgeS002G004082E2LogH3 : Rat := ((16782664440760146174218824200547711700095545607 : Rat) / 114930043218261533994161464922582719447070175549)
def q11EdgeS002G004082E2LogH4 : Rat := ((8407335160860884227732 : Rat) / 73978775340428533325763)
def q11EdgeS002G004082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082E2LogP1 : Rat := ((6186550726837890654025 : Rat) / 221936326021285599977289)
def q11EdgeS002G004082E2LogP2 : Rat := ((38273409895738433144636017892402442248700625 : Rat) / 49255732807826371711783484966821165477315789521)
def q11EdgeS002G004082E2LogP3 : Rat := ((236780391809045120326357602305879129430308608564674808387676265625 : Rat) / 10931636374855086808759179630922315184736956540882517326272878704188569)
def q11EdgeS002G004082E2LogP4 : Rat := ((1464853905047208619874961550262042395087427600580797659472532582266704215704500875390625 : Rat) / 2426127214435983187719423988128125140952761714603494955010393863851382951006386856055573409441)
def q11EdgeS002G004082E2LogP5 : Rat := ((9062392990981130948111982287003373016641694668397653941174378244632363253172511404393375541960985808603515625 : Rat) / 538445760432177844260716067334888668116692256798446471750728086870129407870549443267677604177579715242119221898185449)
def q11EdgeS002G004082E2LogP6 : Rat := ((56064953945244921509588008083507574877949957706940782001257176781475171150977864523975209285488316909122905866200636928945556640625 : Rat) / 119500673832054863999850033170094509522710402375317740607730193799913139873297267983435660271124723578392205280342664614492620544704710267761)
theorem q11EdgeS002G004082E2LogH6_exact : hsum (q11EdgeS002G004082E2LogY ^ 2) 6 0 = q11EdgeS002G004082E2LogH6 := by
  have hBridge1 : q11EdgeS002G004082E2LogY = N3.frac (-78654629405) (471101184483) := rfl
  have hInt2 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78654629405 : Int) * (-78654629405 : Int) * (221936326021285599977289 : Int) = (6186550726837890654025 : Int) * 471101184483 * 471101184483 := rfl
  have hBridge6 : (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogY) = N3.frac (6186550726837890654025) (221936326021285599977289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E2LogY ^ 2) = (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogY) := pow_two q11EdgeS002G004082E2LogY
  have hBridge8 : (q11EdgeS002G004082E2LogY ^ 2) = N3.frac (6186550726837890654025) (221936326021285599977289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G004082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G004082E2LogH5_exact : hsum (q11EdgeS002G004082E2LogY ^ 2) 5 1 = q11EdgeS002G004082E2LogH5 := by
  have hBridge1 : q11EdgeS002G004082E2LogY = N3.frac (-78654629405) (471101184483) := rfl
  have hInt2 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78654629405 : Int) * (-78654629405 : Int) * (221936326021285599977289 : Int) = (6186550726837890654025 : Int) * 471101184483 * 471101184483 := rfl
  have hBridge6 : (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogY) = N3.frac (6186550726837890654025) (221936326021285599977289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E2LogY ^ 2) = (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogY) := pow_two q11EdgeS002G004082E2LogY
  have hBridge8 : (q11EdgeS002G004082E2LogY ^ 2) = N3.frac (6186550726837890654025) (221936326021285599977289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6186550726837890654025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 221936326021285599977289 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G004082E2LogY ^ 2) * q11EdgeS002G004082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082E2LogY ^ 2) * q11EdgeS002G004082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082E2LogY ^ 2) * q11EdgeS002G004082E2LogH6)) = q11EdgeS002G004082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082E2LogY ^ 2) 5 0 q11EdgeS002G004082E2LogH6 q11EdgeS002G004082E2LogH5 q11EdgeS002G004082E2LogH6_exact hBridge32
theorem q11EdgeS002G004082E2LogH4_exact : hsum (q11EdgeS002G004082E2LogY ^ 2) 4 2 = q11EdgeS002G004082E2LogH4 := by
  have hBridge1 : q11EdgeS002G004082E2LogY = N3.frac (-78654629405) (471101184483) := rfl
  have hInt2 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78654629405 : Int) * (-78654629405 : Int) * (221936326021285599977289 : Int) = (6186550726837890654025 : Int) * 471101184483 * 471101184483 := rfl
  have hBridge6 : (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogY) = N3.frac (6186550726837890654025) (221936326021285599977289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E2LogY ^ 2) = (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogY) := pow_two q11EdgeS002G004082E2LogY
  have hBridge8 : (q11EdgeS002G004082E2LogY ^ 2) = N3.frac (6186550726837890654025) (221936326021285599977289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082E2LogH4 = N3.frac (8407335160860884227732) (73978775340428533325763) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6186550726837890654025 : Int) * (1 : Int) * (221936326021285599977289 : Int) = (562413702439808241275 : Int) * 221936326021285599977289 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G004082E2LogY ^ 2) * q11EdgeS002G004082E2LogH5) = N3.frac (562413702439808241275) (221936326021285599977289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (73978775340428533325763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 221936326021285599977289 + (562413702439808241275 : Int) * 9) * (73978775340428533325763 : Int) = (8407335160860884227732 : Int) * 9 * 221936326021285599977289 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082E2LogY ^ 2) * q11EdgeS002G004082E2LogH5)) = N3.frac (8407335160860884227732) (73978775340428533325763) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (73978775340428533325763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (73978775340428533325763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8407335160860884227732 : Int) * 73978775340428533325763 = (8407335160860884227732 : Int) * 73978775340428533325763 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082E2LogY ^ 2) * q11EdgeS002G004082E2LogH5)) = q11EdgeS002G004082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082E2LogY ^ 2) 4 1 q11EdgeS002G004082E2LogH5 q11EdgeS002G004082E2LogH4 q11EdgeS002G004082E2LogH5_exact hBridge32
theorem q11EdgeS002G004082E2LogH3_exact : hsum (q11EdgeS002G004082E2LogY ^ 2) 3 3 = q11EdgeS002G004082E2LogH3 := by
  have hBridge1 : q11EdgeS002G004082E2LogY = N3.frac (-78654629405) (471101184483) := rfl
  have hInt2 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78654629405 : Int) * (-78654629405 : Int) * (221936326021285599977289 : Int) = (6186550726837890654025 : Int) * 471101184483 * 471101184483 := rfl
  have hBridge6 : (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogY) = N3.frac (6186550726837890654025) (221936326021285599977289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E2LogY ^ 2) = (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogY) := pow_two q11EdgeS002G004082E2LogY
  have hBridge8 : (q11EdgeS002G004082E2LogY ^ 2) = N3.frac (6186550726837890654025) (221936326021285599977289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082E2LogH3 = N3.frac (16782664440760146174218824200547711700095545607) (114930043218261533994161464922582719447070175549) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082E2LogH4 = N3.frac (8407335160860884227732) (73978775340428533325763) := rfl
  have hInt19 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (73978775340428533325763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16418577602608790570594494988940388492438596507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6186550726837890654025 : Int) * (8407335160860884227732 : Int) * (16418577602608790570594494988940388492438596507 : Int) = (52012405450193657660618458801046172522421300 : Int) * 221936326021285599977289 * 73978775340428533325763 := rfl
  have hBridge23 : ((q11EdgeS002G004082E2LogY ^ 2) * q11EdgeS002G004082E2LogH4) = N3.frac (52012405450193657660618458801046172522421300) (16418577602608790570594494988940388492438596507) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16418577602608790570594494988940388492438596507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (114930043218261533994161464922582719447070175549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16418577602608790570594494988940388492438596507 + (52012405450193657660618458801046172522421300 : Int) * 7) * (114930043218261533994161464922582719447070175549 : Int) = (16782664440760146174218824200547711700095545607 : Int) * 7 * 16418577602608790570594494988940388492438596507 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082E2LogY ^ 2) * q11EdgeS002G004082E2LogH4)) = N3.frac (16782664440760146174218824200547711700095545607) (114930043218261533994161464922582719447070175549) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114930043218261533994161464922582719447070175549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114930043218261533994161464922582719447070175549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16782664440760146174218824200547711700095545607 : Int) * 114930043218261533994161464922582719447070175549 = (16782664440760146174218824200547711700095545607 : Int) * 114930043218261533994161464922582719447070175549 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082E2LogY ^ 2) * q11EdgeS002G004082E2LogH4)) = q11EdgeS002G004082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082E2LogY ^ 2) 3 2 q11EdgeS002G004082E2LogH4 q11EdgeS002G004082E2LogH3 q11EdgeS002G004082E2LogH4_exact hBridge32
theorem q11EdgeS002G004082E2LogH2_exact : hsum (q11EdgeS002G004082E2LogY ^ 2) 2 4 = q11EdgeS002G004082E2LogH2 := by
  have hBridge1 : q11EdgeS002G004082E2LogY = N3.frac (-78654629405) (471101184483) := rfl
  have hInt2 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78654629405 : Int) * (-78654629405 : Int) * (221936326021285599977289 : Int) = (6186550726837890654025 : Int) * 471101184483 * 471101184483 := rfl
  have hBridge6 : (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogY) = N3.frac (6186550726837890654025) (221936326021285599977289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E2LogY ^ 2) = (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogY) := pow_two q11EdgeS002G004082E2LogY
  have hBridge8 : (q11EdgeS002G004082E2LogY ^ 2) = N3.frac (6186550726837890654025) (221936326021285599977289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082E2LogH2 = N3.frac (26026285565799841407057403567586246902479872988045684571531575871197536) (127535757706642679435523762360760343821931159643629368806516918215533305) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082E2LogH3 = N3.frac (16782664440760146174218824200547711700095545607) (114930043218261533994161464922582719447070175549) := rfl
  have hInt19 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (114930043218261533994161464922582719447070175549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25507151541328535887104752472152068764386231928725873761303383643106661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6186550726837890654025 : Int) * (16782664440760146174218824200547711700095545607 : Int) * (25507151541328535887104752472152068764386231928725873761303383643106661 : Int) = (103826804894261103990530219086835627618728211863962162045638445618175 : Int) * 221936326021285599977289 * 114930043218261533994161464922582719447070175549 := rfl
  have hBridge23 : ((q11EdgeS002G004082E2LogY ^ 2) * q11EdgeS002G004082E2LogH3) = N3.frac (103826804894261103990530219086835627618728211863962162045638445618175) (25507151541328535887104752472152068764386231928725873761303383643106661) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25507151541328535887104752472152068764386231928725873761303383643106661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (127535757706642679435523762360760343821931159643629368806516918215533305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25507151541328535887104752472152068764386231928725873761303383643106661 + (103826804894261103990530219086835627618728211863962162045638445618175 : Int) * 5) * (127535757706642679435523762360760343821931159643629368806516918215533305 : Int) = (26026285565799841407057403567586246902479872988045684571531575871197536 : Int) * 5 * 25507151541328535887104752472152068764386231928725873761303383643106661 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082E2LogY ^ 2) * q11EdgeS002G004082E2LogH3)) = N3.frac (26026285565799841407057403567586246902479872988045684571531575871197536) (127535757706642679435523762360760343821931159643629368806516918215533305) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (127535757706642679435523762360760343821931159643629368806516918215533305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (127535757706642679435523762360760343821931159643629368806516918215533305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26026285565799841407057403567586246902479872988045684571531575871197536 : Int) * 127535757706642679435523762360760343821931159643629368806516918215533305 = (26026285565799841407057403567586246902479872988045684571531575871197536 : Int) * 127535757706642679435523762360760343821931159643629368806516918215533305 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082E2LogY ^ 2) * q11EdgeS002G004082E2LogH3)) = q11EdgeS002G004082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082E2LogY ^ 2) 2 3 q11EdgeS002G004082E2LogH3 q11EdgeS002G004082E2LogH2 q11EdgeS002G004082E2LogH3_exact hBridge32
theorem q11EdgeS002G004082E2LogH1_exact : hsum (q11EdgeS002G004082E2LogY ^ 2) 1 5 = q11EdgeS002G004082E2LogH1 := by
  have hBridge1 : q11EdgeS002G004082E2LogY = N3.frac (-78654629405) (471101184483) := rfl
  have hInt2 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78654629405 : Int) * (-78654629405 : Int) * (221936326021285599977289 : Int) = (6186550726837890654025 : Int) * 471101184483 * 471101184483 := rfl
  have hBridge6 : (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogY) = N3.frac (6186550726837890654025) (221936326021285599977289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E2LogY ^ 2) = (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogY) := pow_two q11EdgeS002G004082E2LogY
  have hBridge8 : (q11EdgeS002G004082E2LogY ^ 2) = N3.frac (6186550726837890654025) (221936326021285599977289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082E2LogH1 = N3.frac (1919190420627007048216413492781469256512437730542288571528434200631317979349318882207469903823) (5660963500350627438011989305632291995556444000741488228357585682319893552348235997463004622029) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082E2LogH2 = N3.frac (26026285565799841407057403567586246902479872988045684571531575871197536) (127535757706642679435523762360760343821931159643629368806516918215533305) := rfl
  have hInt19 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (127535757706642679435523762360760343821931159643629368806516918215533305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5660963500350627438011989305632291995556444000741488228357585682319893552348235997463004622029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6186550726837890654025 : Int) * (26026285565799841407057403567586246902479872988045684571531575871197536 : Int) * (5660963500350627438011989305632291995556444000741488228357585682319893552348235997463004622029 : Int) = (32202587176797902212417057570705257993623063628459162075905639858020128566573549719801696480 : Int) * 221936326021285599977289 * 127535757706642679435523762360760343821931159643629368806516918215533305 := rfl
  have hBridge23 : ((q11EdgeS002G004082E2LogY ^ 2) * q11EdgeS002G004082E2LogH2) = N3.frac (32202587176797902212417057570705257993623063628459162075905639858020128566573549719801696480) (5660963500350627438011989305632291995556444000741488228357585682319893552348235997463004622029) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5660963500350627438011989305632291995556444000741488228357585682319893552348235997463004622029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5660963500350627438011989305632291995556444000741488228357585682319893552348235997463004622029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5660963500350627438011989305632291995556444000741488228357585682319893552348235997463004622029 + (32202587176797902212417057570705257993623063628459162075905639858020128566573549719801696480 : Int) * 3) * (5660963500350627438011989305632291995556444000741488228357585682319893552348235997463004622029 : Int) = (1919190420627007048216413492781469256512437730542288571528434200631317979349318882207469903823 : Int) * 3 * 5660963500350627438011989305632291995556444000741488228357585682319893552348235997463004622029 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082E2LogY ^ 2) * q11EdgeS002G004082E2LogH2)) = N3.frac (1919190420627007048216413492781469256512437730542288571528434200631317979349318882207469903823) (5660963500350627438011989305632291995556444000741488228357585682319893552348235997463004622029) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5660963500350627438011989305632291995556444000741488228357585682319893552348235997463004622029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5660963500350627438011989305632291995556444000741488228357585682319893552348235997463004622029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1919190420627007048216413492781469256512437730542288571528434200631317979349318882207469903823 : Int) * 5660963500350627438011989305632291995556444000741488228357585682319893552348235997463004622029 = (1919190420627007048216413492781469256512437730542288571528434200631317979349318882207469903823 : Int) * 5660963500350627438011989305632291995556444000741488228357585682319893552348235997463004622029 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082E2LogY ^ 2) * q11EdgeS002G004082E2LogH2)) = q11EdgeS002G004082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082E2LogY ^ 2) 1 4 q11EdgeS002G004082E2LogH2 q11EdgeS002G004082E2LogH1 q11EdgeS002G004082E2LogH2_exact hBridge32
theorem q11EdgeS002G004082E2LogH0_exact : hsum (q11EdgeS002G004082E2LogY ^ 2) 0 6 = q11EdgeS002G004082E2LogH0 := by
  have hBridge1 : q11EdgeS002G004082E2LogY = N3.frac (-78654629405) (471101184483) := rfl
  have hInt2 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78654629405 : Int) * (-78654629405 : Int) * (221936326021285599977289 : Int) = (6186550726837890654025 : Int) * 471101184483 * 471101184483 := rfl
  have hBridge6 : (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogY) = N3.frac (6186550726837890654025) (221936326021285599977289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E2LogY ^ 2) = (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogY) := pow_two q11EdgeS002G004082E2LogY
  have hBridge8 : (q11EdgeS002G004082E2LogY ^ 2) = N3.frac (6186550726837890654025) (221936326021285599977289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082E2LogH0 = N3.frac (1268246609900085297487758871466498622071712134291364258761514105119645770994346902452521950072623098617230941746936956) (1256373441008414969941670823781406892272281932529708434085032202696968618364615367624581076414352668898278184429099381) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082E2LogH1 = N3.frac (1919190420627007048216413492781469256512437730542288571528434200631317979349318882207469903823) (5660963500350627438011989305632291995556444000741488228357585682319893552348235997463004622029) := rfl
  have hInt19 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5660963500350627438011989305632291995556444000741488228357585682319893552348235997463004622029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1256373441008414969941670823781406892272281932529708434085032202696968618364615367624581076414352668898278184429099381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6186550726837890654025 : Int) * (1919190420627007048216413492781469256512437730542288571528434200631317979349318882207469903823 : Int) * (1256373441008414969941670823781406892272281932529708434085032202696968618364615367624581076414352668898278184429099381 : Int) = (11873168891670327546088047685091729799430201761655824676481902422677152629731534827940873658270429718952757317837575 : Int) * 221936326021285599977289 * 5660963500350627438011989305632291995556444000741488228357585682319893552348235997463004622029 := rfl
  have hBridge23 : ((q11EdgeS002G004082E2LogY ^ 2) * q11EdgeS002G004082E2LogH1) = N3.frac (11873168891670327546088047685091729799430201761655824676481902422677152629731534827940873658270429718952757317837575) (1256373441008414969941670823781406892272281932529708434085032202696968618364615367624581076414352668898278184429099381) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1256373441008414969941670823781406892272281932529708434085032202696968618364615367624581076414352668898278184429099381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1256373441008414969941670823781406892272281932529708434085032202696968618364615367624581076414352668898278184429099381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1256373441008414969941670823781406892272281932529708434085032202696968618364615367624581076414352668898278184429099381 + (11873168891670327546088047685091729799430201761655824676481902422677152629731534827940873658270429718952757317837575 : Int) * 1) * (1256373441008414969941670823781406892272281932529708434085032202696968618364615367624581076414352668898278184429099381 : Int) = (1268246609900085297487758871466498622071712134291364258761514105119645770994346902452521950072623098617230941746936956 : Int) * 1 * 1256373441008414969941670823781406892272281932529708434085032202696968618364615367624581076414352668898278184429099381 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082E2LogY ^ 2) * q11EdgeS002G004082E2LogH1)) = N3.frac (1268246609900085297487758871466498622071712134291364258761514105119645770994346902452521950072623098617230941746936956) (1256373441008414969941670823781406892272281932529708434085032202696968618364615367624581076414352668898278184429099381) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1256373441008414969941670823781406892272281932529708434085032202696968618364615367624581076414352668898278184429099381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1256373441008414969941670823781406892272281932529708434085032202696968618364615367624581076414352668898278184429099381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1268246609900085297487758871466498622071712134291364258761514105119645770994346902452521950072623098617230941746936956 : Int) * 1256373441008414969941670823781406892272281932529708434085032202696968618364615367624581076414352668898278184429099381 = (1268246609900085297487758871466498622071712134291364258761514105119645770994346902452521950072623098617230941746936956 : Int) * 1256373441008414969941670823781406892272281932529708434085032202696968618364615367624581076414352668898278184429099381 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082E2LogY ^ 2) * q11EdgeS002G004082E2LogH1)) = q11EdgeS002G004082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082E2LogY ^ 2) 0 5 q11EdgeS002G004082E2LogH1 q11EdgeS002G004082E2LogH0 q11EdgeS002G004082E2LogH1_exact hBridge32
theorem q11EdgeS002G004082E2LogP0_exact : (q11EdgeS002G004082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G004082E2LogP0 := by
  have hBridge1 : q11EdgeS002G004082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G004082E2LogP1_exact : (q11EdgeS002G004082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G004082E2LogP1 := by
  have hBridge1 : q11EdgeS002G004082E2LogP1 = N3.frac (6186550726837890654025) (221936326021285599977289) := rfl
  have hBridge2 : q11EdgeS002G004082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082E2LogY = N3.frac (-78654629405) (471101184483) := rfl
  have hInt4 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78654629405 : Int) * (-78654629405 : Int) * (221936326021285599977289 : Int) = (6186550726837890654025 : Int) * 471101184483 * 471101184483 := rfl
  have hBridge8 : (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogY) = N3.frac (6186550726837890654025) (221936326021285599977289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082E2LogY ^ 2) = (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogY) := pow_two q11EdgeS002G004082E2LogY
  have hBridge10 : (q11EdgeS002G004082E2LogY ^ 2) = N3.frac (6186550726837890654025) (221936326021285599977289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6186550726837890654025 : Int) * (221936326021285599977289 : Int) = (6186550726837890654025 : Int) * 1 * 221936326021285599977289 := rfl
  have hBridge15 : (q11EdgeS002G004082E2LogP0 * (q11EdgeS002G004082E2LogY ^ 2)) = N3.frac (6186550726837890654025) (221936326021285599977289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6186550726837890654025 : Int) * 221936326021285599977289 = (6186550726837890654025 : Int) * 221936326021285599977289 := rfl
  have hBridge19 : (q11EdgeS002G004082E2LogP0 * (q11EdgeS002G004082E2LogY ^ 2)) = q11EdgeS002G004082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082E2LogY ^ 2) 0 q11EdgeS002G004082E2LogP0 q11EdgeS002G004082E2LogP1 q11EdgeS002G004082E2LogP0_exact hBridge19
theorem q11EdgeS002G004082E2LogP2_exact : (q11EdgeS002G004082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G004082E2LogP2 := by
  have hBridge1 : q11EdgeS002G004082E2LogP2 = N3.frac (38273409895738433144636017892402442248700625) (49255732807826371711783484966821165477315789521) := rfl
  have hBridge2 : q11EdgeS002G004082E2LogP1 = N3.frac (6186550726837890654025) (221936326021285599977289) := rfl
  have hBridge3 : q11EdgeS002G004082E2LogY = N3.frac (-78654629405) (471101184483) := rfl
  have hInt4 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78654629405 : Int) * (-78654629405 : Int) * (221936326021285599977289 : Int) = (6186550726837890654025 : Int) * 471101184483 * 471101184483 := rfl
  have hBridge8 : (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogY) = N3.frac (6186550726837890654025) (221936326021285599977289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082E2LogY ^ 2) = (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogY) := pow_two q11EdgeS002G004082E2LogY
  have hBridge10 : (q11EdgeS002G004082E2LogY ^ 2) = N3.frac (6186550726837890654025) (221936326021285599977289) := hBridge9.trans hBridge8
  have hInt11 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49255732807826371711783484966821165477315789521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6186550726837890654025 : Int) * (6186550726837890654025 : Int) * (49255732807826371711783484966821165477315789521 : Int) = (38273409895738433144636017892402442248700625 : Int) * 221936326021285599977289 * 221936326021285599977289 := rfl
  have hBridge15 : (q11EdgeS002G004082E2LogP1 * (q11EdgeS002G004082E2LogY ^ 2)) = N3.frac (38273409895738433144636017892402442248700625) (49255732807826371711783484966821165477315789521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49255732807826371711783484966821165477315789521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49255732807826371711783484966821165477315789521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38273409895738433144636017892402442248700625 : Int) * 49255732807826371711783484966821165477315789521 = (38273409895738433144636017892402442248700625 : Int) * 49255732807826371711783484966821165477315789521 := rfl
  have hBridge19 : (q11EdgeS002G004082E2LogP1 * (q11EdgeS002G004082E2LogY ^ 2)) = q11EdgeS002G004082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082E2LogY ^ 2) 1 q11EdgeS002G004082E2LogP1 q11EdgeS002G004082E2LogP2 q11EdgeS002G004082E2LogP1_exact hBridge19
theorem q11EdgeS002G004082E2LogP3_exact : (q11EdgeS002G004082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G004082E2LogP3 := by
  have hBridge1 : q11EdgeS002G004082E2LogP3 = N3.frac (236780391809045120326357602305879129430308608564674808387676265625) (10931636374855086808759179630922315184736956540882517326272878704188569) := rfl
  have hBridge2 : q11EdgeS002G004082E2LogP2 = N3.frac (38273409895738433144636017892402442248700625) (49255732807826371711783484966821165477315789521) := rfl
  have hBridge3 : q11EdgeS002G004082E2LogY = N3.frac (-78654629405) (471101184483) := rfl
  have hInt4 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78654629405 : Int) * (-78654629405 : Int) * (221936326021285599977289 : Int) = (6186550726837890654025 : Int) * 471101184483 * 471101184483 := rfl
  have hBridge8 : (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogY) = N3.frac (6186550726837890654025) (221936326021285599977289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082E2LogY ^ 2) = (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogY) := pow_two q11EdgeS002G004082E2LogY
  have hBridge10 : (q11EdgeS002G004082E2LogY ^ 2) = N3.frac (6186550726837890654025) (221936326021285599977289) := hBridge9.trans hBridge8
  have hInt11 : (49255732807826371711783484966821165477315789521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10931636374855086808759179630922315184736956540882517326272878704188569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38273409895738433144636017892402442248700625 : Int) * (6186550726837890654025 : Int) * (10931636374855086808759179630922315184736956540882517326272878704188569 : Int) = (236780391809045120326357602305879129430308608564674808387676265625 : Int) * 49255732807826371711783484966821165477315789521 * 221936326021285599977289 := rfl
  have hBridge15 : (q11EdgeS002G004082E2LogP2 * (q11EdgeS002G004082E2LogY ^ 2)) = N3.frac (236780391809045120326357602305879129430308608564674808387676265625) (10931636374855086808759179630922315184736956540882517326272878704188569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10931636374855086808759179630922315184736956540882517326272878704188569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10931636374855086808759179630922315184736956540882517326272878704188569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (236780391809045120326357602305879129430308608564674808387676265625 : Int) * 10931636374855086808759179630922315184736956540882517326272878704188569 = (236780391809045120326357602305879129430308608564674808387676265625 : Int) * 10931636374855086808759179630922315184736956540882517326272878704188569 := rfl
  have hBridge19 : (q11EdgeS002G004082E2LogP2 * (q11EdgeS002G004082E2LogY ^ 2)) = q11EdgeS002G004082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082E2LogY ^ 2) 2 q11EdgeS002G004082E2LogP2 q11EdgeS002G004082E2LogP3 q11EdgeS002G004082E2LogP2_exact hBridge19
theorem q11EdgeS002G004082E2LogP4_exact : (q11EdgeS002G004082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G004082E2LogP4 := by
  have hBridge1 : q11EdgeS002G004082E2LogP4 = N3.frac (1464853905047208619874961550262042395087427600580797659472532582266704215704500875390625) (2426127214435983187719423988128125140952761714603494955010393863851382951006386856055573409441) := rfl
  have hBridge2 : q11EdgeS002G004082E2LogP3 = N3.frac (236780391809045120326357602305879129430308608564674808387676265625) (10931636374855086808759179630922315184736956540882517326272878704188569) := rfl
  have hBridge3 : q11EdgeS002G004082E2LogY = N3.frac (-78654629405) (471101184483) := rfl
  have hInt4 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78654629405 : Int) * (-78654629405 : Int) * (221936326021285599977289 : Int) = (6186550726837890654025 : Int) * 471101184483 * 471101184483 := rfl
  have hBridge8 : (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogY) = N3.frac (6186550726837890654025) (221936326021285599977289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082E2LogY ^ 2) = (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogY) := pow_two q11EdgeS002G004082E2LogY
  have hBridge10 : (q11EdgeS002G004082E2LogY ^ 2) = N3.frac (6186550726837890654025) (221936326021285599977289) := hBridge9.trans hBridge8
  have hInt11 : (10931636374855086808759179630922315184736956540882517326272878704188569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2426127214435983187719423988128125140952761714603494955010393863851382951006386856055573409441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (236780391809045120326357602305879129430308608564674808387676265625 : Int) * (6186550726837890654025 : Int) * (2426127214435983187719423988128125140952761714603494955010393863851382951006386856055573409441 : Int) = (1464853905047208619874961550262042395087427600580797659472532582266704215704500875390625 : Int) * 10931636374855086808759179630922315184736956540882517326272878704188569 * 221936326021285599977289 := rfl
  have hBridge15 : (q11EdgeS002G004082E2LogP3 * (q11EdgeS002G004082E2LogY ^ 2)) = N3.frac (1464853905047208619874961550262042395087427600580797659472532582266704215704500875390625) (2426127214435983187719423988128125140952761714603494955010393863851382951006386856055573409441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2426127214435983187719423988128125140952761714603494955010393863851382951006386856055573409441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2426127214435983187719423988128125140952761714603494955010393863851382951006386856055573409441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1464853905047208619874961550262042395087427600580797659472532582266704215704500875390625 : Int) * 2426127214435983187719423988128125140952761714603494955010393863851382951006386856055573409441 = (1464853905047208619874961550262042395087427600580797659472532582266704215704500875390625 : Int) * 2426127214435983187719423988128125140952761714603494955010393863851382951006386856055573409441 := rfl
  have hBridge19 : (q11EdgeS002G004082E2LogP3 * (q11EdgeS002G004082E2LogY ^ 2)) = q11EdgeS002G004082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082E2LogY ^ 2) 3 q11EdgeS002G004082E2LogP3 q11EdgeS002G004082E2LogP4 q11EdgeS002G004082E2LogP3_exact hBridge19
theorem q11EdgeS002G004082E2LogP5_exact : (q11EdgeS002G004082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G004082E2LogP5 := by
  have hBridge1 : q11EdgeS002G004082E2LogP5 = N3.frac (9062392990981130948111982287003373016641694668397653941174378244632363253172511404393375541960985808603515625) (538445760432177844260716067334888668116692256798446471750728086870129407870549443267677604177579715242119221898185449) := rfl
  have hBridge2 : q11EdgeS002G004082E2LogP4 = N3.frac (1464853905047208619874961550262042395087427600580797659472532582266704215704500875390625) (2426127214435983187719423988128125140952761714603494955010393863851382951006386856055573409441) := rfl
  have hBridge3 : q11EdgeS002G004082E2LogY = N3.frac (-78654629405) (471101184483) := rfl
  have hInt4 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78654629405 : Int) * (-78654629405 : Int) * (221936326021285599977289 : Int) = (6186550726837890654025 : Int) * 471101184483 * 471101184483 := rfl
  have hBridge8 : (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogY) = N3.frac (6186550726837890654025) (221936326021285599977289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082E2LogY ^ 2) = (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogY) := pow_two q11EdgeS002G004082E2LogY
  have hBridge10 : (q11EdgeS002G004082E2LogY ^ 2) = N3.frac (6186550726837890654025) (221936326021285599977289) := hBridge9.trans hBridge8
  have hInt11 : (2426127214435983187719423988128125140952761714603494955010393863851382951006386856055573409441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (538445760432177844260716067334888668116692256798446471750728086870129407870549443267677604177579715242119221898185449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1464853905047208619874961550262042395087427600580797659472532582266704215704500875390625 : Int) * (6186550726837890654025 : Int) * (538445760432177844260716067334888668116692256798446471750728086870129407870549443267677604177579715242119221898185449 : Int) = (9062392990981130948111982287003373016641694668397653941174378244632363253172511404393375541960985808603515625 : Int) * 2426127214435983187719423988128125140952761714603494955010393863851382951006386856055573409441 * 221936326021285599977289 := rfl
  have hBridge15 : (q11EdgeS002G004082E2LogP4 * (q11EdgeS002G004082E2LogY ^ 2)) = N3.frac (9062392990981130948111982287003373016641694668397653941174378244632363253172511404393375541960985808603515625) (538445760432177844260716067334888668116692256798446471750728086870129407870549443267677604177579715242119221898185449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (538445760432177844260716067334888668116692256798446471750728086870129407870549443267677604177579715242119221898185449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (538445760432177844260716067334888668116692256798446471750728086870129407870549443267677604177579715242119221898185449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9062392990981130948111982287003373016641694668397653941174378244632363253172511404393375541960985808603515625 : Int) * 538445760432177844260716067334888668116692256798446471750728086870129407870549443267677604177579715242119221898185449 = (9062392990981130948111982287003373016641694668397653941174378244632363253172511404393375541960985808603515625 : Int) * 538445760432177844260716067334888668116692256798446471750728086870129407870549443267677604177579715242119221898185449 := rfl
  have hBridge19 : (q11EdgeS002G004082E2LogP4 * (q11EdgeS002G004082E2LogY ^ 2)) = q11EdgeS002G004082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082E2LogY ^ 2) 4 q11EdgeS002G004082E2LogP4 q11EdgeS002G004082E2LogP5 q11EdgeS002G004082E2LogP4_exact hBridge19
theorem q11EdgeS002G004082E2LogP6_exact : (q11EdgeS002G004082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G004082E2LogP6 := by
  have hBridge1 : q11EdgeS002G004082E2LogP6 = N3.frac (56064953945244921509588008083507574877949957706940782001257176781475171150977864523975209285488316909122905866200636928945556640625) (119500673832054863999850033170094509522710402375317740607730193799913139873297267983435660271124723578392205280342664614492620544704710267761) := rfl
  have hBridge2 : q11EdgeS002G004082E2LogP5 = N3.frac (9062392990981130948111982287003373016641694668397653941174378244632363253172511404393375541960985808603515625) (538445760432177844260716067334888668116692256798446471750728086870129407870549443267677604177579715242119221898185449) := rfl
  have hBridge3 : q11EdgeS002G004082E2LogY = N3.frac (-78654629405) (471101184483) := rfl
  have hInt4 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78654629405 : Int) * (-78654629405 : Int) * (221936326021285599977289 : Int) = (6186550726837890654025 : Int) * 471101184483 * 471101184483 := rfl
  have hBridge8 : (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogY) = N3.frac (6186550726837890654025) (221936326021285599977289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082E2LogY ^ 2) = (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogY) := pow_two q11EdgeS002G004082E2LogY
  have hBridge10 : (q11EdgeS002G004082E2LogY ^ 2) = N3.frac (6186550726837890654025) (221936326021285599977289) := hBridge9.trans hBridge8
  have hInt11 : (538445760432177844260716067334888668116692256798446471750728086870129407870549443267677604177579715242119221898185449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (119500673832054863999850033170094509522710402375317740607730193799913139873297267983435660271124723578392205280342664614492620544704710267761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9062392990981130948111982287003373016641694668397653941174378244632363253172511404393375541960985808603515625 : Int) * (6186550726837890654025 : Int) * (119500673832054863999850033170094509522710402375317740607730193799913139873297267983435660271124723578392205280342664614492620544704710267761 : Int) = (56064953945244921509588008083507574877949957706940782001257176781475171150977864523975209285488316909122905866200636928945556640625 : Int) * 538445760432177844260716067334888668116692256798446471750728086870129407870549443267677604177579715242119221898185449 * 221936326021285599977289 := rfl
  have hBridge15 : (q11EdgeS002G004082E2LogP5 * (q11EdgeS002G004082E2LogY ^ 2)) = N3.frac (56064953945244921509588008083507574877949957706940782001257176781475171150977864523975209285488316909122905866200636928945556640625) (119500673832054863999850033170094509522710402375317740607730193799913139873297267983435660271124723578392205280342664614492620544704710267761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (119500673832054863999850033170094509522710402375317740607730193799913139873297267983435660271124723578392205280342664614492620544704710267761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (119500673832054863999850033170094509522710402375317740607730193799913139873297267983435660271124723578392205280342664614492620544704710267761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56064953945244921509588008083507574877949957706940782001257176781475171150977864523975209285488316909122905866200636928945556640625 : Int) * 119500673832054863999850033170094509522710402375317740607730193799913139873297267983435660271124723578392205280342664614492620544704710267761 = (56064953945244921509588008083507574877949957706940782001257176781475171150977864523975209285488316909122905866200636928945556640625 : Int) * 119500673832054863999850033170094509522710402375317740607730193799913139873297267983435660271124723578392205280342664614492620544704710267761 := rfl
  have hBridge19 : (q11EdgeS002G004082E2LogP5 * (q11EdgeS002G004082E2LogY ^ 2)) = q11EdgeS002G004082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082E2LogY ^ 2) 5 q11EdgeS002G004082E2LogP5 q11EdgeS002G004082E2LogP6 q11EdgeS002G004082E2LogP5_exact hBridge19
def q11EdgeS002G004082E2LogPositive : QI := ⟨((-1894863378815 : Rat) / 1099511627776), ((-947431689229 : Rat) / 549755813888)⟩
theorem q11EdgeS002G004082E2LogPositive_exact : logPos q11EdgeS002G004082E2LogArgument q11EdgeS002G004082E2LogK = q11EdgeS002G004082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G004082E2LogArgument q11EdgeS002G004082E2LogK q11EdgeS002G004082E2LogDown q11EdgeS002G004082E2LogUp q11EdgeS002G004082E2LogY q11EdgeS002G004082E2LogH0 q11EdgeS002G004082E2LogP6 q11EdgeS002G004082E2LogPositive
    q11EdgeS002G004082E2LogDown_exact q11EdgeS002G004082E2LogUp_exact q11EdgeS002G004082E2LogY_exact q11EdgeS002G004082E2LogH0_exact q11EdgeS002G004082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082E2LogDown = N3.frac (196223277539) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G004082E2LogUp = N3.frac (784893110157) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G004082E2LogY = N3.frac (-78654629405) (471101184483) := rfl
  have hBridge7 : q11EdgeS002G004082E2LogH0 = N3.frac (1268246609900085297487758871466498622071712134291364258761514105119645770994346902452521950072623098617230941746936956) (1256373441008414969941670823781406892272281932529708434085032202696968618364615367624581076414352668898278184429099381) := rfl
  have hBridge8 : q11EdgeS002G004082E2LogP6 = N3.frac (56064953945244921509588008083507574877949957706940782001257176781475171150977864523975209285488316909122905866200636928945556640625) (119500673832054863999850033170094509522710402375317740607730193799913139873297267983435660271124723578392205280342664614492620544704710267761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (196223277539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196223277538 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G004082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (471101184483 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 471101184482 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-78654629405 : Int) * 1 < (0 : Int) * 471101184483 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78654629404 rfl
  have hBridge16 : q11EdgeS002G004082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G004082E2LogY) = N3.frac (78654629405) (471101184483) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-78654629405) (471101184483))
  have hInt18 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1256373441008414969941670823781406892272281932529708434085032202696968618364615367624581076414352668898278184429099381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (591879016212046818309909966503503152021651997764065931884093801031740463225050286062644635165468676819671167323787445522022105023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-78654629405 : Int) * (1268246609900085297487758871466498622071712134291364258761514105119645770994346902452521950072623098617230941746936956 : Int) * (591879016212046818309909966503503152021651997764065931884093801031740463225050286062644635165468676819671167323787445522022105023 : Int) = (-99753467095838813151788851559198477991993671256528848064749416214865951302435853962412799590590082657981067670404469568078791180 : Int) * 471101184483 * 1256373441008414969941670823781406892272281932529708434085032202696968618364615367624581076414352668898278184429099381 := rfl
  have hBridge22 : (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogH0) = N3.frac (-99753467095838813151788851559198477991993671256528848064749416214865951302435853962412799590590082657981067670404469568078791180) (591879016212046818309909966503503152021651997764065931884093801031740463225050286062644635165468676819671167323787445522022105023) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (591879016212046818309909966503503152021651997764065931884093801031740463225050286062644635165468676819671167323787445522022105023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (591879016212046818309909966503503152021651997764065931884093801031740463225050286062644635165468676819671167323787445522022105023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-99753467095838813151788851559198477991993671256528848064749416214865951302435853962412799590590082657981067670404469568078791180 : Int) * (591879016212046818309909966503503152021651997764065931884093801031740463225050286062644635165468676819671167323787445522022105023 : Int) = (-199506934191677626303577703118396955983987342513057696129498832429731902604871707924825599181180165315962135340808939136157582360 : Int) * 1 * 591879016212046818309909966503503152021651997764065931884093801031740463225050286062644635165468676819671167323787445522022105023 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogH0)) = N3.frac (-199506934191677626303577703118396955983987342513057696129498832429731902604871707924825599181180165315962135340808939136157582360) (591879016212046818309909966503503152021651997764065931884093801031740463225050286062644635165468676819671167323787445522022105023) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (119500673832054863999850033170094509522710402375317740607730193799913139873297267983435660271124723578392205280342664614492620544704710267761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56296908988797689044170825760798362849203793547597724323785042565222222896825999489764412377548042200406526212303916376007884106673049660611539188352563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78654629405 : Int) * (56064953945244921509588008083507574877949957706940782001257176781475171150977864523975209285488316909122905866200636928945556640625 : Int) * (56296908988797689044170825760798362849203793547597724323785042565222222896825999489764412377548042200406526212303916376007884106673049660611539188352563 : Int) = (4409768175171631963294957930040432594535442029574850804589777483843500256089111237491566823757398410944257224502711613021170074989796142578125 : Int) * 471101184483 * 119500673832054863999850033170094509522710402375317740607730193799913139873297267983435660271124723578392205280342664614492620544704710267761 := rfl
  have hBridge32 : ((-q11EdgeS002G004082E2LogY) * q11EdgeS002G004082E2LogP6) = N3.frac (4409768175171631963294957930040432594535442029574850804589777483843500256089111237491566823757398410944257224502711613021170074989796142578125) (56296908988797689044170825760798362849203793547597724323785042565222222896825999489764412377548042200406526212303916376007884106673049660611539188352563) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (471101184483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-78654629405 : Int) * (-78654629405 : Int) * (221936326021285599977289 : Int) = (6186550726837890654025 : Int) * 471101184483 * 471101184483 := rfl
  have hBridge37 : (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogY) = N3.frac (6186550726837890654025) (221936326021285599977289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G004082E2LogY ^ 2) = (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogY) := pow_two q11EdgeS002G004082E2LogY
  have hBridge39 : (q11EdgeS002G004082E2LogY ^ 2) = N3.frac (6186550726837890654025) (221936326021285599977289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 221936326021285599977289 - (6186550726837890654025 : Int) * 1) * (221936326021285599977289 : Int) = (215749775294447709323264 : Int) * 1 * 221936326021285599977289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G004082E2LogY ^ 2)) = N3.frac (215749775294447709323264) (221936326021285599977289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (56296908988797689044170825760798362849203793547597724323785042565222222896825999489764412377548042200406526212303916376007884106673049660611539188352563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (221936326021285599977289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (54727613463963374511417076153822151171922939704888708554794947667821680910861951896131674222927123045468405600159203377634320631893069636690298313637888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (215749775294447709323264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4409768175171631963294957930040432594535442029574850804589777483843500256089111237491566823757398410944257224502711613021170074989796142578125 : Int) * 221936326021285599977289 * (54727613463963374511417076153822151171922939704888708554794947667821680910861951896131674222927123045468405600159203377634320631893069636690298313637888 : Int) = (4409768175171631963294957930040432594535442029574850804589777483843500256089111237491566823757398410944257224502711613021170074989796142578125 : Int) * 56296908988797689044170825760798362849203793547597724323785042565222222896825999489764412377548042200406526212303916376007884106673049660611539188352563 * (215749775294447709323264 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G004082E2LogY) * q11EdgeS002G004082E2LogP6) / ((1 : Rat) - (q11EdgeS002G004082E2LogY ^ 2))) = N3.frac (4409768175171631963294957930040432594535442029574850804589777483843500256089111237491566823757398410944257224502711613021170074989796142578125) (54727613463963374511417076153822151171922939704888708554794947667821680910861951896131674222927123045468405600159203377634320631893069636690298313637888) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (54727613463963374511417076153822151171922939704888708554794947667821680910861951896131674222927123045468405600159203377634320631893069636690298313637888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (27363806731981687255708538076911075585961469852444354277397473833910840455430975948065837111463561522734202800079601688817160315946534818345149156818944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4409768175171631963294957930040432594535442029574850804589777483843500256089111237491566823757398410944257224502711613021170074989796142578125 : Int) * (27363806731981687255708538076911075585961469852444354277397473833910840455430975948065837111463561522734202800079601688817160315946534818345149156818944 : Int) = (4409768175171631963294957930040432594535442029574850804589777483843500256089111237491566823757398410944257224502711613021170074989796142578125 : Int) * 1 * 54727613463963374511417076153822151171922939704888708554794947667821680910861951896131674222927123045468405600159203377634320631893069636690298313637888 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G004082E2LogY) * q11EdgeS002G004082E2LogP6) / ((1 : Rat) - (q11EdgeS002G004082E2LogY ^ 2)))) = N3.frac (4409768175171631963294957930040432594535442029574850804589777483843500256089111237491566823757398410944257224502711613021170074989796142578125) (27363806731981687255708538076911075585961469852444354277397473833910840455430975948065837111463561522734202800079601688817160315946534818345149156818944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G004082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G004082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G004082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G004082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((784893110157 : Int) * 274877906944 - (196223277539 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G004082E2LogUp - q11EdgeS002G004082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (784893110156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (196223277539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (784893110156 : Int) = (1 : Int) * 1099511627776 * (196223277539 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G004082E2LogUp - q11EdgeS002G004082E2LogDown) / q11EdgeS002G004082E2LogDown) = N3.frac (1) (784893110156) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (591879016212046818309909966503503152021651997764065931884093801031740463225050286062644635165468676819671167323787445522022105023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (27363806731981687255708538076911075585961469852444354277397473833910840455430975948065837111463561522734202800079601688817160315946534818345149156818944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (191546647123871810789959766538377529101730288967110479941782316837375883188016831636460859780244930659139419600557211821720122211625743728416044097732608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-199506934191677626303577703118396955983987342513057696129498832429731902604871707924825599181180165315962135340808939136157582360 : Int) * 27363806731981687255708538076911075585961469852444354277397473833910840455430975948065837111463561522734202800079601688817160315946534818345149156818944 - (4409768175171631963294957930040432594535442029574850804589777483843500256089111237491566823757398410944257224502711613021170074989796142578125 : Int) * 591879016212046818309909966503503152021651997764065931884093801031740463225050286062644635165468676819671167323787445522022105023) * (191546647123871810789959766538377529101730288967110479941782316837375883188016831636460859780244930659139419600557211821720122211625743728416044097732608 : Int) = (-64565364363176298997767860716558721995769110381194873860724309821779756745962638284764729170375609659466637919905421240263485510479094159616059914081435 : Int) * 591879016212046818309909966503503152021651997764065931884093801031740463225050286062644635165468676819671167323787445522022105023 * 27363806731981687255708538076911075585961469852444354277397473833910840455430975948065837111463561522734202800079601688817160315946534818345149156818944 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082E2LogY) * q11EdgeS002G004082E2LogP6) / ((1 : Rat) - (q11EdgeS002G004082E2LogY ^ 2))))) = N3.frac (-64565364363176298997767860716558721995769110381194873860724309821779756745962638284764729170375609659466637919905421240263485510479094159616059914081435) (191546647123871810789959766538377529101730288967110479941782316837375883188016831636460859780244930659139419600557211821720122211625743728416044097732608) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G004082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (191546647123871810789959766538377529101730288967110479941782316837375883188016831636460859780244930659139419600557211821720122211625743728416044097732608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (91336558877883820910434611577214016486039299472384681673899801653564397424705901926260404482004609422273359108236890707836209398091194023330709504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-64565364363176298997767860716558721995769110381194873860724309821779756745962638284764729170375609659466637919905421240263485510479094159616059914081435 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 191546647123871810789959766538377529101730288967110479941782316837375883188016831636460859780244930659139419600557211821720122211625743728416044097732608) * (91336558877883820910434611577214016486039299472384681673899801653564397424705901926260404482004609422273359108236890707836209398091194023330709504000000000000000000000 : Int) = (-157406521397791531010813689913526610901088415540029378037763940159774086411161371119132140906057439466006191315339513226370477823455558629367683733903898144327028101719 : Int) * 191546647123871810789959766538377529101730288967110479941782316837375883188016831636460859780244930659139419600557211821720122211625743728416044097732608 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082E2LogY) * q11EdgeS002G004082E2LogP6) / ((1 : Rat) - (q11EdgeS002G004082E2LogY ^ 2))))) + ((q11EdgeS002G004082E2LogK : Rat) * L2.hi)) = N3.frac (-157406521397791531010813689913526610901088415540029378037763940159774086411161371119132140906057439466006191315339513226370477823455558629367683733903898144327028101719) (91336558877883820910434611577214016486039299472384681673899801653564397424705901926260404482004609422273359108236890707836209398091194023330709504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (591879016212046818309909966503503152021651997764065931884093801031740463225050286062644635165468676819671167323787445522022105023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (27363806731981687255708538076911075585961469852444354277397473833910840455430975948065837111463561522734202800079601688817160315946534818345149156818944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (191546647123871810789959766538377529101730288967110479941782316837375883188016831636460859780244930659139419600557211821720122211625743728416044097732608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-199506934191677626303577703118396955983987342513057696129498832429731902604871707924825599181180165315962135340808939136157582360 : Int) * 27363806731981687255708538076911075585961469852444354277397473833910840455430975948065837111463561522734202800079601688817160315946534818345149156818944 + (4409768175171631963294957930040432594535442029574850804589777483843500256089111237491566823757398410944257224502711613021170074989796142578125 : Int) * 591879016212046818309909966503503152021651997764065931884093801031740463225050286062644635165468676819671167323787445522022105023) * (191546647123871810789959766538377529101730288967110479941782316837375883188016831636460859780244930659139419600557211821720122211625743728416044097732608 : Int) = (-64565364301439544545365013230429310975203054057698685446676398557522871972153634699517171845493674126863060166685820097225522928182713109758913917987685 : Int) * 591879016212046818309909966503503152021651997764065931884093801031740463225050286062644635165468676819671167323787445522022105023 * 27363806731981687255708538076911075585961469852444354277397473833910840455430975948065837111463561522734202800079601688817160315946534818345149156818944 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082E2LogY) * q11EdgeS002G004082E2LogP6) / ((1 : Rat) - (q11EdgeS002G004082E2LogY ^ 2))))) = N3.frac (-64565364301439544545365013230429310975203054057698685446676398557522871972153634699517171845493674126863060166685820097225522928182713109758913917987685) (191546647123871810789959766538377529101730288967110479941782316837375883188016831636460859780244930659139419600557211821720122211625743728416044097732608) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (191546647123871810789959766538377529101730288967110479941782316837375883188016831636460859780244930659139419600557211821720122211625743728416044097732608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (784893110156 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (191546647123871810789959766538377529101730288967110479941782316837375883188016831636460859780244930659139419600557211821720122211625743728416044097732608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-64565364301439544545365013230429310975203054057698685446676398557522871972153634699517171845493674126863060166685820097225522928182713109758913917987685 : Int) * 784893110156 + (1 : Int) * 191546647123871810789959766538377529101730288967110479941782316837375883188016831636460859780244930659139419600557211821720122211625743728416044097732608) * (191546647123871810789959766538377529101730288967110479941782316837375883188016831636460859780244930659139419600557211821720122211625743728416044097732608 : Int) = (-64565364301195502847654351321386566914514701912991557931704584640585597104502979690156069605500601808593728373202343525725061079730956317228079134518117 : Int) * 191546647123871810789959766538377529101730288967110479941782316837375883188016831636460859780244930659139419600557211821720122211625743728416044097732608 * 784893110156 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082E2LogY) * q11EdgeS002G004082E2LogP6) / ((1 : Rat) - (q11EdgeS002G004082E2LogY ^ 2))))) + ((q11EdgeS002G004082E2LogUp - q11EdgeS002G004082E2LogDown) / q11EdgeS002G004082E2LogDown)) = N3.frac (-64565364301195502847654351321386566914514701912991557931704584640585597104502979690156069605500601808593728373202343525725061079730956317228079134518117) (191546647123871810789959766538377529101730288967110479941782316837375883188016831636460859780244930659139419600557211821720122211625743728416044097732608) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G004082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (191546647123871810789959766538377529101730288967110479941782316837375883188016831636460859780244930659139419600557211821720122211625743728416044097732608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (91336558877883820910434611577214016486039299472384681673899801653564397424705901926260404482004609422273359108236890707836209398091194023330709504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-64565364301195502847654351321386566914514701912991557931704584640585597104502979690156069605500601808593728373202343525725061079730956317228079134518117 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 191546647123871810789959766538377529101730288967110479941782316837375883188016831636460859780244930659139419600557211821720122211625743728416044097732608) * (91336558877883820910434611577214016486039299472384681673899801653564397424705901926260404482004609422273359108236890707836209398091194023330709504000000000000000000000 : Int) = (-157406521368236784311243700380378847313692591107045945750918167531405527240751585262750051610073628319200508529225980408598230857117757522899759127587060124261323713961 : Int) * 191546647123871810789959766538377529101730288967110479941782316837375883188016831636460859780244930659139419600557211821720122211625743728416044097732608 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082E2LogY) * q11EdgeS002G004082E2LogP6) / ((1 : Rat) - (q11EdgeS002G004082E2LogY ^ 2))))) + ((q11EdgeS002G004082E2LogUp - q11EdgeS002G004082E2LogDown) / q11EdgeS002G004082E2LogDown)) + ((q11EdgeS002G004082E2LogK : Rat) * L2.lo)) = N3.frac (-157406521368236784311243700380378847313692591107045945750918167531405527240751585262750051610073628319200508529225980408598230857117757522899759127587060124261323713961) (91336558877883820910434611577214016486039299472384681673899801653564397424705901926260404482004609422273359108236890707836209398091194023330709504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (91336558877883820910434611577214016486039299472384681673899801653564397424705901926260404482004609422273359108236890707836209398091194023330709504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1894863378815 : Int) * 91336558877883820910434611577214016486039299472384681673899801653564397424705901926260404482004609422273359108236890707836209398091194023330709504000000000000000000000 ≤ (-157406521397791531010813689913526610901088415540029378037763940159774086411161371119132140906057439466006191315339513226370477823455558629367683733903898144327028101719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38580794161534728235310910565230374604089168891293514722694926008388707856791950260813308470230727570587318462311097570406496774696731025240069939283551806447006253056 rfl
  have hInt115 : (-157406521397791531010813689913526610901088415540029378037763940159774086411161371119132140906057439466006191315339513226370477823455558629367683733903898144327028101719 : Int) * 1099511627776 < ((-1894863378815 : Int)+1) * 91336558877883820910434611577214016486039299472384681673899801653564397424705901926260404482004609422273359108236890707836209398091194023330709504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52755764716349092675123701011983641881950130581091166951204875645175689567913951665447096011773881851686040645925793137429712623394462998090639564716448193552993746943 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082E2LogY) * q11EdgeS002G004082E2LogP6) / ((1 : Rat) - (q11EdgeS002G004082E2LogY ^ 2))))) + ((q11EdgeS002G004082E2LogK : Rat) * L2.hi))) = N3.frac (-1894863378815) 1099511627776 := root129_rdn_cert (-1894863378815 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (91336558877883820910434611577214016486039299472384681673899801653564397424705901926260404482004609422273359108236890707836209398091194023330709504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1894863378458 : Int)-1) * 91336558877883820910434611577214016486039299472384681673899801653564397424705901926260404482004609422273359108236890707836209398091194023330709504000000000000000000000 < (-157406521368236784311243700380378847313692591107045945750918167531405527240751585262750051610073628319200508529225980408598230857117757522899759127587060124261323713961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18553485786457314951169040188644664709224414471616454096265946056499044571744024551055366245079356168064793140737249575869523107313324543378029955051133662271073419263 rfl
  have hInt119 : (-157406521368236784311243700380378847313692591107045945750918167531405527240751585262750051610073628319200508529225980408598230857117757522899759127587060124261323713961 : Int) * 1099511627776 ≤ (-1894863378458 : Int) * 91336558877883820910434611577214016486039299472384681673899801653564397424705901926260404482004609422273359108236890707836209398091194023330709504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72783073091426505959265571388569351776814885000768227577633855597065352852961877375205038236925253254208565967499641131966686290777869479952679548948866337728926580736 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082E2LogY) * q11EdgeS002G004082E2LogP6) / ((1 : Rat) - (q11EdgeS002G004082E2LogY ^ 2))))) + ((q11EdgeS002G004082E2LogUp - q11EdgeS002G004082E2LogDown) / q11EdgeS002G004082E2LogDown)) + ((q11EdgeS002G004082E2LogK : Rat) * L2.lo))) = N3.frac (-1894863378458) 1099511627776 := root129_rup_cert (-1894863378458 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G004082E2LogPositive.lo = N3.frac (-1894863378815) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G004082E2LogPositive.hi = N3.frac (-947431689229) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1894863378815 : Int) * 1099511627776 = (-1894863378815 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082E2LogY) * q11EdgeS002G004082E2LogP6) / ((1 : Rat) - (q11EdgeS002G004082E2LogY ^ 2))))) + ((q11EdgeS002G004082E2LogK : Rat) * L2.hi))) = q11EdgeS002G004082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1894863378458 : Int) * 549755813888 = (-947431689229 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G004082E2LogY * q11EdgeS002G004082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082E2LogY) * q11EdgeS002G004082E2LogP6) / ((1 : Rat) - (q11EdgeS002G004082E2LogY ^ 2))))) + ((q11EdgeS002G004082E2LogUp - q11EdgeS002G004082E2LogDown) / q11EdgeS002G004082E2LogDown)) + ((q11EdgeS002G004082E2LogK : Rat) * L2.lo))) = q11EdgeS002G004082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G004082E2LogValue : QI := ⟨((-1894863378815 : Rat) / 1099511627776), ((-947431689229 : Rat) / 549755813888)⟩
theorem q11EdgeS002G004082E2LogValue_exact : logI q11EdgeS002G004082E2LogArgument = q11EdgeS002G004082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G004082E2LogArgument q11EdgeS002G004082E2LogK q11EdgeS002G004082E2LogPositive q11EdgeS002G004082E2LogValue q11EdgeS002G004082E2LogK_exact q11EdgeS002G004082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082E2LogArgument = N3.frac (7198826229310197154389898694546374663121) (40337686969297077871785399324978025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40337686969297077871785399324978025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40337686969297077871785399324978024999999 rfl
  have hInt7 : (0 : Int) * 40337686969297077871785399324978025000000 < (7198826229310197154389898694546374663121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7198826229310197154389898694546374663120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G004082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082E2LogPositive.lo = N3.frac (-1894863378815) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G004082E2LogPositive.hi = N3.frac (-947431689229) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G004082E2LogValue.lo = N3.frac (-1894863378815) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G004082E2LogValue.hi = N3.frac (-947431689229) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1894863378815 : Int) * 1099511627776 = (-1894863378815 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G004082E2LogPositive.lo = q11EdgeS002G004082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-947431689229 : Int) * 549755813888 = (-947431689229 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G004082E2LogPositive.hi = q11EdgeS002G004082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G004082E2AtanMagnitude : Rat := ((79468578745100322761 : Rat) / 29724925930000000000)
def q11EdgeS002G004082E2AtanReduced : Rat := ((29724925930000000000 : Rat) / 79468578745100322761)
def q11EdgeS002G004082E2AtanRatio : Rat := ((39431124974899677239 : Rat) / 347599240910401291044)
def q11EdgeS002G004082E2AtanDown : Rat := ((124726913363 : Rat) / 1099511627776)
def q11EdgeS002G004082E2AtanUp : Rat := ((31181728341 : Rat) / 274877906944)
def q11EdgeS002G004082E2AtanIndex : Nat := 1
theorem q11EdgeS002G004082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G004082E2AtanArgument = q11EdgeS002G004082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G004082E2AtanArgument = N3.frac (79468578745100322761) (29724925930000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt5 : (0 : Int) * 29724925930000000000 ≤ (79468578745100322761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79468578745100322761 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G004082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G004082E2AtanMagnitude = N3.frac (79468578745100322761) (29724925930000000000) := rfl
  have hInt8 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79468578745100322761 : Int) * 29724925930000000000 = (79468578745100322761 : Int) * 29724925930000000000 := rfl
  have hBridge11 : q11EdgeS002G004082E2AtanArgument = q11EdgeS002G004082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G004082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G004082E2AtanMagnitude = q11EdgeS002G004082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G004082E2AtanMagnitude = N3.frac (79468578745100322761) (29724925930000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt5 : (1 : Int) * 29724925930000000000 < (79468578745100322761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49743652815100322760 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G004082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79468578745100322761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79468578745100322761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 29724925930000000000 * (79468578745100322761 : Int) = (29724925930000000000 : Int) * 1 * (79468578745100322761 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G004082E2AtanMagnitude) = N3.frac (29724925930000000000) (79468578745100322761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G004082E2AtanReduced = N3.frac (29724925930000000000) (79468578745100322761) := rfl
  have hInt14 : (79468578745100322761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79468578745100322761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29724925930000000000 : Int) * 79468578745100322761 = (29724925930000000000 : Int) * 79468578745100322761 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G004082E2AtanMagnitude) = q11EdgeS002G004082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G004082E2AtanIndex_exact : atIdx q11EdgeS002G004082E2AtanReduced = q11EdgeS002G004082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G004082E2AtanReduced = N3.frac (29724925930000000000) (79468578745100322761) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (79468578745100322761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79468578745100322760 rfl
  have hInt12 : (1 : Int) * 79468578745100322761 ≤ (29724925930000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 158330828694899677239 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G004082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (79468578745100322761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79468578745100322760 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (29724925930000000000 : Int) * 8 < (3 : Int) * 79468578745100322761 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 606328795300968282 rfl
  have hBridge25 : q11EdgeS002G004082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G004082E2AtanIndex]
theorem q11EdgeS002G004082E2AtanRatio_exact : (q11EdgeS002G004082E2AtanReduced - (q11EdgeS002G004082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G004082E2AtanReduced * ((q11EdgeS002G004082E2AtanIndex : Rat) / 4)) = q11EdgeS002G004082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G004082E2AtanReduced = N3.frac (29724925930000000000) (79468578745100322761) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G004082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G004082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G004082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G004082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (79468578745100322761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (317874314980401291044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((29724925930000000000 : Int) * 4 - (1 : Int) * 79468578745100322761) * (317874314980401291044 : Int) = (39431124974899677239 : Int) * 79468578745100322761 * 4 := rfl
  have hBridge16 : (q11EdgeS002G004082E2AtanReduced - ((q11EdgeS002G004082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (39431124974899677239) (317874314980401291044) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (79468578745100322761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (79468578745100322761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29724925930000000000 : Int) * (1 : Int) * (79468578745100322761 : Int) = (7431231482500000000 : Int) * 79468578745100322761 * 4 := rfl
  have hBridge22 : (q11EdgeS002G004082E2AtanReduced * ((q11EdgeS002G004082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (7431231482500000000) (79468578745100322761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (79468578745100322761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79468578745100322761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 79468578745100322761 + (7431231482500000000 : Int) * 1) * (79468578745100322761 : Int) = (86899810227600322761 : Int) * 1 * 79468578745100322761 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G004082E2AtanReduced * ((q11EdgeS002G004082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (86899810227600322761) (79468578745100322761) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (317874314980401291044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (79468578745100322761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (347599240910401291044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86899810227600322761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (39431124974899677239 : Int) * 79468578745100322761 * (347599240910401291044 : Int) = (39431124974899677239 : Int) * 317874314980401291044 * (86899810227600322761 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082E2AtanReduced - ((q11EdgeS002G004082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082E2AtanReduced * ((q11EdgeS002G004082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (39431124974899677239) (347599240910401291044) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G004082E2AtanRatio = N3.frac (39431124974899677239) (347599240910401291044) := rfl
  have hInt35 : (347599240910401291044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (347599240910401291044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (39431124974899677239 : Int) * 347599240910401291044 = (39431124974899677239 : Int) * 347599240910401291044 := rfl
  have hBridge38 : ((q11EdgeS002G004082E2AtanReduced - ((q11EdgeS002G004082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082E2AtanReduced * ((q11EdgeS002G004082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G004082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G004082E2AtanDown_exact : rdn q11EdgeS002G004082E2AtanRatio = q11EdgeS002G004082E2AtanDown := by
  have hBridge1 : q11EdgeS002G004082E2AtanRatio = N3.frac (39431124974899677239) (347599240910401291044) := rfl
  have hInt2 : 0 < (347599240910401291044 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (124726913363 : Int) * 347599240910401291044 ≤ (39431124974899677239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114644189741571569492 rfl
  have hInt4 : (39431124974899677239 : Int) * 1099511627776 < ((124726913363 : Int)+1) * 347599240910401291044 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232955051168829721551 rfl
  have hBridge5 : (rdn q11EdgeS002G004082E2AtanRatio) = N3.frac (124726913363) 1099511627776 := root129_rdn_cert (124726913363 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082E2AtanDown = N3.frac (124726913363) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124726913363 : Int) * 1099511627776 = (124726913363 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G004082E2AtanRatio) = q11EdgeS002G004082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G004082E2AtanUp_exact : rup q11EdgeS002G004082E2AtanRatio = q11EdgeS002G004082E2AtanUp := by
  have hBridge1 : q11EdgeS002G004082E2AtanRatio = N3.frac (39431124974899677239) (347599240910401291044) := rfl
  have hInt2 : 0 < (347599240910401291044 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((124726913364 : Int)-1) * 347599240910401291044 < (39431124974899677239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114644189741571569491 rfl
  have hInt4 : (39431124974899677239 : Int) * 1099511627776 ≤ (124726913364 : Int) * 347599240910401291044 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 232955051168829721552 rfl
  have hBridge5 : (rup q11EdgeS002G004082E2AtanRatio) = N3.frac (124726913364) 1099511627776 := root129_rup_cert (124726913364 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082E2AtanUp = N3.frac (31181728341) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124726913364 : Int) * 274877906944 = (31181728341 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G004082E2AtanRatio) = q11EdgeS002G004082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G004082E2AtanH0 : Rat := ((8909409814544103603996212707648995462604381671437015715392979147122186247025406882041038723270864189172878457319319284191213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G004082E2AtanH1 : Rat := ((2448190237421169072748409709470897752573092704677844788804963141126976738510705231440931631004048283 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G004082E2AtanH2 : Rat := ((1213282007113549946711520199163533463930214028010965453199160041688005610013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G004082E2AtanH3 : Rat := ((143255768389914354124443269453463179025683999608879 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G004082E2AtanH4 : Rat := ((13158172789507369150040015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G004082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082E2AtanP1 : Rat := ((15556802917061307969769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G004082E2AtanP2 : Rat := ((242014117000287220894879212699503196617913361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G004082E2AtanP3 : Rat := ((3764965921320084922024005124389235053495466771717643932380049183609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G004082E2AtanP4 : Rat := ((58570832827428712022516367462093360152075284827782351402236309230582222123020433702316321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G004082E2AtanP5 : Rat := ((911174902984453203649764747285216912443810069590109387740262600532715577137048886394986631937899234753143299849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G004082E2AtanP6 : Rat := ((14174968388701595887595097631816785272074122092482099345204409474878338563074561674539723230604495133883775318179542803137867394264881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G004082E2AtanH6_exact : hsum (-q11EdgeS002G004082E2AtanDown ^ 2) 6 0 = q11EdgeS002G004082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G004082E2AtanDown = N3.frac (124726913363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124726913363 : Int) * (124726913363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15556802917061307969769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanDown) = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E2AtanDown ^ 2) = (q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanDown) := pow_two q11EdgeS002G004082E2AtanDown
  have hBridge8 : (q11EdgeS002G004082E2AtanDown ^ 2) = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082E2AtanDown ^ 2)) = N3.frac (-15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G004082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G004082E2AtanH5_exact : hsum (-q11EdgeS002G004082E2AtanDown ^ 2) 5 1 = q11EdgeS002G004082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G004082E2AtanDown = N3.frac (124726913363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124726913363 : Int) * (124726913363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15556802917061307969769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanDown) = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E2AtanDown ^ 2) = (q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanDown) := pow_two q11EdgeS002G004082E2AtanDown
  have hBridge8 : (q11EdgeS002G004082E2AtanDown ^ 2) = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082E2AtanDown ^ 2)) = N3.frac (-15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15556802917061307969769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082E2AtanDown ^ 2)) * q11EdgeS002G004082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082E2AtanDown ^ 2)) * q11EdgeS002G004082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082E2AtanDown ^ 2)) * q11EdgeS002G004082E2AtanH6)) = q11EdgeS002G004082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082E2AtanDown ^ 2) 5 0 q11EdgeS002G004082E2AtanH6 q11EdgeS002G004082E2AtanH5 q11EdgeS002G004082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_45d6f44d9c73e4c7 : q11EdgeS002G004082E2AtanH4 = N3.frac (13158172789507369150040015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G004082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082E2AtanH4_exact : hsum (-q11EdgeS002G004082E2AtanDown ^ 2) 4 2 = q11EdgeS002G004082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G004082E2AtanDown = N3.frac (124726913363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124726913363 : Int) * (124726913363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15556802917061307969769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanDown) = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E2AtanDown ^ 2) = (q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanDown) := pow_two q11EdgeS002G004082E2AtanDown
  have hBridge8 : (q11EdgeS002G004082E2AtanDown ^ 2) = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082E2AtanDown ^ 2)) = N3.frac (-15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082E2AtanH4 = N3.frac (13158172789507369150040015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_45d6f44d9c73e4c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15556802917061307969769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15556802917061307969769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082E2AtanDown ^ 2)) * q11EdgeS002G004082E2AtanH5) = N3.frac (-15556802917061307969769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15556802917061307969769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13158172789507369150040015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082E2AtanDown ^ 2)) * q11EdgeS002G004082E2AtanH5)) = N3.frac (13158172789507369150040015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13158172789507369150040015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13158172789507369150040015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082E2AtanDown ^ 2)) * q11EdgeS002G004082E2AtanH5)) = q11EdgeS002G004082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082E2AtanDown ^ 2) 4 1 q11EdgeS002G004082E2AtanH5 q11EdgeS002G004082E2AtanH4 q11EdgeS002G004082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bf101a69c82e854e : q11EdgeS002G004082E2AtanH3 = N3.frac (143255768389914354124443269453463179025683999608879) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G004082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082E2AtanH3_exact : hsum (-q11EdgeS002G004082E2AtanDown ^ 2) 3 3 = q11EdgeS002G004082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G004082E2AtanDown = N3.frac (124726913363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124726913363 : Int) * (124726913363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15556802917061307969769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanDown) = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E2AtanDown ^ 2) = (q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanDown) := pow_two q11EdgeS002G004082E2AtanDown
  have hBridge8 : (q11EdgeS002G004082E2AtanDown ^ 2) = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082E2AtanDown ^ 2)) = N3.frac (-15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082E2AtanH3 = N3.frac (143255768389914354124443269453463179025683999608879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bf101a69c82e854e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082E2AtanH4 = N3.frac (13158172789507369150040015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_45d6f44d9c73e4c7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15556802917061307969769 : Int) * (13158172789507369150040015 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-204699100835004968245932712206977131464760306535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082E2AtanDown ^ 2)) * q11EdgeS002G004082E2AtanH4) = N3.frac (-204699100835004968245932712206977131464760306535) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-204699100835004968245932712206977131464760306535 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143255768389914354124443269453463179025683999608879 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082E2AtanDown ^ 2)) * q11EdgeS002G004082E2AtanH4)) = N3.frac (143255768389914354124443269453463179025683999608879) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143255768389914354124443269453463179025683999608879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143255768389914354124443269453463179025683999608879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082E2AtanDown ^ 2)) * q11EdgeS002G004082E2AtanH4)) = q11EdgeS002G004082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082E2AtanDown ^ 2) 3 2 q11EdgeS002G004082E2AtanH4 q11EdgeS002G004082E2AtanH3 q11EdgeS002G004082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9b5adc81cbf6e99b : q11EdgeS002G004082E2AtanH2 = N3.frac (1213282007113549946711520199163533463930214028010965453199160041688005610013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G004082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082E2AtanH2_exact : hsum (-q11EdgeS002G004082E2AtanDown ^ 2) 2 4 = q11EdgeS002G004082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G004082E2AtanDown = N3.frac (124726913363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124726913363 : Int) * (124726913363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15556802917061307969769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanDown) = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E2AtanDown ^ 2) = (q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanDown) := pow_two q11EdgeS002G004082E2AtanDown
  have hBridge8 : (q11EdgeS002G004082E2AtanDown ^ 2) = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082E2AtanDown ^ 2)) = N3.frac (-15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082E2AtanH2 = N3.frac (1213282007113549946711520199163533463930214028010965453199160041688005610013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9b5adc81cbf6e99b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082E2AtanH3 = N3.frac (143255768389914354124443269453463179025683999608879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bf101a69c82e854e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15556802917061307969769 : Int) * (143255768389914354124443269453463179025683999608879 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2228601755574078737940993770261813507646462504767696955822611161555978951 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082E2AtanDown ^ 2)) * q11EdgeS002G004082E2AtanH3) = N3.frac (-2228601755574078737940993770261813507646462504767696955822611161555978951) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2228601755574078737940993770261813507646462504767696955822611161555978951 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213282007113549946711520199163533463930214028010965453199160041688005610013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082E2AtanDown ^ 2)) * q11EdgeS002G004082E2AtanH3)) = N3.frac (1213282007113549946711520199163533463930214028010965453199160041688005610013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213282007113549946711520199163533463930214028010965453199160041688005610013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213282007113549946711520199163533463930214028010965453199160041688005610013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082E2AtanDown ^ 2)) * q11EdgeS002G004082E2AtanH3)) = q11EdgeS002G004082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082E2AtanDown ^ 2) 2 3 q11EdgeS002G004082E2AtanH3 q11EdgeS002G004082E2AtanH2 q11EdgeS002G004082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4f791e3ed8bd71a4 : q11EdgeS002G004082E2AtanH1 = N3.frac (2448190237421169072748409709470897752573092704677844788804963141126976738510705231440931631004048283) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G004082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082E2AtanH1_exact : hsum (-q11EdgeS002G004082E2AtanDown ^ 2) 1 5 = q11EdgeS002G004082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G004082E2AtanDown = N3.frac (124726913363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124726913363 : Int) * (124726913363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15556802917061307969769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanDown) = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E2AtanDown ^ 2) = (q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanDown) := pow_two q11EdgeS002G004082E2AtanDown
  have hBridge8 : (q11EdgeS002G004082E2AtanDown ^ 2) = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082E2AtanDown ^ 2)) = N3.frac (-15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082E2AtanH1 = N3.frac (2448190237421169072748409709470897752573092704677844788804963141126976738510705231440931631004048283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4f791e3ed8bd71a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082E2AtanH2 = N3.frac (1213282007113549946711520199163533463930214028010965453199160041688005610013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9b5adc81cbf6e99b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15556802917061307969769 : Int) * (1213282007113549946711520199163533463930214028010965453199160041688005610013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-18874789067482072417840361154934939793031018644089160483869915907687044765934603835589579407696997 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082E2AtanDown ^ 2)) * q11EdgeS002G004082E2AtanH2) = N3.frac (-18874789067482072417840361154934939793031018644089160483869915907687044765934603835589579407696997) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-18874789067482072417840361154934939793031018644089160483869915907687044765934603835589579407696997 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2448190237421169072748409709470897752573092704677844788804963141126976738510705231440931631004048283 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082E2AtanDown ^ 2)) * q11EdgeS002G004082E2AtanH2)) = N3.frac (2448190237421169072748409709470897752573092704677844788804963141126976738510705231440931631004048283) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2448190237421169072748409709470897752573092704677844788804963141126976738510705231440931631004048283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2448190237421169072748409709470897752573092704677844788804963141126976738510705231440931631004048283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082E2AtanDown ^ 2)) * q11EdgeS002G004082E2AtanH2)) = q11EdgeS002G004082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082E2AtanDown ^ 2) 1 4 q11EdgeS002G004082E2AtanH2 q11EdgeS002G004082E2AtanH1 q11EdgeS002G004082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_77e6899f0548f4d4 : q11EdgeS002G004082E2AtanH0 = N3.frac (8909409814544103603996212707648995462604381671437015715392979147122186247025406882041038723270864189172878457319319284191213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G004082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082E2AtanH0_exact : hsum (-q11EdgeS002G004082E2AtanDown ^ 2) 0 6 = q11EdgeS002G004082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G004082E2AtanDown = N3.frac (124726913363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124726913363 : Int) * (124726913363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15556802917061307969769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanDown) = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082E2AtanDown ^ 2) = (q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanDown) := pow_two q11EdgeS002G004082E2AtanDown
  have hBridge8 : (q11EdgeS002G004082E2AtanDown ^ 2) = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082E2AtanDown ^ 2)) = N3.frac (-15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082E2AtanH0 = N3.frac (8909409814544103603996212707648995462604381671437015715392979147122186247025406882041038723270864189172878457319319284191213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_77e6899f0548f4d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082E2AtanH1 = N3.frac (2448190237421169072748409709470897752573092704677844788804963141126976738510705231440931631004048283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4f791e3ed8bd71a4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15556802917061307969769 : Int) * (2448190237421169072748409709470897752573092704677844788804963141126976738510705231440931631004048283 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-38086013027034659161547223341440681948048900716243756565255523291157763262947857350682425844813396752526033566250780356627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082E2AtanDown ^ 2)) * q11EdgeS002G004082E2AtanH1) = N3.frac (-38086013027034659161547223341440681948048900716243756565255523291157763262947857350682425844813396752526033566250780356627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-38086013027034659161547223341440681948048900716243756565255523291157763262947857350682425844813396752526033566250780356627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8909409814544103603996212707648995462604381671437015715392979147122186247025406882041038723270864189172878457319319284191213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082E2AtanDown ^ 2)) * q11EdgeS002G004082E2AtanH1)) = N3.frac (8909409814544103603996212707648995462604381671437015715392979147122186247025406882041038723270864189172878457319319284191213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8909409814544103603996212707648995462604381671437015715392979147122186247025406882041038723270864189172878457319319284191213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8909409814544103603996212707648995462604381671437015715392979147122186247025406882041038723270864189172878457319319284191213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082E2AtanDown ^ 2)) * q11EdgeS002G004082E2AtanH1)) = q11EdgeS002G004082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082E2AtanDown ^ 2) 0 5 q11EdgeS002G004082E2AtanH1 q11EdgeS002G004082E2AtanH0 q11EdgeS002G004082E2AtanH1_exact hBridge33
theorem q11EdgeS002G004082E2AtanP0_exact : (q11EdgeS002G004082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G004082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G004082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d386f2d9fe60f5da : q11EdgeS002G004082E2AtanP1 = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G004082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082E2AtanP1_exact : (q11EdgeS002G004082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G004082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G004082E2AtanP1 = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d386f2d9fe60f5da
  have hBridge2 : q11EdgeS002G004082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082E2AtanDown = N3.frac (124726913363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124726913363 : Int) * (124726913363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15556802917061307969769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanDown) = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082E2AtanDown ^ 2) = (q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanDown) := pow_two q11EdgeS002G004082E2AtanDown
  have hBridge10 : (q11EdgeS002G004082E2AtanDown ^ 2) = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15556802917061307969769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15556802917061307969769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082E2AtanP0 * (q11EdgeS002G004082E2AtanDown ^ 2)) = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15556802917061307969769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15556802917061307969769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082E2AtanP0 * (q11EdgeS002G004082E2AtanDown ^ 2)) = q11EdgeS002G004082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082E2AtanDown ^ 2) 0 q11EdgeS002G004082E2AtanP0 q11EdgeS002G004082E2AtanP1 q11EdgeS002G004082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a5c6c1fa5ac1fa97 : q11EdgeS002G004082E2AtanP2 = N3.frac (242014117000287220894879212699503196617913361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G004082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082E2AtanP2_exact : (q11EdgeS002G004082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G004082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G004082E2AtanP2 = N3.frac (242014117000287220894879212699503196617913361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a5c6c1fa5ac1fa97
  have hBridge2 : q11EdgeS002G004082E2AtanP1 = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d386f2d9fe60f5da
  have hBridge3 : q11EdgeS002G004082E2AtanDown = N3.frac (124726913363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124726913363 : Int) * (124726913363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15556802917061307969769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanDown) = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082E2AtanDown ^ 2) = (q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanDown) := pow_two q11EdgeS002G004082E2AtanDown
  have hBridge10 : (q11EdgeS002G004082E2AtanDown ^ 2) = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15556802917061307969769 : Int) * (15556802917061307969769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (242014117000287220894879212699503196617913361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082E2AtanP1 * (q11EdgeS002G004082E2AtanDown ^ 2)) = N3.frac (242014117000287220894879212699503196617913361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (242014117000287220894879212699503196617913361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (242014117000287220894879212699503196617913361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082E2AtanP1 * (q11EdgeS002G004082E2AtanDown ^ 2)) = q11EdgeS002G004082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082E2AtanDown ^ 2) 1 q11EdgeS002G004082E2AtanP1 q11EdgeS002G004082E2AtanP2 q11EdgeS002G004082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dc08f9d374831dbb : q11EdgeS002G004082E2AtanP3 = N3.frac (3764965921320084922024005124389235053495466771717643932380049183609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G004082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082E2AtanP3_exact : (q11EdgeS002G004082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G004082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G004082E2AtanP3 = N3.frac (3764965921320084922024005124389235053495466771717643932380049183609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dc08f9d374831dbb
  have hBridge2 : q11EdgeS002G004082E2AtanP2 = N3.frac (242014117000287220894879212699503196617913361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a5c6c1fa5ac1fa97
  have hBridge3 : q11EdgeS002G004082E2AtanDown = N3.frac (124726913363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124726913363 : Int) * (124726913363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15556802917061307969769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanDown) = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082E2AtanDown ^ 2) = (q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanDown) := pow_two q11EdgeS002G004082E2AtanDown
  have hBridge10 : (q11EdgeS002G004082E2AtanDown ^ 2) = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (242014117000287220894879212699503196617913361 : Int) * (15556802917061307969769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3764965921320084922024005124389235053495466771717643932380049183609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082E2AtanP2 * (q11EdgeS002G004082E2AtanDown ^ 2)) = N3.frac (3764965921320084922024005124389235053495466771717643932380049183609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3764965921320084922024005124389235053495466771717643932380049183609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3764965921320084922024005124389235053495466771717643932380049183609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082E2AtanP2 * (q11EdgeS002G004082E2AtanDown ^ 2)) = q11EdgeS002G004082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082E2AtanDown ^ 2) 2 q11EdgeS002G004082E2AtanP2 q11EdgeS002G004082E2AtanP3 q11EdgeS002G004082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cc9ad2618742f935 : q11EdgeS002G004082E2AtanP4 = N3.frac (58570832827428712022516367462093360152075284827782351402236309230582222123020433702316321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G004082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082E2AtanP4_exact : (q11EdgeS002G004082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G004082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G004082E2AtanP4 = N3.frac (58570832827428712022516367462093360152075284827782351402236309230582222123020433702316321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cc9ad2618742f935
  have hBridge2 : q11EdgeS002G004082E2AtanP3 = N3.frac (3764965921320084922024005124389235053495466771717643932380049183609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dc08f9d374831dbb
  have hBridge3 : q11EdgeS002G004082E2AtanDown = N3.frac (124726913363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124726913363 : Int) * (124726913363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15556802917061307969769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanDown) = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082E2AtanDown ^ 2) = (q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanDown) := pow_two q11EdgeS002G004082E2AtanDown
  have hBridge10 : (q11EdgeS002G004082E2AtanDown ^ 2) = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3764965921320084922024005124389235053495466771717643932380049183609 : Int) * (15556802917061307969769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (58570832827428712022516367462093360152075284827782351402236309230582222123020433702316321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082E2AtanP3 * (q11EdgeS002G004082E2AtanDown ^ 2)) = N3.frac (58570832827428712022516367462093360152075284827782351402236309230582222123020433702316321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58570832827428712022516367462093360152075284827782351402236309230582222123020433702316321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (58570832827428712022516367462093360152075284827782351402236309230582222123020433702316321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082E2AtanP3 * (q11EdgeS002G004082E2AtanDown ^ 2)) = q11EdgeS002G004082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082E2AtanDown ^ 2) 3 q11EdgeS002G004082E2AtanP3 q11EdgeS002G004082E2AtanP4 q11EdgeS002G004082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_93b4c228298a3dbe : q11EdgeS002G004082E2AtanP5 = N3.frac (911174902984453203649764747285216912443810069590109387740262600532715577137048886394986631937899234753143299849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G004082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082E2AtanP5_exact : (q11EdgeS002G004082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G004082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G004082E2AtanP5 = N3.frac (911174902984453203649764747285216912443810069590109387740262600532715577137048886394986631937899234753143299849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_93b4c228298a3dbe
  have hBridge2 : q11EdgeS002G004082E2AtanP4 = N3.frac (58570832827428712022516367462093360152075284827782351402236309230582222123020433702316321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cc9ad2618742f935
  have hBridge3 : q11EdgeS002G004082E2AtanDown = N3.frac (124726913363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124726913363 : Int) * (124726913363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15556802917061307969769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanDown) = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082E2AtanDown ^ 2) = (q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanDown) := pow_two q11EdgeS002G004082E2AtanDown
  have hBridge10 : (q11EdgeS002G004082E2AtanDown ^ 2) = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58570832827428712022516367462093360152075284827782351402236309230582222123020433702316321 : Int) * (15556802917061307969769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (911174902984453203649764747285216912443810069590109387740262600532715577137048886394986631937899234753143299849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082E2AtanP4 * (q11EdgeS002G004082E2AtanDown ^ 2)) = N3.frac (911174902984453203649764747285216912443810069590109387740262600532715577137048886394986631937899234753143299849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (911174902984453203649764747285216912443810069590109387740262600532715577137048886394986631937899234753143299849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (911174902984453203649764747285216912443810069590109387740262600532715577137048886394986631937899234753143299849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082E2AtanP4 * (q11EdgeS002G004082E2AtanDown ^ 2)) = q11EdgeS002G004082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082E2AtanDown ^ 2) 4 q11EdgeS002G004082E2AtanP4 q11EdgeS002G004082E2AtanP5 q11EdgeS002G004082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_49f983693717d48e : q11EdgeS002G004082E2AtanP6 = N3.frac (14174968388701595887595097631816785272074122092482099345204409474878338563074561674539723230604495133883775318179542803137867394264881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G004082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082E2AtanP6_exact : (q11EdgeS002G004082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G004082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G004082E2AtanP6 = N3.frac (14174968388701595887595097631816785272074122092482099345204409474878338563074561674539723230604495133883775318179542803137867394264881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_49f983693717d48e
  have hBridge2 : q11EdgeS002G004082E2AtanP5 = N3.frac (911174902984453203649764747285216912443810069590109387740262600532715577137048886394986631937899234753143299849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_93b4c228298a3dbe
  have hBridge3 : q11EdgeS002G004082E2AtanDown = N3.frac (124726913363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124726913363 : Int) * (124726913363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15556802917061307969769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanDown) = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082E2AtanDown ^ 2) = (q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanDown) := pow_two q11EdgeS002G004082E2AtanDown
  have hBridge10 : (q11EdgeS002G004082E2AtanDown ^ 2) = N3.frac (15556802917061307969769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (911174902984453203649764747285216912443810069590109387740262600532715577137048886394986631937899234753143299849 : Int) * (15556802917061307969769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (14174968388701595887595097631816785272074122092482099345204409474878338563074561674539723230604495133883775318179542803137867394264881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082E2AtanP5 * (q11EdgeS002G004082E2AtanDown ^ 2)) = N3.frac (14174968388701595887595097631816785272074122092482099345204409474878338563074561674539723230604495133883775318179542803137867394264881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14174968388701595887595097631816785272074122092482099345204409474878338563074561674539723230604495133883775318179542803137867394264881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (14174968388701595887595097631816785272074122092482099345204409474878338563074561674539723230604495133883775318179542803137867394264881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082E2AtanP5 * (q11EdgeS002G004082E2AtanDown ^ 2)) = q11EdgeS002G004082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082E2AtanDown ^ 2) 5 q11EdgeS002G004082E2AtanP5 q11EdgeS002G004082E2AtanP6 q11EdgeS002G004082E2AtanP5_exact hBridge19
def q11EdgeS002G004082E2AtanSeries : QI := ⟨((1343410579491158670654007334718796000656380173663881315771349455860646463028068913971242176554048768727716419621868787650636993550721974934944571946733701424729 : Rat) / (3465 * 2 ^ 520)), ((1343410579502918009409713484283013245984014854208454808522463201099534799509477302210277998317049040736188284299579755485254669616517430922260334666291865983399 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS002G004082E2AtanShifted : QI := ⟨((405979727867415490210765550409756138992390458106084575359423991635007055480933022059986333659850916430679039764789970518240887172713056905412019057662935300835512173756382473 : Rat) / (330448150634765625 * 2 ^ 520)), ((405979727868536948147957768566243585585679544144043723790148358638818404369803280784686663334902906007884367164292048371216161047450504373255493484693229979474024690543788791 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS002G004082E2AtanPositive : QI := ⟨((1375664347397655123388424433577248603408892210773796780662757974182152145952096846339052255718934582568013850220158189660339932449451964504214027436738688800794046058082827529 : Rat) / (330448150634765625 * 2 ^ 520)), ((1375664347398776581331287800961916115791979147961509744624697673530733104588746907358979137196257670811554443054614896465579117504440409795080970760734729922897450248918827767 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS002G004082E2AtanValue : QI := ⟨((1333555938155 : Rat) / 1099511627776), ((1333555938157 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_371f6a0635ec3e72 : q11EdgeS002G004082E2AtanSeries.lo = N3.frac (1343410579491158670654007334718796000656380173663881315771349455860646463028068913971242176554048768727716419621868787650636993550721974934944571946733701424729) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3d7b25273cfe06bd : q11EdgeS002G004082E2AtanSeries.hi = N3.frac (1343410579502918009409713484283013245984014854208454808522463201099534799509477302210277998317049040736188284299579755485254669616517430922260334666291865983399) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082E2AtanSeries_exact : atser q11EdgeS002G004082E2AtanRatio = q11EdgeS002G004082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G004082E2AtanRatio q11EdgeS002G004082E2AtanDown q11EdgeS002G004082E2AtanUp q11EdgeS002G004082E2AtanH0 q11EdgeS002G004082E2AtanP6 q11EdgeS002G004082E2AtanSeries
    q11EdgeS002G004082E2AtanDown_exact q11EdgeS002G004082E2AtanUp_exact q11EdgeS002G004082E2AtanH0_exact q11EdgeS002G004082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082E2AtanDown = N3.frac (124726913363) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G004082E2AtanUp = N3.frac (31181728341) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G004082E2AtanH0 = N3.frac (8909409814544103603996212707648995462604381671437015715392979147122186247025406882041038723270864189172878457319319284191213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_77e6899f0548f4d4
  have hBridge7 : q11EdgeS002G004082E2AtanP6 = N3.frac (14174968388701595887595097631816785272074122092482099345204409474878338563074561674539723230604495133883775318179542803137867394264881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_49f983693717d48e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (124726913363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124726913363 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G004082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (124726913363 : Int) * (8909409814544103603996212707648995462604381671437015715392979147122186247025406882041038723270864189172878457319319284191213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1111243186054104307558131682967055904478236819077509790845089575581574554807888040636156597447933209705104853975395829585452599376879319 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanH0) = N3.frac (1111243186054104307558131682967055904478236819077509790845089575581574554807888040636156597447933209705104853975395829585452599376879319) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (124726913363 : Int) * (14174968388701595887595097631816785272074122092482099345204409474878338563074561674539723230604495133883775318179542803137867394264881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1768000054140847658331910828747138648919163409543299078657669410098726858921982764889516262285605334682276729821937594085926951029058375560504803 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanP6) = N3.frac (1768000054140847658331910828747138648919163409543299078657669410098726858921982764889516262285605334682276729821937594085926951029058375560504803) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1768000054140847658331910828747138648919163409543299078657669410098726858921982764889516262285605334682276729821937594085926951029058375560504803 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (136000004164680589102454679134395280686089493041792236819820723853748219917075597299193558637354256514021286909379814929686688540696798120038831 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanP6) / (13 : Rat)) = N3.frac (136000004164680589102454679134395280686089493041792236819820723853748219917075597299193558637354256514021286909379814929686688540696798120038831) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((1111243186054104307558131682967055904478236819077509790845089575581574554807888040636156597447933209705104853975395829585452599376879319 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (136000004164680589102454679134395280686089493041792236819820723853748219917075597299193558637354256514021286909379814929686688540696798120038831 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1343410579491158670654007334718796000656380173663881315771349455860646463028068913971242176554048768727716419621868787650636993550721974934944571946733701424729 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanH0) - ((q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanP6) / (13 : Rat))) = N3.frac (1343410579491158670654007334718796000656380173663881315771349455860646463028068913971242176554048768727716419621868787650636993550721974934944571946733701424729) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((1111243186054104307558131682967055904478236819077509790845089575581574554807888040636156597447933209705104853975395829585452599376879319 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (136000004164680589102454679134395280686089493041792236819820723853748219917075597299193558637354256514021286909379814929686688540696798120038831 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1343410579492101150682868571201276011582781532959035915958129076061807820644375389135267510443332180089073284619510955168918995668184703686531600757705570523559 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanH0) + ((q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanP6) / (13 : Rat))) = N3.frac (1343410579492101150682868571201276011582781532959035915958129076061807820644375389135267510443332180089073284619510955168918995668184703686531600757705570523559) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((31181728341 : Int) * 1099511627776 - (124726913363 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G004082E2AtanUp - q11EdgeS002G004082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((1343410579492101150682868571201276011582781532959035915958129076061807820644375389135267510443332180089073284619510955168918995668184703686531600757705570523559 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1343410579502918009409713484283013245984014854208454808522463201099534799509477302210277998317049040736188284299579755485254669616517430922260334666291865983399 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanH0) + ((q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G004082E2AtanUp - q11EdgeS002G004082E2AtanDown)) = N3.frac (1343410579502918009409713484283013245984014854208454808522463201099534799509477302210277998317049040736188284299579755485254669616517430922260334666291865983399) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G004082E2AtanSeries.lo = N3.frac (1343410579491158670654007334718796000656380173663881315771349455860646463028068913971242176554048768727716419621868787650636993550721974934944571946733701424729) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_371f6a0635ec3e72
  have hBridge52 : q11EdgeS002G004082E2AtanSeries.hi = N3.frac (1343410579502918009409713484283013245984014854208454808522463201099534799509477302210277998317049040736188284299579755485254669616517430922260334666291865983399) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d7b25273cfe06bd
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (1343410579491158670654007334718796000656380173663881315771349455860646463028068913971242176554048768727716419621868787650636993550721974934944571946733701424729 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1343410579491158670654007334718796000656380173663881315771349455860646463028068913971242176554048768727716419621868787650636993550721974934944571946733701424729 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanH0) - ((q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanP6) / (13 : Rat))) = q11EdgeS002G004082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (1343410579502918009409713484283013245984014854208454808522463201099534799509477302210277998317049040736188284299579755485254669616517430922260334666291865983399 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1343410579502918009409713484283013245984014854208454808522463201099534799509477302210277998317049040736188284299579755485254669616517430922260334666291865983399 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanH0) + ((q11EdgeS002G004082E2AtanDown * q11EdgeS002G004082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G004082E2AtanUp - q11EdgeS002G004082E2AtanDown)) = q11EdgeS002G004082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4d966b1b7b2692f9 : q11EdgeS002G004082E2AtanShifted.lo = N3.frac (405979727867415490210765550409756138992390458106084575359423991635007055480933022059986333659850916430679039764789970518240887172713056905412019057662935300835512173756382473) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1721687d688917b9 : q11EdgeS002G004082E2AtanShifted.hi = N3.frac (405979727868536948147957768566243585585679544144043723790148358638818404369803280784686663334902906007884367164292048371216161047450504373255493484693229979474024690543788791) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082E2AtanShifted_exact : atanS q11EdgeS002G004082E2AtanReduced = q11EdgeS002G004082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G004082E2AtanReduced q11EdgeS002G004082E2AtanRatio q11EdgeS002G004082E2AtanIndex q11EdgeS002G004082E2AtanSeries q11EdgeS002G004082E2AtanShifted
    q11EdgeS002G004082E2AtanIndex_exact q11EdgeS002G004082E2AtanRatio_exact q11EdgeS002G004082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G004082E2AtanSeries.lo = N3.frac (1343410579491158670654007334718796000656380173663881315771349455860646463028068913971242176554048768727716419621868787650636993550721974934944571946733701424729) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_371f6a0635ec3e72
  have hBridge9 : q11EdgeS002G004082E2AtanSeries.hi = N3.frac (1343410579502918009409713484283013245984014854208454808522463201099534799509477302210277998317049040736188284299579755485254669616517430922260334666291865983399) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d7b25273cfe06bd
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (1343410579491158670654007334718796000656380173663881315771349455860646463028068913971242176554048768727716419621868787650636993550721974934944571946733701424729 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (405979727867415490210765550409756138992390458106084575359423991635007055480933022059986333659850916430679039764789970518240887172713056905412019057662935300835512173756382473 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G004082E2AtanSeries.lo) = N3.frac (405979727867415490210765550409756138992390458106084575359423991635007055480933022059986333659850916430679039764789970518240887172713056905412019057662935300835512173756382473) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (1343410579502918009409713484283013245984014854208454808522463201099534799509477302210277998317049040736188284299579755485254669616517430922260334666291865983399 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (405979727868536948147957768566243585585679544144043723790148358638818404369803280784686663334902906007884367164292048371216161047450504373255493484693229979474024690543788791 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G004082E2AtanSeries.hi) = N3.frac (405979727868536948147957768566243585585679544144043723790148358638818404369803280784686663334902906007884367164292048371216161047450504373255493484693229979474024690543788791) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G004082E2AtanShifted.lo = N3.frac (405979727867415490210765550409756138992390458106084575359423991635007055480933022059986333659850916430679039764789970518240887172713056905412019057662935300835512173756382473) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d966b1b7b2692f9
  have hBridge21 : q11EdgeS002G004082E2AtanShifted.hi = N3.frac (405979727868536948147957768566243585585679544144043723790148358638818404369803280784686663334902906007884367164292048371216161047450504373255493484693229979474024690543788791) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1721687d688917b9
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (405979727867415490210765550409756138992390458106084575359423991635007055480933022059986333659850916430679039764789970518240887172713056905412019057662935300835512173756382473 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (405979727867415490210765550409756138992390458106084575359423991635007055480933022059986333659850916430679039764789970518240887172713056905412019057662935300835512173756382473 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G004082E2AtanSeries.lo) = q11EdgeS002G004082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (405979727868536948147957768566243585585679544144043723790148358638818404369803280784686663334902906007884367164292048371216161047450504373255493484693229979474024690543788791 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (405979727868536948147957768566243585585679544144043723790148358638818404369803280784686663334902906007884367164292048371216161047450504373255493484693229979474024690543788791 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G004082E2AtanSeries.hi) = q11EdgeS002G004082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G004082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f6e2fbc083076973 : q11EdgeS002G004082E2AtanPositive.lo = N3.frac (1375664347397655123388424433577248603408892210773796780662757974182152145952096846339052255718934582568013850220158189660339932449451964504214027436738688800794046058082827529) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2e32139e041909dd : q11EdgeS002G004082E2AtanPositive.hi = N3.frac (1375664347398776581331287800961916115791979147961509744624697673530733104588746907358979137196257670811554443054614896465579117504440409795080970760734729922897450248918827767) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082E2AtanPositive_exact : atanP q11EdgeS002G004082E2AtanMagnitude = q11EdgeS002G004082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G004082E2AtanMagnitude q11EdgeS002G004082E2AtanReduced q11EdgeS002G004082E2AtanShifted q11EdgeS002G004082E2AtanPositive
    q11EdgeS002G004082E2AtanReduced_exact q11EdgeS002G004082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082E2AtanMagnitude = N3.frac (79468578745100322761) (29724925930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt7 : (1 : Int) * 29724925930000000000 < (79468578745100322761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49743652815100322760 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G004082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G004082E2AtanShifted.lo = N3.frac (405979727867415490210765550409756138992390458106084575359423991635007055480933022059986333659850916430679039764789970518240887172713056905412019057662935300835512173756382473) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d966b1b7b2692f9
  have hBridge24 : q11EdgeS002G004082E2AtanShifted.hi = N3.frac (405979727868536948147957768566243585585679544144043723790148358638818404369803280784686663334902906007884367164292048371216161047450504373255493484693229979474024690543788791) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1721687d688917b9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (405979727868536948147957768566243585585679544144043723790148358638818404369803280784686663334902906007884367164292048371216161047450504373255493484693229979474024690543788791 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1375664347397655123388424433577248603408892210773796780662757974182152145952096846339052255718934582568013850220158189660339932449451964504214027436738688800794046058082827529 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082E2AtanShifted.hi) = N3.frac (1375664347397655123388424433577248603408892210773796780662757974182152145952096846339052255718934582568013850220158189660339932449451964504214027436738688800794046058082827529) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (405979727867415490210765550409756138992390458106084575359423991635007055480933022059986333659850916430679039764789970518240887172713056905412019057662935300835512173756382473 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1375664347398776581331287800961916115791979147961509744624697673530733104588746907358979137196257670811554443054614896465579117504440409795080970760734729922897450248918827767 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082E2AtanShifted.lo) = N3.frac (1375664347398776581331287800961916115791979147961509744624697673530733104588746907358979137196257670811554443054614896465579117504440409795080970760734729922897450248918827767) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G004082E2AtanPositive.lo = N3.frac (1375664347397655123388424433577248603408892210773796780662757974182152145952096846339052255718934582568013850220158189660339932449451964504214027436738688800794046058082827529) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6e2fbc083076973
  have hBridge46 : q11EdgeS002G004082E2AtanPositive.hi = N3.frac (1375664347398776581331287800961916115791979147961509744624697673530733104588746907358979137196257670811554443054614896465579117504440409795080970760734729922897450248918827767) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e32139e041909dd
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1375664347397655123388424433577248603408892210773796780662757974182152145952096846339052255718934582568013850220158189660339932449451964504214027436738688800794046058082827529 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1375664347397655123388424433577248603408892210773796780662757974182152145952096846339052255718934582568013850220158189660339932449451964504214027436738688800794046058082827529 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082E2AtanShifted.hi) = q11EdgeS002G004082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1375664347398776581331287800961916115791979147961509744624697673530733104588746907358979137196257670811554443054614896465579117504440409795080970760734729922897450248918827767 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1375664347398776581331287800961916115791979147961509744624697673530733104588746907358979137196257670811554443054614896465579117504440409795080970760734729922897450248918827767 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082E2AtanShifted.lo) = q11EdgeS002G004082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G004082E2AtanValue_exact : atanI q11EdgeS002G004082E2AtanArgument = q11EdgeS002G004082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G004082E2AtanArgument q11EdgeS002G004082E2AtanMagnitude q11EdgeS002G004082E2AtanPositive q11EdgeS002G004082E2AtanValue
    q11EdgeS002G004082E2AtanMagnitude_exact q11EdgeS002G004082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082E2AtanArgument = N3.frac (79468578745100322761) (29724925930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt7 : (0 : Int) * 29724925930000000000 ≤ (79468578745100322761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79468578745100322761 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G004082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082E2AtanPositive.lo = N3.frac (1375664347397655123388424433577248603408892210773796780662757974182152145952096846339052255718934582568013850220158189660339932449451964504214027436738688800794046058082827529) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6e2fbc083076973
  have hBridge10 : q11EdgeS002G004082E2AtanPositive.hi = N3.frac (1375664347398776581331287800961916115791979147961509744624697673530733104588746907358979137196257670811554443054614896465579117504440409795080970760734729922897450248918827767) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e32139e041909dd
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1333555938155 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1375664347397655123388424433577248603408892210773796780662757974182152145952096846339052255718934582568013850220158189660339932449451964504214027436738688800794046058082827529 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 70174765573794115892428969399294710954015927592024660288974934013324513188649508277499564571025661036645030272746981867006068213681080197054179271159462651765938243453845504 rfl
  have hInt13 : (1375664347397655123388424433577248603408892210773796780662757974182152145952096846339052255718934582568013850220158189660339932449451964504214027436738688800794046058082827529 : Int) * 1099511627776 < ((1333555938155 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1064055080062219042067141260551468395289050541361897289266985525031985847265570224989553522419900129416137205777452582737687711179468208495924155538559321348234061756546154495 rfl
  have hBridge14 : (rdn q11EdgeS002G004082E2AtanPositive.lo) = N3.frac (1333555938155) 1099511627776 := root129_rdn_cert (1333555938155 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1333555938157 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1375664347398776581331287800961916115791979147961509744624697673530733104588746907358979137196257670811554443054614896465579117504440409795080970760734729922897450248918827767 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 169000968177806433409343224321086803695498131088047651847311141269648476443962000641378863302705815529398194251460382092349839453166431900499179605188193508716702187957256191 rfl
  have hInt17 : (1375664347398776581331287800961916115791979147961509744624697673530733104588746907358979137196257670811554443054614896465579117504440409795080970760734729922897450248918827767 : Int) * 1099511627776 ≤ (1333555938157 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 965228877458206724550227005629676302547568337865874297708649317775661884010257732625674223688219974923384041798739182512343939939982856792479155204530590491283297812042743808 rfl
  have hBridge18 : (rup q11EdgeS002G004082E2AtanPositive.hi) = N3.frac (1333555938157) 1099511627776 := root129_rup_cert (1333555938157 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G004082E2AtanValue.lo = N3.frac (1333555938155) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G004082E2AtanValue.hi = N3.frac (1333555938157) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1333555938155 : Int) * 1099511627776 = (1333555938155 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G004082E2AtanPositive.lo) = q11EdgeS002G004082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1333555938157 : Int) * 1099511627776 = (1333555938157 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G004082E2AtanPositive.hi) = q11EdgeS002G004082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G004082E2 : EV := ⟨⟨((-612558893307 : Rat) / 1099511627776), ((-612558893235 : Rat) / 1099511627776)⟩, ⟨((-1894863378815 : Rat) / 2199023255552), ((-947431689229 : Rat) / 1099511627776)⟩, ⟨((1333555938155 : Rat) / 1099511627776), ((1333555938157 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G004082E2AtU_exact : edge q11EdgeS002G004082E2U q11EdgeS002G004082Y = q11EdgeS002G004082E2 := by
  refine q11Edge082_exact q11EdgeS002G004082E2U q11EdgeS002G004082Y q11EdgeS002G004082E2LogArgument q11EdgeS002G004082E2AtanArgument q11EdgeS002G004082E2LogValue q11EdgeS002G004082E2AtanValue q11EdgeS002G004082E2
    q11EdgeS002G004082E2LogArgument_exact q11EdgeS002G004082E2AtanArgument_exact q11EdgeS002G004082E2LogValue_exact q11EdgeS002G004082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082E2U = N3.frac (79468578745100322761) (200842443147102445000) := rfl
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
  have hInt18 : (0 : Int) * 200842443147102445000 ≤ (79468578745100322761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79468578745100322761 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G004082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40168488629420489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40168488629420488 rfl
  have hInt22 : (0 : Int) * 40168488629420489 ≤ (5944985186000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5944985186000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G004082E2LogValue.lo = N3.frac (-1894863378815) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G004082E2LogValue.hi = N3.frac (-947431689229) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1894863378815 : Int) * (2199023255552 : Int) = (-1894863378815 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082E2LogValue.lo) = N3.frac (-1894863378815) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-947431689229 : Int) * (1099511627776 : Int) = (-947431689229 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082E2LogValue.hi) = N3.frac (-947431689229) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G004082E2AtanValue.lo = N3.frac (1333555938155) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G004082E2AtanValue.hi = N3.frac (1333555938157) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1894863378815 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4093886634367 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4093886634367) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (441657203182358691039559024640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (79468578745100322761 : Int) * (-4093886634367 : Int) * (441657203182358691039559024640000 : Int) = (-325335352376707672739795694927287 : Int) * 200842443147102445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082E2LogValue.lo) - (1 : Rat))) = N3.frac (-325335352376707672739795694927287) (441657203182358691039559024640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5944985186000000 : Int) * (1333555938155 : Int) * (345044689986217727374655488 : Int) = (61937267945576618529921875 : Int) * 40168488629420489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G004082Y * q11EdgeS002G004082E2AtanValue.lo) = N3.frac (61937267945576618529921875) (345044689986217727374655488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (441657203182358691039559024640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (441657203182358691039559024640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-325335352376707672739795694927287 : Int) * 345044689986217727374655488 + (61937267945576618529921875 : Int) * 441657203182358691039559024640000) * (441657203182358691039559024640000 : Int) = (-246055649406369601021495694927287 : Int) * 441657203182358691039559024640000 * 345044689986217727374655488 := rfl
  have hBridge57 : ((q11EdgeS002G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082E2AtanValue.lo)) = N3.frac (-246055649406369601021495694927287) (441657203182358691039559024640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-947431689229 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2046943317005 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2046943317005) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (44165720318235869103955902464000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (79468578745100322761 : Int) * (-2046943317005 : Int) * (44165720318235869103955902464000 : Int) = (-32533535234833739012779487970161 : Int) * 200842443147102445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082E2LogValue.hi) - (1 : Rat))) = N3.frac (-32533535234833739012779487970161) (44165720318235869103955902464000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5944985186000000 : Int) * (1333555938157 : Int) * (345044689986217727374655488 : Int) = (61937267945669508923453125 : Int) * 40168488629420489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G004082Y * q11EdgeS002G004082E2AtanValue.hi) = N3.frac (61937267945669508923453125) (345044689986217727374655488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (44165720318235869103955902464000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (44165720318235869103955902464000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-32533535234833739012779487970161 : Int) * 345044689986217727374655488 + (61937267945669508923453125 : Int) * 44165720318235869103955902464000) * (44165720318235869103955902464000 : Int) = (-24605564937788041870577487970161 : Int) * 44165720318235869103955902464000 * 345044689986217727374655488 := rfl
  have hBridge77 : ((q11EdgeS002G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082E2AtanValue.hi)) = N3.frac (-24605564937788041870577487970161) (44165720318235869103955902464000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (441657203182358691039559024640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-612558893307 : Int) * 441657203182358691039559024640000 ≤ (-246055649406369601021495694927287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172270167277009595105108754956288 rfl
  have hInt80 : (-246055649406369601021495694927287 : Int) * 1099511627776 < ((-612558893307 : Int)+1) * 441657203182358691039559024640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269387035905349095934450269683711 rfl
  have hBridge81 : (rdn ((q11EdgeS002G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082E2AtanValue.lo))) = N3.frac (-612558893307) 1099511627776 := root129_rdn_cert (-612558893307 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (44165720318235869103955902464000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-612558893235 : Int)-1) * 44165720318235869103955902464000 < (-24605564937788041870577487970161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13879596329496923484626106712063 rfl
  have hInt84 : (-24605564937788041870577487970161 : Int) * 1099511627776 ≤ (-612558893235 : Int) * 44165720318235869103955902464000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30286123988738945619329795751936 rfl
  have hBridge85 : (rup ((q11EdgeS002G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082E2AtanValue.hi))) = N3.frac (-612558893235) 1099511627776 := root129_rup_cert (-612558893235 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G004082E2.g.lo = N3.frac (-612558893307) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-612558893307 : Int) * 1099511627776 = (-612558893307 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082E2AtanValue.lo))) = q11EdgeS002G004082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G004082E2.g.hi = N3.frac (-612558893235) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-612558893235 : Int) * 1099511627776 = (-612558893235 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082E2AtanValue.hi))) = q11EdgeS002G004082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G004082E2.l.lo = N3.frac (-1894863378815) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1894863378815 : Int) * 2199023255552 = (-1894863378815 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082E2LogValue.lo) = q11EdgeS002G004082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G004082E2.l.hi = N3.frac (-947431689229) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-947431689229 : Int) * 1099511627776 = (-947431689229 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082E2LogValue.hi) = q11EdgeS002G004082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G004082E2.a.lo = N3.frac (1333555938155) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1333555938155 : Int) * 1099511627776 = (1333555938155 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G004082E2AtanValue.lo = q11EdgeS002G004082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G004082E2.a.hi = N3.frac (1333555938157) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1333555938157 : Int) * 1099511627776 = (1333555938157 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G004082E2AtanValue.hi = q11EdgeS002G004082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G004082E2_exact : edge (q11EdgeS002G004082X - 2) q11EdgeS002G004082Y = q11EdgeS002G004082E2 := by
  rw [q11EdgeS002G004082E2U_exact]
  exact q11EdgeS002G004082E2AtU_exact

end Li2Lean.P0.Q11Data
end
