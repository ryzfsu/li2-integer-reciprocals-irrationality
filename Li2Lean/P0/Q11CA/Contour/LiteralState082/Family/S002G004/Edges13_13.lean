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
def q11EdgeS002G004082F04U : Rat := ((1384944459201266215261 : Rat) / 200842443147102445000)
def q11EdgeS002G004082F04LogArgument : Rat := ((1918954726293831726624654467003487189298121 : Rat) / 40337686969297077871785399324978025000000)
def q11EdgeS002G004082F04AtanArgument : Rat := ((1384944459201266215261 : Rat) / 29724925930000000000)
theorem q11EdgeS002G004082F04U_exact : q11EdgeS002G004082X + frequencyEdge 4 = q11EdgeS002G004082F04U := by
  have hBridge1 : q11EdgeS002G004082X = N3.frac (481153465039305212761) (200842443147102445000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481153465039305212761 : Int) * 2 + (9 : Int) * 200842443147102445000) * (200842443147102445000 : Int) = (1384944459201266215261 : Int) * 200842443147102445000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G004082X + frequencyEdge 4) = N3.frac (1384944459201266215261) (200842443147102445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G004082F04U = N3.frac (1384944459201266215261) (200842443147102445000) := rfl
  have hInt9 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1384944459201266215261 : Int) * 200842443147102445000 = (1384944459201266215261 : Int) * 200842443147102445000 := rfl
  have hBridge12 : (q11EdgeS002G004082X + frequencyEdge 4) = q11EdgeS002G004082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G004082F04LogArgument_exact : q11EdgeS002G004082F04U ^ 2 + q11EdgeS002G004082Y ^ 2 = q11EdgeS002G004082F04LogArgument := by
  have hBridge1 : q11EdgeS002G004082F04U = N3.frac (1384944459201266215261) (200842443147102445000) := rfl
  have hInt2 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1384944459201266215261 : Int) * (1384944459201266215261 : Int) * (40337686969297077871785399324978025000000 : Int) = (1918071155072287740259754467003487189298121 : Int) * 200842443147102445000 * 200842443147102445000 := rfl
  have hBridge6 : (q11EdgeS002G004082F04U * q11EdgeS002G004082F04U) = N3.frac (1918071155072287740259754467003487189298121) (40337686969297077871785399324978025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F04U ^ 2) = (q11EdgeS002G004082F04U * q11EdgeS002G004082F04U) := pow_two q11EdgeS002G004082F04U
  have hBridge8 : (q11EdgeS002G004082F04U ^ 2) = N3.frac (1918071155072287740259754467003487189298121) (40337686969297077871785399324978025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1918071155072287740259754467003487189298121 : Int) * 1613507478771883114871415972999121 + (35342848861759454596000000000000 : Int) * 40337686969297077871785399324978025000000) * (40337686969297077871785399324978025000000 : Int) = (1918954726293831726624654467003487189298121 : Int) * 40337686969297077871785399324978025000000 * 1613507478771883114871415972999121 := rfl
  have hBridge21 : ((q11EdgeS002G004082F04U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = N3.frac (1918954726293831726624654467003487189298121) (40337686969297077871785399324978025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G004082F04LogArgument = N3.frac (1918954726293831726624654467003487189298121) (40337686969297077871785399324978025000000) := rfl
  have hInt23 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1918954726293831726624654467003487189298121 : Int) * 40337686969297077871785399324978025000000 = (1918954726293831726624654467003487189298121 : Int) * 40337686969297077871785399324978025000000 := rfl
  have hBridge26 : ((q11EdgeS002G004082F04U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = q11EdgeS002G004082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G004082F04AtanArgument_exact : q11EdgeS002G004082F04U / q11EdgeS002G004082Y = q11EdgeS002G004082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G004082F04U = N3.frac (1384944459201266215261) (200842443147102445000) := rfl
  have hBridge2 : q11EdgeS002G004082Y = N3.frac (5944985186000000) (40168488629420489) := rfl
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5944985186000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1384944459201266215261 : Int) * 40168488629420489 * (29724925930000000000 : Int) = (1384944459201266215261 : Int) * 200842443147102445000 * (5944985186000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G004082F04U / q11EdgeS002G004082Y) = N3.frac (1384944459201266215261) (29724925930000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G004082F04AtanArgument = N3.frac (1384944459201266215261) (29724925930000000000) := rfl
  have hInt10 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1384944459201266215261 : Int) * 29724925930000000000 = (1384944459201266215261 : Int) * 29724925930000000000 := rfl
  have hBridge13 : (q11EdgeS002G004082F04U / q11EdgeS002G004082Y) = q11EdgeS002G004082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G004082F04LogK : Int := 6
def q11EdgeS002G004082F04LogDown : Rat := ((102160639481 : Rat) / 137438953472)
def q11EdgeS002G004082F04LogUp : Rat := ((817285115849 : Rat) / 1099511627776)
def q11EdgeS002G004082F04LogY : Rat := ((-35278313991 : Rat) / 239599592953)
theorem q11EdgeS002G004082F04LogK_exact : logRed q11EdgeS002G004082F04LogArgument = q11EdgeS002G004082F04LogK := by
  have hBridge1 : q11EdgeS002G004082F04LogArgument = N3.frac (1918954726293831726624654467003487189298121) (40337686969297077871785399324978025000000) := rfl
  have hInt2 : (40337686969297077871785399324978025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-13504922276748377273984074457246564931719 : Int) * 1918954726293831726624654467003487189298121 + (642459604858417894207543413515549120146556 : Int) * 40337686969297077871785399324978025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G004082F04LogArgument.num = (1918954726293831726624654467003487189298121 : Int) ∧ q11EdgeS002G004082F04LogArgument.den = (40337686969297077871785399324978025000000 : Nat) := N3.canonical hInt2 (-13504922276748377273984074457246564931719) (642459604858417894207543413515549120146556) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1918954726293831726624654467003487189298121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1918954726293831726624654467003487189298121 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1918954726293831726624654467003487189298121 = 140 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1918954726293831726624654467003487189298121 : Int) * 1 * (2581611966035012983794265556798593600000000 : Int) = (1918954726293831726624654467003487189298121 : Int) * 40337686969297077871785399324978025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS002G004082F04LogArgument / pow2z (6 : Int)) = N3.frac (1918954726293831726624654467003487189298121) (2581611966035012983794265556798593600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (1918954726293831726624654467003487189298121 : Int) * 3 ≤ (4 : Int) * 2581611966035012983794265556798593600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4569583685258556755303098826183912832105637 rfl
  have hBridge42 : (q11EdgeS002G004082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2581611966035012983794265556798593600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2581611966035012983794265556798593599999999 rfl
  have hInt45 : (2 : Int) * 2581611966035012983794265556798593600000000 ≤ (1918954726293831726624654467003487189298121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 593640246811469212285432287413274367894363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G004082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 134 = 6 := rfl
  have he : (Nat.log2 q11EdgeS002G004082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G004082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1918954726293831726624654467003487189298121 : Int) - (Nat.log2 40337686969297077871785399324978025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G004082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS002G004082F04LogDown_exact : rdn (q11EdgeS002G004082F04LogArgument / pow2z q11EdgeS002G004082F04LogK) = q11EdgeS002G004082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G004082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G004082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F04LogArgument = N3.frac (1918954726293831726624654467003487189298121) (40337686969297077871785399324978025000000) := rfl
  have hInt10 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2581611966035012983794265556798593600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1918954726293831726624654467003487189298121 : Int) * 1 * (2581611966035012983794265556798593600000000 : Int) = (1918954726293831726624654467003487189298121 : Int) * 40337686969297077871785399324978025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F04LogArgument / pow2z q11EdgeS002G004082F04LogK) = N3.frac (1918954726293831726624654467003487189298121) (2581611966035012983794265556798593600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2581611966035012983794265556798593600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (817285115848 : Int) * 2581611966035012983794265556798593600000000 ≤ (1918954726293831726624654467003487189298121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 270841724825999002339086194068694848208896 rfl
  have hInt18 : (1918954726293831726624654467003487189298121 : Int) * 1099511627776 < ((817285115848 : Int)+1) * 2581611966035012983794265556798593600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2310770241209013981455179362729898751791103 rfl
  have hBridge19 : (rdn (q11EdgeS002G004082F04LogArgument / pow2z q11EdgeS002G004082F04LogK)) = N3.frac (817285115848) 1099511627776 := root129_rdn_cert (817285115848 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082F04LogDown = N3.frac (102160639481) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817285115848 : Int) * 137438953472 = (102160639481 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G004082F04LogArgument / pow2z q11EdgeS002G004082F04LogK)) = q11EdgeS002G004082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082F04LogUp_exact : rup (q11EdgeS002G004082F04LogArgument / pow2z q11EdgeS002G004082F04LogK) = q11EdgeS002G004082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G004082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G004082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F04LogArgument = N3.frac (1918954726293831726624654467003487189298121) (40337686969297077871785399324978025000000) := rfl
  have hInt10 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2581611966035012983794265556798593600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1918954726293831726624654467003487189298121 : Int) * 1 * (2581611966035012983794265556798593600000000 : Int) = (1918954726293831726624654467003487189298121 : Int) * 40337686969297077871785399324978025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F04LogArgument / pow2z q11EdgeS002G004082F04LogK) = N3.frac (1918954726293831726624654467003487189298121) (2581611966035012983794265556798593600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2581611966035012983794265556798593600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((817285115849 : Int)-1) * 2581611966035012983794265556798593600000000 < (1918954726293831726624654467003487189298121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270841724825999002339086194068694848208895 rfl
  have hInt18 : (1918954726293831726624654467003487189298121 : Int) * 1099511627776 ≤ (817285115849 : Int) * 2581611966035012983794265556798593600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2310770241209013981455179362729898751791104 rfl
  have hBridge19 : (rup (q11EdgeS002G004082F04LogArgument / pow2z q11EdgeS002G004082F04LogK)) = N3.frac (817285115849) 1099511627776 := root129_rup_cert (817285115849 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082F04LogUp = N3.frac (817285115849) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817285115849 : Int) * 1099511627776 = (817285115849 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G004082F04LogArgument / pow2z q11EdgeS002G004082F04LogK)) = q11EdgeS002G004082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082F04LogY_exact : logCoordinate q11EdgeS002G004082F04LogDown = q11EdgeS002G004082F04LogY := by
  have hBridge1 : q11EdgeS002G004082F04LogDown = N3.frac (102160639481) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((102160639481 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-35278313991 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G004082F04LogDown - (1 : Rat)) = N3.frac (-35278313991) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((102160639481 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (239599592953 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G004082F04LogDown + (1 : Rat)) = N3.frac (239599592953) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-35278313991 : Int) * 137438953472 * (239599592953 : Int) = (-35278313991 : Int) * 137438953472 * (239599592953 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G004082F04LogDown - (1 : Rat)) / (q11EdgeS002G004082F04LogDown + (1 : Rat))) = N3.frac (-35278313991) (239599592953) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G004082F04LogDown = ((q11EdgeS002G004082F04LogDown - (1 : Rat)) / (q11EdgeS002G004082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G004082F04LogDown = N3.frac (-35278313991) (239599592953) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G004082F04LogY = N3.frac (-35278313991) (239599592953) := rfl
  have hInt23 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-35278313991 : Int) * 239599592953 = (-35278313991 : Int) * 239599592953 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G004082F04LogDown = q11EdgeS002G004082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G004082F04LogH0 : Rat := ((34545518612153775728852412396321415210641087372751080727506311651329149177472439979820706738820562872764517654945364 : Rat) / 34294418917870900250916169704817047373949200364504810670324632900940940386730168786516354426543394532578992638602695)
def q11EdgeS002G004082F04LogH1 : Rat := ((605273689483542102499963630425437069778900936846819127858019198572600296086748380654029692247 : Rat) / 1792142551217915854027919968767417958734434825819893337325404635894067561468053822270861310565)
def q11EdgeS002G004082F04LogH2 : Rat := ((2113957982848429329394642346924920868676684494240012689081536629430944 : Rat) / 10405887945977112135831966019290404378696629309226611961772669172013095)
def q11EdgeS002G004082F04LogH3 : Rat := ((5267790778145788743006664871299615646322508465 : Rat) / 36252418828171152708853100474368694018421960491)
def q11EdgeS002G004082F04LogH4 : Rat := ((642688649318104436995028 : Rat) / 5683388529381085438760691)
def q11EdgeS002G004082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082F04LogP1 : Rat := ((1244559438047586348081 : Rat) / 57407964943243287260209)
def q11EdgeS002G004082F04LogP2 : Rat := ((1548928194833323921250587937479686092382561 : Rat) / 3295674438924650246259372770397154001674723681)
def q11EdgeS002G004082F04LogP3 : Rat := ((1927733203737823959335401518534151569970864407419449270360215441 : Rat) / 189197962654129311560581200350734625067211441985938399304957621309329)
def q11EdgeS002G004082F04LogP4 : Rat := ((2399178552749619469413771548605646267816618792766798994908935498758564846229576918721 : Rat) / 10861470007381308206229817992529805810511726217090262650456997793297379160412447407702189761)
def q11EdgeS002G004082F04LogP5 : Rat := ((2985920311385887907287074919704851068627611265288365991911916527545106714251141079093870326489620951324401 : Rat) / 623534889415834550016657630996673588617258188445542012187720598198926188849639432482115535028061718774163502520049)
def q11EdgeS002G004082F04LogP6 : Rat := ((3716155304793294698303934836199175975366279476345736015469776395955292822510005004788425805421998029443134081670111303934824481 : Rat) / 35795869072473309691335161526465262535310315158428728213706829373228099020253309330574751012352759201536676592313386843186112988302430241)
theorem q11EdgeS002G004082F04LogH6_exact : hsum (q11EdgeS002G004082F04LogY ^ 2) 6 0 = q11EdgeS002G004082F04LogH6 := by
  have hBridge1 : q11EdgeS002G004082F04LogY = N3.frac (-35278313991) (239599592953) := rfl
  have hInt2 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35278313991 : Int) * (-35278313991 : Int) * (57407964943243287260209 : Int) = (1244559438047586348081 : Int) * 239599592953 * 239599592953 := rfl
  have hBridge6 : (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogY) = N3.frac (1244559438047586348081) (57407964943243287260209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F04LogY ^ 2) = (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogY) := pow_two q11EdgeS002G004082F04LogY
  have hBridge8 : (q11EdgeS002G004082F04LogY ^ 2) = N3.frac (1244559438047586348081) (57407964943243287260209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G004082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G004082F04LogH5_exact : hsum (q11EdgeS002G004082F04LogY ^ 2) 5 1 = q11EdgeS002G004082F04LogH5 := by
  have hBridge1 : q11EdgeS002G004082F04LogY = N3.frac (-35278313991) (239599592953) := rfl
  have hInt2 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35278313991 : Int) * (-35278313991 : Int) * (57407964943243287260209 : Int) = (1244559438047586348081 : Int) * 239599592953 * 239599592953 := rfl
  have hBridge6 : (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogY) = N3.frac (1244559438047586348081) (57407964943243287260209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F04LogY ^ 2) = (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogY) := pow_two q11EdgeS002G004082F04LogY
  have hBridge8 : (q11EdgeS002G004082F04LogY ^ 2) = N3.frac (1244559438047586348081) (57407964943243287260209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1244559438047586348081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 57407964943243287260209 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G004082F04LogY ^ 2) * q11EdgeS002G004082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082F04LogY ^ 2) * q11EdgeS002G004082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082F04LogY ^ 2) * q11EdgeS002G004082F04LogH6)) = q11EdgeS002G004082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F04LogY ^ 2) 5 0 q11EdgeS002G004082F04LogH6 q11EdgeS002G004082F04LogH5 q11EdgeS002G004082F04LogH6_exact hBridge32
theorem q11EdgeS002G004082F04LogH4_exact : hsum (q11EdgeS002G004082F04LogY ^ 2) 4 2 = q11EdgeS002G004082F04LogH4 := by
  have hBridge1 : q11EdgeS002G004082F04LogY = N3.frac (-35278313991) (239599592953) := rfl
  have hInt2 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35278313991 : Int) * (-35278313991 : Int) * (57407964943243287260209 : Int) = (1244559438047586348081 : Int) * 239599592953 * 239599592953 := rfl
  have hBridge6 : (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogY) = N3.frac (1244559438047586348081) (57407964943243287260209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F04LogY ^ 2) = (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogY) := pow_two q11EdgeS002G004082F04LogY
  have hBridge8 : (q11EdgeS002G004082F04LogY ^ 2) = N3.frac (1244559438047586348081) (57407964943243287260209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F04LogH4 = N3.frac (642688649318104436995028) (5683388529381085438760691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (631487614375676159862299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1244559438047586348081 : Int) * (1 : Int) * (631487614375676159862299 : Int) = (1244559438047586348081 : Int) * 57407964943243287260209 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G004082F04LogY ^ 2) * q11EdgeS002G004082F04LogH5) = N3.frac (1244559438047586348081) (631487614375676159862299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (631487614375676159862299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5683388529381085438760691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 631487614375676159862299 + (1244559438047586348081 : Int) * 9) * (5683388529381085438760691 : Int) = (642688649318104436995028 : Int) * 9 * 631487614375676159862299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082F04LogY ^ 2) * q11EdgeS002G004082F04LogH5)) = N3.frac (642688649318104436995028) (5683388529381085438760691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5683388529381085438760691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5683388529381085438760691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (642688649318104436995028 : Int) * 5683388529381085438760691 = (642688649318104436995028 : Int) * 5683388529381085438760691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082F04LogY ^ 2) * q11EdgeS002G004082F04LogH5)) = q11EdgeS002G004082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F04LogY ^ 2) 4 1 q11EdgeS002G004082F04LogH5 q11EdgeS002G004082F04LogH4 q11EdgeS002G004082F04LogH5_exact hBridge32
theorem q11EdgeS002G004082F04LogH3_exact : hsum (q11EdgeS002G004082F04LogY ^ 2) 3 3 = q11EdgeS002G004082F04LogH3 := by
  have hBridge1 : q11EdgeS002G004082F04LogY = N3.frac (-35278313991) (239599592953) := rfl
  have hInt2 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35278313991 : Int) * (-35278313991 : Int) * (57407964943243287260209 : Int) = (1244559438047586348081 : Int) * 239599592953 * 239599592953 := rfl
  have hBridge6 : (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogY) = N3.frac (1244559438047586348081) (57407964943243287260209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F04LogY ^ 2) = (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogY) := pow_two q11EdgeS002G004082F04LogY
  have hBridge8 : (q11EdgeS002G004082F04LogY ^ 2) = N3.frac (1244559438047586348081) (57407964943243287260209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F04LogH3 = N3.frac (5267790778145788743006664871299615646322508465) (36252418828171152708853100474368694018421960491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F04LogH4 = N3.frac (642688649318104436995028) (5683388529381085438760691) := rfl
  have hInt19 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5683388529381085438760691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36252418828171152708853100474368694018421960491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1244559438047586348081 : Int) * (642688649318104436995028 : Int) * (36252418828171152708853100474368694018421960491 : Int) = (88873802692766927456221946389802215119371252 : Int) * 57407964943243287260209 * 5683388529381085438760691 := rfl
  have hBridge23 : ((q11EdgeS002G004082F04LogY ^ 2) * q11EdgeS002G004082F04LogH4) = N3.frac (88873802692766927456221946389802215119371252) (36252418828171152708853100474368694018421960491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36252418828171152708853100474368694018421960491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36252418828171152708853100474368694018421960491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36252418828171152708853100474368694018421960491 + (88873802692766927456221946389802215119371252 : Int) * 7) * (36252418828171152708853100474368694018421960491 : Int) = (5267790778145788743006664871299615646322508465 : Int) * 7 * 36252418828171152708853100474368694018421960491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082F04LogY ^ 2) * q11EdgeS002G004082F04LogH4)) = N3.frac (5267790778145788743006664871299615646322508465) (36252418828171152708853100474368694018421960491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36252418828171152708853100474368694018421960491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36252418828171152708853100474368694018421960491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5267790778145788743006664871299615646322508465 : Int) * 36252418828171152708853100474368694018421960491 = (5267790778145788743006664871299615646322508465 : Int) * 36252418828171152708853100474368694018421960491 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082F04LogY ^ 2) * q11EdgeS002G004082F04LogH4)) = q11EdgeS002G004082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F04LogY ^ 2) 3 2 q11EdgeS002G004082F04LogH4 q11EdgeS002G004082F04LogH3 q11EdgeS002G004082F04LogH4_exact hBridge32
theorem q11EdgeS002G004082F04LogH2_exact : hsum (q11EdgeS002G004082F04LogY ^ 2) 2 4 = q11EdgeS002G004082F04LogH2 := by
  have hBridge1 : q11EdgeS002G004082F04LogY = N3.frac (-35278313991) (239599592953) := rfl
  have hInt2 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35278313991 : Int) * (-35278313991 : Int) * (57407964943243287260209 : Int) = (1244559438047586348081 : Int) * 239599592953 * 239599592953 := rfl
  have hBridge6 : (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogY) = N3.frac (1244559438047586348081) (57407964943243287260209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F04LogY ^ 2) = (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogY) := pow_two q11EdgeS002G004082F04LogY
  have hBridge8 : (q11EdgeS002G004082F04LogY ^ 2) = N3.frac (1244559438047586348081) (57407964943243287260209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F04LogH2 = N3.frac (2113957982848429329394642346924920868676684494240012689081536629430944) (10405887945977112135831966019290404378696629309226611961772669172013095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F04LogH3 = N3.frac (5267790778145788743006664871299615646322508465) (36252418828171152708853100474368694018421960491) := rfl
  have hInt19 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36252418828171152708853100474368694018421960491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2081177589195422427166393203858080875739325861845322392354533834402619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1244559438047586348081 : Int) * (5267790778145788743006664871299615646322508465 : Int) * (2081177589195422427166393203858080875739325861845322392354533834402619 : Int) = (6556078730601380445649828613367998587471726478938059345400559005665 : Int) * 57407964943243287260209 * 36252418828171152708853100474368694018421960491 := rfl
  have hBridge23 : ((q11EdgeS002G004082F04LogY ^ 2) * q11EdgeS002G004082F04LogH3) = N3.frac (6556078730601380445649828613367998587471726478938059345400559005665) (2081177589195422427166393203858080875739325861845322392354533834402619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2081177589195422427166393203858080875739325861845322392354533834402619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10405887945977112135831966019290404378696629309226611961772669172013095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2081177589195422427166393203858080875739325861845322392354533834402619 + (6556078730601380445649828613367998587471726478938059345400559005665 : Int) * 5) * (10405887945977112135831966019290404378696629309226611961772669172013095 : Int) = (2113957982848429329394642346924920868676684494240012689081536629430944 : Int) * 5 * 2081177589195422427166393203858080875739325861845322392354533834402619 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082F04LogY ^ 2) * q11EdgeS002G004082F04LogH3)) = N3.frac (2113957982848429329394642346924920868676684494240012689081536629430944) (10405887945977112135831966019290404378696629309226611961772669172013095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10405887945977112135831966019290404378696629309226611961772669172013095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10405887945977112135831966019290404378696629309226611961772669172013095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2113957982848429329394642346924920868676684494240012689081536629430944 : Int) * 10405887945977112135831966019290404378696629309226611961772669172013095 = (2113957982848429329394642346924920868676684494240012689081536629430944 : Int) * 10405887945977112135831966019290404378696629309226611961772669172013095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082F04LogY ^ 2) * q11EdgeS002G004082F04LogH3)) = q11EdgeS002G004082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F04LogY ^ 2) 2 3 q11EdgeS002G004082F04LogH3 q11EdgeS002G004082F04LogH2 q11EdgeS002G004082F04LogH3_exact hBridge32
theorem q11EdgeS002G004082F04LogH1_exact : hsum (q11EdgeS002G004082F04LogY ^ 2) 1 5 = q11EdgeS002G004082F04LogH1 := by
  have hBridge1 : q11EdgeS002G004082F04LogY = N3.frac (-35278313991) (239599592953) := rfl
  have hInt2 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35278313991 : Int) * (-35278313991 : Int) * (57407964943243287260209 : Int) = (1244559438047586348081 : Int) * 239599592953 * 239599592953 := rfl
  have hBridge6 : (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogY) = N3.frac (1244559438047586348081) (57407964943243287260209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F04LogY ^ 2) = (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogY) := pow_two q11EdgeS002G004082F04LogY
  have hBridge8 : (q11EdgeS002G004082F04LogY ^ 2) = N3.frac (1244559438047586348081) (57407964943243287260209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F04LogH1 = N3.frac (605273689483542102499963630425437069778900936846819127858019198572600296086748380654029692247) (1792142551217915854027919968767417958734434825819893337325404635894067561468053822270861310565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F04LogH2 = N3.frac (2113957982848429329394642346924920868676684494240012689081536629430944) (10405887945977112135831966019290404378696629309226611961772669172013095) := rfl
  have hInt19 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10405887945977112135831966019290404378696629309226611961772669172013095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (597380850405971951342639989589139319578144941939964445775134878631355853822684607423620436855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1244559438047586348081 : Int) * (2113957982848429329394642346924920868676684494240012689081536629430944 : Int) * (597380850405971951342639989589139319578144941939964445775134878631355853822684607423620436855 : Int) = (2630946359190050385774546945432583400251998302284894027628106647081480754687924410136418464 : Int) * 57407964943243287260209 * 10405887945977112135831966019290404378696629309226611961772669172013095 := rfl
  have hBridge23 : ((q11EdgeS002G004082F04LogY ^ 2) * q11EdgeS002G004082F04LogH2) = N3.frac (2630946359190050385774546945432583400251998302284894027628106647081480754687924410136418464) (597380850405971951342639989589139319578144941939964445775134878631355853822684607423620436855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (597380850405971951342639989589139319578144941939964445775134878631355853822684607423620436855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1792142551217915854027919968767417958734434825819893337325404635894067561468053822270861310565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 597380850405971951342639989589139319578144941939964445775134878631355853822684607423620436855 + (2630946359190050385774546945432583400251998302284894027628106647081480754687924410136418464 : Int) * 3) * (1792142551217915854027919968767417958734434825819893337325404635894067561468053822270861310565 : Int) = (605273689483542102499963630425437069778900936846819127858019198572600296086748380654029692247 : Int) * 3 * 597380850405971951342639989589139319578144941939964445775134878631355853822684607423620436855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082F04LogY ^ 2) * q11EdgeS002G004082F04LogH2)) = N3.frac (605273689483542102499963630425437069778900936846819127858019198572600296086748380654029692247) (1792142551217915854027919968767417958734434825819893337325404635894067561468053822270861310565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1792142551217915854027919968767417958734434825819893337325404635894067561468053822270861310565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1792142551217915854027919968767417958734434825819893337325404635894067561468053822270861310565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (605273689483542102499963630425437069778900936846819127858019198572600296086748380654029692247 : Int) * 1792142551217915854027919968767417958734434825819893337325404635894067561468053822270861310565 = (605273689483542102499963630425437069778900936846819127858019198572600296086748380654029692247 : Int) * 1792142551217915854027919968767417958734434825819893337325404635894067561468053822270861310565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082F04LogY ^ 2) * q11EdgeS002G004082F04LogH2)) = q11EdgeS002G004082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F04LogY ^ 2) 1 4 q11EdgeS002G004082F04LogH2 q11EdgeS002G004082F04LogH1 q11EdgeS002G004082F04LogH2_exact hBridge32
theorem q11EdgeS002G004082F04LogH0_exact : hsum (q11EdgeS002G004082F04LogY ^ 2) 0 6 = q11EdgeS002G004082F04LogH0 := by
  have hBridge1 : q11EdgeS002G004082F04LogY = N3.frac (-35278313991) (239599592953) := rfl
  have hInt2 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35278313991 : Int) * (-35278313991 : Int) * (57407964943243287260209 : Int) = (1244559438047586348081 : Int) * 239599592953 * 239599592953 := rfl
  have hBridge6 : (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogY) = N3.frac (1244559438047586348081) (57407964943243287260209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F04LogY ^ 2) = (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogY) := pow_two q11EdgeS002G004082F04LogY
  have hBridge8 : (q11EdgeS002G004082F04LogY ^ 2) = N3.frac (1244559438047586348081) (57407964943243287260209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F04LogH0 = N3.frac (34545518612153775728852412396321415210641087372751080727506311651329149177472439979820706738820562872764517654945364) (34294418917870900250916169704817047373949200364504810670324632900940940386730168786516354426543394532578992638602695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F04LogH1 = N3.frac (605273689483542102499963630425437069778900936846819127858019198572600296086748380654029692247) (1792142551217915854027919968767417958734434825819893337325404635894067561468053822270861310565) := rfl
  have hInt19 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1792142551217915854027919968767417958734434825819893337325404635894067561468053822270861310565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34294418917870900250916169704817047373949200364504810670324632900940940386730168786516354426543394532578992638602695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1244559438047586348081 : Int) * (605273689483542102499963630425437069778900936846819127858019198572600296086748380654029692247 : Int) * (34294418917870900250916169704817047373949200364504810670324632900940940386730168786516354426543394532578992638602695 : Int) = (251099694282875477936242691504367836691887008246270057181678750388208790742271193304352312277168340185525016342669 : Int) * 57407964943243287260209 * 1792142551217915854027919968767417958734434825819893337325404635894067561468053822270861310565 := rfl
  have hBridge23 : ((q11EdgeS002G004082F04LogY ^ 2) * q11EdgeS002G004082F04LogH1) = N3.frac (251099694282875477936242691504367836691887008246270057181678750388208790742271193304352312277168340185525016342669) (34294418917870900250916169704817047373949200364504810670324632900940940386730168786516354426543394532578992638602695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34294418917870900250916169704817047373949200364504810670324632900940940386730168786516354426543394532578992638602695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34294418917870900250916169704817047373949200364504810670324632900940940386730168786516354426543394532578992638602695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34294418917870900250916169704817047373949200364504810670324632900940940386730168786516354426543394532578992638602695 + (251099694282875477936242691504367836691887008246270057181678750388208790742271193304352312277168340185525016342669 : Int) * 1) * (34294418917870900250916169704817047373949200364504810670324632900940940386730168786516354426543394532578992638602695 : Int) = (34545518612153775728852412396321415210641087372751080727506311651329149177472439979820706738820562872764517654945364 : Int) * 1 * 34294418917870900250916169704817047373949200364504810670324632900940940386730168786516354426543394532578992638602695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082F04LogY ^ 2) * q11EdgeS002G004082F04LogH1)) = N3.frac (34545518612153775728852412396321415210641087372751080727506311651329149177472439979820706738820562872764517654945364) (34294418917870900250916169704817047373949200364504810670324632900940940386730168786516354426543394532578992638602695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34294418917870900250916169704817047373949200364504810670324632900940940386730168786516354426543394532578992638602695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34294418917870900250916169704817047373949200364504810670324632900940940386730168786516354426543394532578992638602695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34545518612153775728852412396321415210641087372751080727506311651329149177472439979820706738820562872764517654945364 : Int) * 34294418917870900250916169704817047373949200364504810670324632900940940386730168786516354426543394532578992638602695 = (34545518612153775728852412396321415210641087372751080727506311651329149177472439979820706738820562872764517654945364 : Int) * 34294418917870900250916169704817047373949200364504810670324632900940940386730168786516354426543394532578992638602695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082F04LogY ^ 2) * q11EdgeS002G004082F04LogH1)) = q11EdgeS002G004082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F04LogY ^ 2) 0 5 q11EdgeS002G004082F04LogH1 q11EdgeS002G004082F04LogH0 q11EdgeS002G004082F04LogH1_exact hBridge32
theorem q11EdgeS002G004082F04LogP0_exact : (q11EdgeS002G004082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G004082F04LogP0 := by
  have hBridge1 : q11EdgeS002G004082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G004082F04LogP1_exact : (q11EdgeS002G004082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G004082F04LogP1 := by
  have hBridge1 : q11EdgeS002G004082F04LogP1 = N3.frac (1244559438047586348081) (57407964943243287260209) := rfl
  have hBridge2 : q11EdgeS002G004082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082F04LogY = N3.frac (-35278313991) (239599592953) := rfl
  have hInt4 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35278313991 : Int) * (-35278313991 : Int) * (57407964943243287260209 : Int) = (1244559438047586348081 : Int) * 239599592953 * 239599592953 := rfl
  have hBridge8 : (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogY) = N3.frac (1244559438047586348081) (57407964943243287260209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F04LogY ^ 2) = (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogY) := pow_two q11EdgeS002G004082F04LogY
  have hBridge10 : (q11EdgeS002G004082F04LogY ^ 2) = N3.frac (1244559438047586348081) (57407964943243287260209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1244559438047586348081 : Int) * (57407964943243287260209 : Int) = (1244559438047586348081 : Int) * 1 * 57407964943243287260209 := rfl
  have hBridge15 : (q11EdgeS002G004082F04LogP0 * (q11EdgeS002G004082F04LogY ^ 2)) = N3.frac (1244559438047586348081) (57407964943243287260209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1244559438047586348081 : Int) * 57407964943243287260209 = (1244559438047586348081 : Int) * 57407964943243287260209 := rfl
  have hBridge19 : (q11EdgeS002G004082F04LogP0 * (q11EdgeS002G004082F04LogY ^ 2)) = q11EdgeS002G004082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F04LogY ^ 2) 0 q11EdgeS002G004082F04LogP0 q11EdgeS002G004082F04LogP1 q11EdgeS002G004082F04LogP0_exact hBridge19
theorem q11EdgeS002G004082F04LogP2_exact : (q11EdgeS002G004082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G004082F04LogP2 := by
  have hBridge1 : q11EdgeS002G004082F04LogP2 = N3.frac (1548928194833323921250587937479686092382561) (3295674438924650246259372770397154001674723681) := rfl
  have hBridge2 : q11EdgeS002G004082F04LogP1 = N3.frac (1244559438047586348081) (57407964943243287260209) := rfl
  have hBridge3 : q11EdgeS002G004082F04LogY = N3.frac (-35278313991) (239599592953) := rfl
  have hInt4 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35278313991 : Int) * (-35278313991 : Int) * (57407964943243287260209 : Int) = (1244559438047586348081 : Int) * 239599592953 * 239599592953 := rfl
  have hBridge8 : (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogY) = N3.frac (1244559438047586348081) (57407964943243287260209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F04LogY ^ 2) = (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogY) := pow_two q11EdgeS002G004082F04LogY
  have hBridge10 : (q11EdgeS002G004082F04LogY ^ 2) = N3.frac (1244559438047586348081) (57407964943243287260209) := hBridge9.trans hBridge8
  have hInt11 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3295674438924650246259372770397154001674723681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1244559438047586348081 : Int) * (1244559438047586348081 : Int) * (3295674438924650246259372770397154001674723681 : Int) = (1548928194833323921250587937479686092382561 : Int) * 57407964943243287260209 * 57407964943243287260209 := rfl
  have hBridge15 : (q11EdgeS002G004082F04LogP1 * (q11EdgeS002G004082F04LogY ^ 2)) = N3.frac (1548928194833323921250587937479686092382561) (3295674438924650246259372770397154001674723681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3295674438924650246259372770397154001674723681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3295674438924650246259372770397154001674723681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1548928194833323921250587937479686092382561 : Int) * 3295674438924650246259372770397154001674723681 = (1548928194833323921250587937479686092382561 : Int) * 3295674438924650246259372770397154001674723681 := rfl
  have hBridge19 : (q11EdgeS002G004082F04LogP1 * (q11EdgeS002G004082F04LogY ^ 2)) = q11EdgeS002G004082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F04LogY ^ 2) 1 q11EdgeS002G004082F04LogP1 q11EdgeS002G004082F04LogP2 q11EdgeS002G004082F04LogP1_exact hBridge19
theorem q11EdgeS002G004082F04LogP3_exact : (q11EdgeS002G004082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G004082F04LogP3 := by
  have hBridge1 : q11EdgeS002G004082F04LogP3 = N3.frac (1927733203737823959335401518534151569970864407419449270360215441) (189197962654129311560581200350734625067211441985938399304957621309329) := rfl
  have hBridge2 : q11EdgeS002G004082F04LogP2 = N3.frac (1548928194833323921250587937479686092382561) (3295674438924650246259372770397154001674723681) := rfl
  have hBridge3 : q11EdgeS002G004082F04LogY = N3.frac (-35278313991) (239599592953) := rfl
  have hInt4 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35278313991 : Int) * (-35278313991 : Int) * (57407964943243287260209 : Int) = (1244559438047586348081 : Int) * 239599592953 * 239599592953 := rfl
  have hBridge8 : (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogY) = N3.frac (1244559438047586348081) (57407964943243287260209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F04LogY ^ 2) = (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogY) := pow_two q11EdgeS002G004082F04LogY
  have hBridge10 : (q11EdgeS002G004082F04LogY ^ 2) = N3.frac (1244559438047586348081) (57407964943243287260209) := hBridge9.trans hBridge8
  have hInt11 : (3295674438924650246259372770397154001674723681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189197962654129311560581200350734625067211441985938399304957621309329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1548928194833323921250587937479686092382561 : Int) * (1244559438047586348081 : Int) * (189197962654129311560581200350734625067211441985938399304957621309329 : Int) = (1927733203737823959335401518534151569970864407419449270360215441 : Int) * 3295674438924650246259372770397154001674723681 * 57407964943243287260209 := rfl
  have hBridge15 : (q11EdgeS002G004082F04LogP2 * (q11EdgeS002G004082F04LogY ^ 2)) = N3.frac (1927733203737823959335401518534151569970864407419449270360215441) (189197962654129311560581200350734625067211441985938399304957621309329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189197962654129311560581200350734625067211441985938399304957621309329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (189197962654129311560581200350734625067211441985938399304957621309329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1927733203737823959335401518534151569970864407419449270360215441 : Int) * 189197962654129311560581200350734625067211441985938399304957621309329 = (1927733203737823959335401518534151569970864407419449270360215441 : Int) * 189197962654129311560581200350734625067211441985938399304957621309329 := rfl
  have hBridge19 : (q11EdgeS002G004082F04LogP2 * (q11EdgeS002G004082F04LogY ^ 2)) = q11EdgeS002G004082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F04LogY ^ 2) 2 q11EdgeS002G004082F04LogP2 q11EdgeS002G004082F04LogP3 q11EdgeS002G004082F04LogP2_exact hBridge19
theorem q11EdgeS002G004082F04LogP4_exact : (q11EdgeS002G004082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G004082F04LogP4 := by
  have hBridge1 : q11EdgeS002G004082F04LogP4 = N3.frac (2399178552749619469413771548605646267816618792766798994908935498758564846229576918721) (10861470007381308206229817992529805810511726217090262650456997793297379160412447407702189761) := rfl
  have hBridge2 : q11EdgeS002G004082F04LogP3 = N3.frac (1927733203737823959335401518534151569970864407419449270360215441) (189197962654129311560581200350734625067211441985938399304957621309329) := rfl
  have hBridge3 : q11EdgeS002G004082F04LogY = N3.frac (-35278313991) (239599592953) := rfl
  have hInt4 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35278313991 : Int) * (-35278313991 : Int) * (57407964943243287260209 : Int) = (1244559438047586348081 : Int) * 239599592953 * 239599592953 := rfl
  have hBridge8 : (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogY) = N3.frac (1244559438047586348081) (57407964943243287260209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F04LogY ^ 2) = (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogY) := pow_two q11EdgeS002G004082F04LogY
  have hBridge10 : (q11EdgeS002G004082F04LogY ^ 2) = N3.frac (1244559438047586348081) (57407964943243287260209) := hBridge9.trans hBridge8
  have hInt11 : (189197962654129311560581200350734625067211441985938399304957621309329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10861470007381308206229817992529805810511726217090262650456997793297379160412447407702189761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1927733203737823959335401518534151569970864407419449270360215441 : Int) * (1244559438047586348081 : Int) * (10861470007381308206229817992529805810511726217090262650456997793297379160412447407702189761 : Int) = (2399178552749619469413771548605646267816618792766798994908935498758564846229576918721 : Int) * 189197962654129311560581200350734625067211441985938399304957621309329 * 57407964943243287260209 := rfl
  have hBridge15 : (q11EdgeS002G004082F04LogP3 * (q11EdgeS002G004082F04LogY ^ 2)) = N3.frac (2399178552749619469413771548605646267816618792766798994908935498758564846229576918721) (10861470007381308206229817992529805810511726217090262650456997793297379160412447407702189761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10861470007381308206229817992529805810511726217090262650456997793297379160412447407702189761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10861470007381308206229817992529805810511726217090262650456997793297379160412447407702189761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2399178552749619469413771548605646267816618792766798994908935498758564846229576918721 : Int) * 10861470007381308206229817992529805810511726217090262650456997793297379160412447407702189761 = (2399178552749619469413771548605646267816618792766798994908935498758564846229576918721 : Int) * 10861470007381308206229817992529805810511726217090262650456997793297379160412447407702189761 := rfl
  have hBridge19 : (q11EdgeS002G004082F04LogP3 * (q11EdgeS002G004082F04LogY ^ 2)) = q11EdgeS002G004082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F04LogY ^ 2) 3 q11EdgeS002G004082F04LogP3 q11EdgeS002G004082F04LogP4 q11EdgeS002G004082F04LogP3_exact hBridge19
theorem q11EdgeS002G004082F04LogP5_exact : (q11EdgeS002G004082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G004082F04LogP5 := by
  have hBridge1 : q11EdgeS002G004082F04LogP5 = N3.frac (2985920311385887907287074919704851068627611265288365991911916527545106714251141079093870326489620951324401) (623534889415834550016657630996673588617258188445542012187720598198926188849639432482115535028061718774163502520049) := rfl
  have hBridge2 : q11EdgeS002G004082F04LogP4 = N3.frac (2399178552749619469413771548605646267816618792766798994908935498758564846229576918721) (10861470007381308206229817992529805810511726217090262650456997793297379160412447407702189761) := rfl
  have hBridge3 : q11EdgeS002G004082F04LogY = N3.frac (-35278313991) (239599592953) := rfl
  have hInt4 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35278313991 : Int) * (-35278313991 : Int) * (57407964943243287260209 : Int) = (1244559438047586348081 : Int) * 239599592953 * 239599592953 := rfl
  have hBridge8 : (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogY) = N3.frac (1244559438047586348081) (57407964943243287260209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F04LogY ^ 2) = (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogY) := pow_two q11EdgeS002G004082F04LogY
  have hBridge10 : (q11EdgeS002G004082F04LogY ^ 2) = N3.frac (1244559438047586348081) (57407964943243287260209) := hBridge9.trans hBridge8
  have hInt11 : (10861470007381308206229817992529805810511726217090262650456997793297379160412447407702189761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (623534889415834550016657630996673588617258188445542012187720598198926188849639432482115535028061718774163502520049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2399178552749619469413771548605646267816618792766798994908935498758564846229576918721 : Int) * (1244559438047586348081 : Int) * (623534889415834550016657630996673588617258188445542012187720598198926188849639432482115535028061718774163502520049 : Int) = (2985920311385887907287074919704851068627611265288365991911916527545106714251141079093870326489620951324401 : Int) * 10861470007381308206229817992529805810511726217090262650456997793297379160412447407702189761 * 57407964943243287260209 := rfl
  have hBridge15 : (q11EdgeS002G004082F04LogP4 * (q11EdgeS002G004082F04LogY ^ 2)) = N3.frac (2985920311385887907287074919704851068627611265288365991911916527545106714251141079093870326489620951324401) (623534889415834550016657630996673588617258188445542012187720598198926188849639432482115535028061718774163502520049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (623534889415834550016657630996673588617258188445542012187720598198926188849639432482115535028061718774163502520049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (623534889415834550016657630996673588617258188445542012187720598198926188849639432482115535028061718774163502520049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2985920311385887907287074919704851068627611265288365991911916527545106714251141079093870326489620951324401 : Int) * 623534889415834550016657630996673588617258188445542012187720598198926188849639432482115535028061718774163502520049 = (2985920311385887907287074919704851068627611265288365991911916527545106714251141079093870326489620951324401 : Int) * 623534889415834550016657630996673588617258188445542012187720598198926188849639432482115535028061718774163502520049 := rfl
  have hBridge19 : (q11EdgeS002G004082F04LogP4 * (q11EdgeS002G004082F04LogY ^ 2)) = q11EdgeS002G004082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F04LogY ^ 2) 4 q11EdgeS002G004082F04LogP4 q11EdgeS002G004082F04LogP5 q11EdgeS002G004082F04LogP4_exact hBridge19
theorem q11EdgeS002G004082F04LogP6_exact : (q11EdgeS002G004082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G004082F04LogP6 := by
  have hBridge1 : q11EdgeS002G004082F04LogP6 = N3.frac (3716155304793294698303934836199175975366279476345736015469776395955292822510005004788425805421998029443134081670111303934824481) (35795869072473309691335161526465262535310315158428728213706829373228099020253309330574751012352759201536676592313386843186112988302430241) := rfl
  have hBridge2 : q11EdgeS002G004082F04LogP5 = N3.frac (2985920311385887907287074919704851068627611265288365991911916527545106714251141079093870326489620951324401) (623534889415834550016657630996673588617258188445542012187720598198926188849639432482115535028061718774163502520049) := rfl
  have hBridge3 : q11EdgeS002G004082F04LogY = N3.frac (-35278313991) (239599592953) := rfl
  have hInt4 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35278313991 : Int) * (-35278313991 : Int) * (57407964943243287260209 : Int) = (1244559438047586348081 : Int) * 239599592953 * 239599592953 := rfl
  have hBridge8 : (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogY) = N3.frac (1244559438047586348081) (57407964943243287260209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F04LogY ^ 2) = (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogY) := pow_two q11EdgeS002G004082F04LogY
  have hBridge10 : (q11EdgeS002G004082F04LogY ^ 2) = N3.frac (1244559438047586348081) (57407964943243287260209) := hBridge9.trans hBridge8
  have hInt11 : (623534889415834550016657630996673588617258188445542012187720598198926188849639432482115535028061718774163502520049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35795869072473309691335161526465262535310315158428728213706829373228099020253309330574751012352759201536676592313386843186112988302430241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2985920311385887907287074919704851068627611265288365991911916527545106714251141079093870326489620951324401 : Int) * (1244559438047586348081 : Int) * (35795869072473309691335161526465262535310315158428728213706829373228099020253309330574751012352759201536676592313386843186112988302430241 : Int) = (3716155304793294698303934836199175975366279476345736015469776395955292822510005004788425805421998029443134081670111303934824481 : Int) * 623534889415834550016657630996673588617258188445542012187720598198926188849639432482115535028061718774163502520049 * 57407964943243287260209 := rfl
  have hBridge15 : (q11EdgeS002G004082F04LogP5 * (q11EdgeS002G004082F04LogY ^ 2)) = N3.frac (3716155304793294698303934836199175975366279476345736015469776395955292822510005004788425805421998029443134081670111303934824481) (35795869072473309691335161526465262535310315158428728213706829373228099020253309330574751012352759201536676592313386843186112988302430241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35795869072473309691335161526465262535310315158428728213706829373228099020253309330574751012352759201536676592313386843186112988302430241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35795869072473309691335161526465262535310315158428728213706829373228099020253309330574751012352759201536676592313386843186112988302430241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3716155304793294698303934836199175975366279476345736015469776395955292822510005004788425805421998029443134081670111303934824481 : Int) * 35795869072473309691335161526465262535310315158428728213706829373228099020253309330574751012352759201536676592313386843186112988302430241 = (3716155304793294698303934836199175975366279476345736015469776395955292822510005004788425805421998029443134081670111303934824481 : Int) * 35795869072473309691335161526465262535310315158428728213706829373228099020253309330574751012352759201536676592313386843186112988302430241 := rfl
  have hBridge19 : (q11EdgeS002G004082F04LogP5 * (q11EdgeS002G004082F04LogY ^ 2)) = q11EdgeS002G004082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F04LogY ^ 2) 5 q11EdgeS002G004082F04LogP5 q11EdgeS002G004082F04LogP6 q11EdgeS002G004082F04LogP5_exact hBridge19
def q11EdgeS002G004082F04LogPositive : QI := ⟨((530823558309 : Rat) / 137438953472), ((4246588466543 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G004082F04LogPositive_exact : logPos q11EdgeS002G004082F04LogArgument q11EdgeS002G004082F04LogK = q11EdgeS002G004082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G004082F04LogArgument q11EdgeS002G004082F04LogK q11EdgeS002G004082F04LogDown q11EdgeS002G004082F04LogUp q11EdgeS002G004082F04LogY q11EdgeS002G004082F04LogH0 q11EdgeS002G004082F04LogP6 q11EdgeS002G004082F04LogPositive
    q11EdgeS002G004082F04LogDown_exact q11EdgeS002G004082F04LogUp_exact q11EdgeS002G004082F04LogY_exact q11EdgeS002G004082F04LogH0_exact q11EdgeS002G004082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F04LogDown = N3.frac (102160639481) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G004082F04LogUp = N3.frac (817285115849) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G004082F04LogY = N3.frac (-35278313991) (239599592953) := rfl
  have hBridge7 : q11EdgeS002G004082F04LogH0 = N3.frac (34545518612153775728852412396321415210641087372751080727506311651329149177472439979820706738820562872764517654945364) (34294418917870900250916169704817047373949200364504810670324632900940940386730168786516354426543394532578992638602695) := rfl
  have hBridge8 : q11EdgeS002G004082F04LogP6 = N3.frac (3716155304793294698303934836199175975366279476345736015469776395955292822510005004788425805421998029443134081670111303934824481) (35795869072473309691335161526465262535310315158428728213706829373228099020253309330574751012352759201536676592313386843186112988302430241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (102160639481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102160639480 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G004082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (239599592953 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239599592952 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-35278313991 : Int) * 1 < (0 : Int) * 239599592953 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35278313990 rfl
  have hBridge16 : q11EdgeS002G004082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G004082F04LogY) = N3.frac (35278313991) (239599592953) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-35278313991) (239599592953))
  have hInt18 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (34294418917870900250916169704817047373949200364504810670324632900940940386730168786516354426543394532578992638602695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8216928813281530437523179826600034714133545983435191866020113119434600887353586843894304475477277068796812333527989156688808335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-35278313991 : Int) * (34545518612153775728852412396321415210641087372751080727506311651329149177472439979820706738820562872764517654945364 : Int) * (8216928813281530437523179826600034714133545983435191866020113119434600887353586843894304475477277068796812333527989156688808335 : Int) = (-1218707652581495448938650282615247619158479684741577883389556372869891437173752121357016596215641446032743636034825545141787724 : Int) * 239599592953 * 34294418917870900250916169704817047373949200364504810670324632900940940386730168786516354426543394532578992638602695 := rfl
  have hBridge22 : (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogH0) = N3.frac (-1218707652581495448938650282615247619158479684741577883389556372869891437173752121357016596215641446032743636034825545141787724) (8216928813281530437523179826600034714133545983435191866020113119434600887353586843894304475477277068796812333527989156688808335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8216928813281530437523179826600034714133545983435191866020113119434600887353586843894304475477277068796812333527989156688808335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8216928813281530437523179826600034714133545983435191866020113119434600887353586843894304475477277068796812333527989156688808335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1218707652581495448938650282615247619158479684741577883389556372869891437173752121357016596215641446032743636034825545141787724 : Int) * (8216928813281530437523179826600034714133545983435191866020113119434600887353586843894304475477277068796812333527989156688808335 : Int) = (-2437415305162990897877300565230495238316959369483155766779112745739782874347504242714033192431282892065487272069651090283575448 : Int) * 1 * 8216928813281530437523179826600034714133545983435191866020113119434600887353586843894304475477277068796812333527989156688808335 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogH0)) = N3.frac (-2437415305162990897877300565230495238316959369483155766779112745739782874347504242714033192431282892065487272069651090283575448) (8216928813281530437523179826600034714133545983435191866020113119434600887353586843894304475477277068796812333527989156688808335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (35795869072473309691335161526465262535310315158428728213706829373228099020253309330574751012352759201536676592313386843186112988302430241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8576675659163486659000614772837583040354632301501668987065623113101676640874671018556907260099045779534613003618690616240218313619528736204277691673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35278313991 : Int) * (3716155304793294698303934836199175975366279476345736015469776395955292822510005004788425805421998029443134081670111303934824481 : Int) * (8576675659163486659000614772837583040354632301501668987065623113101676640874671018556907260099045779534613003618690616240218313619528736204277691673 : Int) = (131099693681818157718161828302237683074435288599983932427740005067071162590856589297907544086284316741278147012271624260131171840191613671 : Int) * 239599592953 * 35795869072473309691335161526465262535310315158428728213706829373228099020253309330574751012352759201536676592313386843186112988302430241 := rfl
  have hBridge32 : ((-q11EdgeS002G004082F04LogY) * q11EdgeS002G004082F04LogP6) = N3.frac (131099693681818157718161828302237683074435288599983932427740005067071162590856589297907544086284316741278147012271624260131171840191613671) (8576675659163486659000614772837583040354632301501668987065623113101676640874671018556907260099045779534613003618690616240218313619528736204277691673) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (239599592953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-35278313991 : Int) * (-35278313991 : Int) * (57407964943243287260209 : Int) = (1244559438047586348081 : Int) * 239599592953 * 239599592953 := rfl
  have hBridge37 : (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogY) = N3.frac (1244559438047586348081) (57407964943243287260209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G004082F04LogY ^ 2) = (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogY) := pow_two q11EdgeS002G004082F04LogY
  have hBridge39 : (q11EdgeS002G004082F04LogY ^ 2) = N3.frac (1244559438047586348081) (57407964943243287260209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 57407964943243287260209 - (1244559438047586348081 : Int) * 1) * (57407964943243287260209 : Int) = (56163405505195700912128 : Int) * 1 * 57407964943243287260209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G004082F04LogY ^ 2)) = N3.frac (56163405505195700912128) (57407964943243287260209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8576675659163486659000614772837583040354632301501668987065623113101676640874671018556907260099045779534613003618690616240218313619528736204277691673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57407964943243287260209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8390740089957401530059353755379134841930321699305947133471391662540560154017080273221230740755803937482694713996710484645941695418374135971070345216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (56163405505195700912128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (131099693681818157718161828302237683074435288599983932427740005067071162590856589297907544086284316741278147012271624260131171840191613671 : Int) * 57407964943243287260209 * (8390740089957401530059353755379134841930321699305947133471391662540560154017080273221230740755803937482694713996710484645941695418374135971070345216 : Int) = (131099693681818157718161828302237683074435288599983932427740005067071162590856589297907544086284316741278147012271624260131171840191613671 : Int) * 8576675659163486659000614772837583040354632301501668987065623113101676640874671018556907260099045779534613003618690616240218313619528736204277691673 * (56163405505195700912128 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G004082F04LogY) * q11EdgeS002G004082F04LogP6) / ((1 : Rat) - (q11EdgeS002G004082F04LogY ^ 2))) = N3.frac (131099693681818157718161828302237683074435288599983932427740005067071162590856589297907544086284316741278147012271624260131171840191613671) (8390740089957401530059353755379134841930321699305947133471391662540560154017080273221230740755803937482694713996710484645941695418374135971070345216) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8390740089957401530059353755379134841930321699305947133471391662540560154017080273221230740755803937482694713996710484645941695418374135971070345216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4195370044978700765029676877689567420965160849652973566735695831270280077008540136610615370377901968741347356998355242322970847709187067985535172608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (131099693681818157718161828302237683074435288599983932427740005067071162590856589297907544086284316741278147012271624260131171840191613671 : Int) * (4195370044978700765029676877689567420965160849652973566735695831270280077008540136610615370377901968741347356998355242322970847709187067985535172608 : Int) = (131099693681818157718161828302237683074435288599983932427740005067071162590856589297907544086284316741278147012271624260131171840191613671 : Int) * 1 * 8390740089957401530059353755379134841930321699305947133471391662540560154017080273221230740755803937482694713996710484645941695418374135971070345216 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G004082F04LogY) * q11EdgeS002G004082F04LogP6) / ((1 : Rat) - (q11EdgeS002G004082F04LogY ^ 2)))) = N3.frac (131099693681818157718161828302237683074435288599983932427740005067071162590856589297907544086284316741278147012271624260131171840191613671) (4195370044978700765029676877689567420965160849652973566735695831270280077008540136610615370377901968741347356998355242322970847709187067985535172608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G004082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G004082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G004082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G004082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((817285115849 : Int) * 137438953472 - (102160639481 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS002G004082F04LogUp - q11EdgeS002G004082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (817285115848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (102160639481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (817285115848 : Int) = (1 : Int) * 1099511627776 * (102160639481 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G004082F04LogUp - q11EdgeS002G004082F04LogDown) / q11EdgeS002G004082F04LogDown) = N3.frac (1) (817285115848) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8216928813281530437523179826600034714133545983435191866020113119434600887353586843894304475477277068796812333527989156688808335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4195370044978700765029676877689567420965160849652973566735695831270280077008540136610615370377901968741347356998355242322970847709187067985535172608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (230745352473828542076632228272926208153083846730913546170463270719865404235469707513583845370784608280774104634909538327763396624005288739204434493440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2437415305162990897877300565230495238316959369483155766779112745739782874347504242714033192431282892065487272069651090283575448 : Int) * 4195370044978700765029676877689567420965160849652973566735695831270280077008540136610615370377901968741347356998355242322970847709187067985535172608 - (131099693681818157718161828302237683074435288599983932427740005067071162590856589297907544086284316741278147012271624260131171840191613671 : Int) * 8216928813281530437523179826600034714133545983435191866020113119434600887353586843894304475477277068796812333527989156688808335) * (230745352473828542076632228272926208153083846730913546170463270719865404235469707513583845370784608280774104634909538327763396624005288739204434493440 : Int) = (-68446772091430174309781008757613479197227582902889635513436059410819681472525498503948446478228576978979426663071544295932248606307837767885891868577 : Int) * 8216928813281530437523179826600034714133545983435191866020113119434600887353586843894304475477277068796812333527989156688808335 * 4195370044978700765029676877689567420965160849652973566735695831270280077008540136610615370377901968741347356998355242322970847709187067985535172608 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082F04LogY) * q11EdgeS002G004082F04LogP6) / ((1 : Rat) - (q11EdgeS002G004082F04LogY ^ 2))))) = N3.frac (-68446772091430174309781008757613479197227582902889635513436059410819681472525498503948446478228576978979426663071544295932248606307837767885891868577) (230745352473828542076632228272926208153083846730913546170463270719865404235469707513583845370784608280774104634909538327763396624005288739204434493440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G004082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (230745352473828542076632228272926208153083846730913546170463270719865404235469707513583845370784608280774104634909538327763396624005288739204434493440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (22005591628439764220870230510037060561474213288394312493368460723864117072627039672239670312002621486737642730227426369453754103088883279724544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-68446772091430174309781008757613479197227582902889635513436059410819681472525498503948446478228576978979426663071544295932248606307837767885891868577 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 230745352473828542076632228272926208153083846730913546170463270719865404235469707513583845370784608280774104634909538327763396624005288739204434493440) * (22005591628439764220870230510037060561474213288394312493368460723864117072627039672239670312002621486737642730227426369453754103088883279724544000000000000000000000 : Int) = (84991089904388442886233208190497586316373627088293315940915905975767955529836943106287716331082251823869696603797768648001457920938630552795331104723787721661244463 : Int) * 230745352473828542076632228272926208153083846730913546170463270719865404235469707513583845370784608280774104634909538327763396624005288739204434493440 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082F04LogY) * q11EdgeS002G004082F04LogP6) / ((1 : Rat) - (q11EdgeS002G004082F04LogY ^ 2))))) + ((q11EdgeS002G004082F04LogK : Rat) * L2.lo)) = N3.frac (84991089904388442886233208190497586316373627088293315940915905975767955529836943106287716331082251823869696603797768648001457920938630552795331104723787721661244463) (22005591628439764220870230510037060561474213288394312493368460723864117072627039672239670312002621486737642730227426369453754103088883279724544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8216928813281530437523179826600034714133545983435191866020113119434600887353586843894304475477277068796812333527989156688808335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4195370044978700765029676877689567420965160849652973566735695831270280077008540136610615370377901968741347356998355242322970847709187067985535172608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (230745352473828542076632228272926208153083846730913546170463270719865404235469707513583845370784608280774104634909538327763396624005288739204434493440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2437415305162990897877300565230495238316959369483155766779112745739782874347504242714033192431282892065487272069651090283575448 : Int) * 4195370044978700765029676877689567420965160849652973566735695831270280077008540136610615370377901968741347356998355242322970847709187067985535172608 + (131099693681818157718161828302237683074435288599983932427740005067071162590856589297907544086284316741278147012271624260131171840191613671 : Int) * 8216928813281530437523179826600034714133545983435191866020113119434600887353586843894304475477277068796812333527989156688808335) * (230745352473828542076632228272926208153083846730913546170463270719865404235469707513583845370784608280774104634909538327763396624005288739204434493440 : Int) = (-68446772077009208004781011408615678083981437764701753767437826843768280915147670618954221655458747129488151821530948124582369937693408865464814364767 : Int) * 8216928813281530437523179826600034714133545983435191866020113119434600887353586843894304475477277068796812333527989156688808335 * 4195370044978700765029676877689567420965160849652973566735695831270280077008540136610615370377901968741347356998355242322970847709187067985535172608 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082F04LogY) * q11EdgeS002G004082F04LogP6) / ((1 : Rat) - (q11EdgeS002G004082F04LogY ^ 2))))) = N3.frac (-68446772077009208004781011408615678083981437764701753767437826843768280915147670618954221655458747129488151821530948124582369937693408865464814364767) (230745352473828542076632228272926208153083846730913546170463270719865404235469707513583845370784608280774104634909538327763396624005288739204434493440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (230745352473828542076632228272926208153083846730913546170463270719865404235469707513583845370784608280774104634909538327763396624005288739204434493440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (817285115848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (230745352473828542076632228272926208153083846730913546170463270719865404235469707513583845370784608280774104634909538327763396624005288739204434493440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-68446772077009208004781011408615678083981437764701753767437826843768280915147670618954221655458747129488151821530948124582369937693408865464814364767 : Int) * 817285115848 + (1 : Int) * 230745352473828542076632228272926208153083846730913546170463270719865404235469707513583845370784608280774104634909538327763396624005288739204434493440) * (230745352473828542076632228272926208153083846730913546170463270719865404235469707513583845370784608280774104634909538327763396624005288739204434493440 : Int) = (-68446772076726876480568177299255753055204044964944407455634896389367948118938133396378251771596171969465421109518043716249952675864440453880516667487 : Int) * 230745352473828542076632228272926208153083846730913546170463270719865404235469707513583845370784608280774104634909538327763396624005288739204434493440 * 817285115848 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082F04LogY) * q11EdgeS002G004082F04LogP6) / ((1 : Rat) - (q11EdgeS002G004082F04LogY ^ 2))))) + ((q11EdgeS002G004082F04LogUp - q11EdgeS002G004082F04LogDown) / q11EdgeS002G004082F04LogDown)) = N3.frac (-68446772076726876480568177299255753055204044964944407455634896389367948118938133396378251771596171969465421109518043716249952675864440453880516667487) (230745352473828542076632228272926208153083846730913546170463270719865404235469707513583845370784608280774104634909538327763396624005288739204434493440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G004082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (230745352473828542076632228272926208153083846730913546170463270719865404235469707513583845370784608280774104634909538327763396624005288739204434493440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (22005591628439764220870230510037060561474213288394312493368460723864117072627039672239670312002621486737642730227426369453754103088883279724544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-68446772076726876480568177299255753055204044964944407455634896389367948118938133396378251771596171969465421109518043716249952675864440453880516667487 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 230745352473828542076632228272926208153083846730913546170463270719865404235469707513583845370784608280774104634909538327763396624005288739204434493440) * (22005591628439764220870230510037060561474213288394312493368460723864117072627039672239670312002621486737642730227426369453754103088883279724544000000000000000000000 : Int) = (84991089905790658636984446400527254875875592735760241114362529406195241165843312194640814926896501172948400353051824456008406445247107434201347986746076209327872977 : Int) * 230745352473828542076632228272926208153083846730913546170463270719865404235469707513583845370784608280774104634909538327763396624005288739204434493440 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082F04LogY) * q11EdgeS002G004082F04LogP6) / ((1 : Rat) - (q11EdgeS002G004082F04LogY ^ 2))))) + ((q11EdgeS002G004082F04LogUp - q11EdgeS002G004082F04LogDown) / q11EdgeS002G004082F04LogDown)) + ((q11EdgeS002G004082F04LogK : Rat) * L2.hi)) = N3.frac (84991089905790658636984446400527254875875592735760241114362529406195241165843312194640814926896501172948400353051824456008406445247107434201347986746076209327872977) (22005591628439764220870230510037060561474213288394312493368460723864117072627039672239670312002621486737642730227426369453754103088883279724544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (22005591628439764220870230510037060561474213288394312493368460723864117072627039672239670312002621486737642730227426369453754103088883279724544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4246588466472 : Int) * 22005591628439764220870230510037060561474213288394312493368460723864117072627039672239670312002621486737642730227426369453754103088883279724544000000000000000000000 ≤ (84991089904388442886233208190497586316373627088293315940915905975767955529836943106287716331082251823869696603797768648001457920938630552795331104723787721661244463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5397478913716239745269212477659749311543317476774524741106422715063600516941703891907091997432036208237803626829626912803747747828094388247392712037314366997004288 rfl
  have hInt115 : (84991089904388442886233208190497586316373627088293315940915905975767955529836943106287716331082251823869696603797768648001457920938630552795331104723787721661244463 : Int) * 1099511627776 < ((4246588466472 : Int)+1) * 22005591628439764220870230510037060561474213288394312493368460723864117072627039672239670312002621486737642730227426369453754103088883279724544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16608112714723524475601018032377311249930895811619787752262038008800516555685335780332578314570585278499839103397799456650006355260788891477151287962685633002995711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082F04LogY) * q11EdgeS002G004082F04LogP6) / ((1 : Rat) - (q11EdgeS002G004082F04LogY ^ 2))))) + ((q11EdgeS002G004082F04LogK : Rat) * L2.lo))) = N3.frac (4246588466472) 1099511627776 := root129_rdn_cert (4246588466472 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (22005591628439764220870230510037060561474213288394312493368460723864117072627039672239670312002621486737642730227426369453754103088883279724544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4246588466543 : Int)-1) * 22005591628439764220870230510037060561474213288394312493368460723864117072627039672239670312002621486737642730227426369453754103088883279724544000000000000000000000 < (84991089905790658636984446400527254875875592735760241114362529406195241165843312194640814926896501172948400353051824456008406445247107434201347986746076209327872977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6758587524572563441602523886840870926341055867060710445320088895241717671613526972275372098322537415003859742576687332095481161599994320391878499037331829033009151 rfl
  have hInt119 : (84991089905790658636984446400527254875875592735760241114362529406195241165843312194640814926896501172948400353051824456008406445247107434201347986746076209327872977 : Int) * 1099511627776 ≤ (4246588466543 : Int) * 22005591628439764220870230510037060561474213288394312493368460723864117072627039672239670312002621486737642730227426369453754103088883279724544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15247004103867200779267706623196189635133157421333602048048371828622399401013512699964298213680084071733782987650739037358272941488888959332665500962668170966990848 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082F04LogY) * q11EdgeS002G004082F04LogP6) / ((1 : Rat) - (q11EdgeS002G004082F04LogY ^ 2))))) + ((q11EdgeS002G004082F04LogUp - q11EdgeS002G004082F04LogDown) / q11EdgeS002G004082F04LogDown)) + ((q11EdgeS002G004082F04LogK : Rat) * L2.hi))) = N3.frac (4246588466543) 1099511627776 := root129_rup_cert (4246588466543 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G004082F04LogPositive.lo = N3.frac (530823558309) (137438953472) := rfl
  have hBridge122 : q11EdgeS002G004082F04LogPositive.hi = N3.frac (4246588466543) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4246588466472 : Int) * 137438953472 = (530823558309 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082F04LogY) * q11EdgeS002G004082F04LogP6) / ((1 : Rat) - (q11EdgeS002G004082F04LogY ^ 2))))) + ((q11EdgeS002G004082F04LogK : Rat) * L2.lo))) = q11EdgeS002G004082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4246588466543 : Int) * 1099511627776 = (4246588466543 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G004082F04LogY * q11EdgeS002G004082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082F04LogY) * q11EdgeS002G004082F04LogP6) / ((1 : Rat) - (q11EdgeS002G004082F04LogY ^ 2))))) + ((q11EdgeS002G004082F04LogUp - q11EdgeS002G004082F04LogDown) / q11EdgeS002G004082F04LogDown)) + ((q11EdgeS002G004082F04LogK : Rat) * L2.hi))) = q11EdgeS002G004082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G004082F04LogValue : QI := ⟨((530823558309 : Rat) / 137438953472), ((4246588466543 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G004082F04LogValue_exact : logI q11EdgeS002G004082F04LogArgument = q11EdgeS002G004082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G004082F04LogArgument q11EdgeS002G004082F04LogK q11EdgeS002G004082F04LogPositive q11EdgeS002G004082F04LogValue q11EdgeS002G004082F04LogK_exact q11EdgeS002G004082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F04LogArgument = N3.frac (1918954726293831726624654467003487189298121) (40337686969297077871785399324978025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40337686969297077871785399324978025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40337686969297077871785399324978024999999 rfl
  have hInt7 : (0 : Int) * 40337686969297077871785399324978025000000 < (1918954726293831726624654467003487189298121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918954726293831726624654467003487189298120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G004082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082F04LogPositive.lo = N3.frac (530823558309) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G004082F04LogPositive.hi = N3.frac (4246588466543) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G004082F04LogValue.lo = N3.frac (530823558309) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G004082F04LogValue.hi = N3.frac (4246588466543) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (530823558309 : Int) * 137438953472 = (530823558309 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G004082F04LogPositive.lo = q11EdgeS002G004082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4246588466543 : Int) * 1099511627776 = (4246588466543 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G004082F04LogPositive.hi = q11EdgeS002G004082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G004082F04AtanMagnitude : Rat := ((1384944459201266215261 : Rat) / 29724925930000000000)
def q11EdgeS002G004082F04AtanReduced : Rat := ((29724925930000000000 : Rat) / 1384944459201266215261)
def q11EdgeS002G004082F04AtanRatio : Rat := ((29724925930000000000 : Rat) / 1384944459201266215261)
def q11EdgeS002G004082F04AtanDown : Rat := ((23598709303 : Rat) / 1099511627776)
def q11EdgeS002G004082F04AtanUp : Rat := ((2949838663 : Rat) / 137438953472)
def q11EdgeS002G004082F04AtanIndex : Nat := 0
theorem q11EdgeS002G004082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G004082F04AtanArgument = q11EdgeS002G004082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G004082F04AtanArgument = N3.frac (1384944459201266215261) (29724925930000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt5 : (0 : Int) * 29724925930000000000 ≤ (1384944459201266215261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1384944459201266215261 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G004082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G004082F04AtanMagnitude = N3.frac (1384944459201266215261) (29724925930000000000) := rfl
  have hInt8 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1384944459201266215261 : Int) * 29724925930000000000 = (1384944459201266215261 : Int) * 29724925930000000000 := rfl
  have hBridge11 : q11EdgeS002G004082F04AtanArgument = q11EdgeS002G004082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G004082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G004082F04AtanMagnitude = q11EdgeS002G004082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G004082F04AtanMagnitude = N3.frac (1384944459201266215261) (29724925930000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt5 : (1 : Int) * 29724925930000000000 < (1384944459201266215261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1355219533271266215260 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G004082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1384944459201266215261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1384944459201266215261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 29724925930000000000 * (1384944459201266215261 : Int) = (29724925930000000000 : Int) * 1 * (1384944459201266215261 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G004082F04AtanMagnitude) = N3.frac (29724925930000000000) (1384944459201266215261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G004082F04AtanReduced = N3.frac (29724925930000000000) (1384944459201266215261) := rfl
  have hInt14 : (1384944459201266215261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1384944459201266215261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29724925930000000000 : Int) * 1384944459201266215261 = (29724925930000000000 : Int) * 1384944459201266215261 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G004082F04AtanMagnitude) = q11EdgeS002G004082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G004082F04AtanIndex_exact : atIdx q11EdgeS002G004082F04AtanReduced = q11EdgeS002G004082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G004082F04AtanReduced = N3.frac (29724925930000000000) (1384944459201266215261) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1384944459201266215261 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1384944459201266215260 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (29724925930000000000 : Int) * 8 < (1 : Int) * 1384944459201266215261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1147145051761266215260 rfl
  have hBridge13 : q11EdgeS002G004082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G004082F04AtanIndex]
theorem q11EdgeS002G004082F04AtanRatio_exact : (q11EdgeS002G004082F04AtanReduced - (q11EdgeS002G004082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G004082F04AtanReduced * ((q11EdgeS002G004082F04AtanIndex : Rat) / 4)) = q11EdgeS002G004082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G004082F04AtanReduced = N3.frac (29724925930000000000) (1384944459201266215261) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G004082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G004082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G004082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G004082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1384944459201266215261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1384944459201266215261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((29724925930000000000 : Int) * 1 - (0 : Int) * 1384944459201266215261) * (1384944459201266215261 : Int) = (29724925930000000000 : Int) * 1384944459201266215261 * 1 := rfl
  have hBridge16 : (q11EdgeS002G004082F04AtanReduced - ((q11EdgeS002G004082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (29724925930000000000) (1384944459201266215261) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1384944459201266215261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29724925930000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1384944459201266215261 * 1 := rfl
  have hBridge22 : (q11EdgeS002G004082F04AtanReduced * ((q11EdgeS002G004082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G004082F04AtanReduced * ((q11EdgeS002G004082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1384944459201266215261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1384944459201266215261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (29724925930000000000 : Int) * 1 * (1384944459201266215261 : Int) = (29724925930000000000 : Int) * 1384944459201266215261 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082F04AtanReduced - ((q11EdgeS002G004082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082F04AtanReduced * ((q11EdgeS002G004082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (29724925930000000000) (1384944459201266215261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G004082F04AtanRatio = N3.frac (29724925930000000000) (1384944459201266215261) := rfl
  have hInt35 : (1384944459201266215261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1384944459201266215261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (29724925930000000000 : Int) * 1384944459201266215261 = (29724925930000000000 : Int) * 1384944459201266215261 := rfl
  have hBridge38 : ((q11EdgeS002G004082F04AtanReduced - ((q11EdgeS002G004082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082F04AtanReduced * ((q11EdgeS002G004082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G004082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G004082F04AtanDown_exact : rdn q11EdgeS002G004082F04AtanRatio = q11EdgeS002G004082F04AtanDown := by
  have hBridge1 : q11EdgeS002G004082F04AtanRatio = N3.frac (29724925930000000000) (1384944459201266215261) := rfl
  have hInt2 : 0 < (1384944459201266215261 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (23598709303 : Int) * 1384944459201266215261 ≤ (29724925930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1324105648220638726917 rfl
  have hInt4 : (29724925930000000000 : Int) * 1099511627776 < ((23598709303 : Int)+1) * 1384944459201266215261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60838810980627488343 rfl
  have hBridge5 : (rdn q11EdgeS002G004082F04AtanRatio) = N3.frac (23598709303) 1099511627776 := root129_rdn_cert (23598709303 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082F04AtanDown = N3.frac (23598709303) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23598709303 : Int) * 1099511627776 = (23598709303 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G004082F04AtanRatio) = q11EdgeS002G004082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G004082F04AtanUp_exact : rup q11EdgeS002G004082F04AtanRatio = q11EdgeS002G004082F04AtanUp := by
  have hBridge1 : q11EdgeS002G004082F04AtanRatio = N3.frac (29724925930000000000) (1384944459201266215261) := rfl
  have hInt2 : 0 < (1384944459201266215261 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((23598709304 : Int)-1) * 1384944459201266215261 < (29724925930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1324105648220638726916 rfl
  have hInt4 : (29724925930000000000 : Int) * 1099511627776 ≤ (23598709304 : Int) * 1384944459201266215261 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60838810980627488344 rfl
  have hBridge5 : (rup q11EdgeS002G004082F04AtanRatio) = N3.frac (23598709304) 1099511627776 := root129_rup_cert (23598709304 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082F04AtanUp = N3.frac (2949838663) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23598709304 : Int) * 137438953472 = (2949838663 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G004082F04AtanRatio) = q11EdgeS002G004082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G004082F04AtanH0 : Rat := ((8946122300939782924439407149262034155453358997422496105029244315424962315323357645690736205802540167991574922416169824305173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G004082F04AtanH1 : Rat := ((2466383369608713620956096277336874370061573492189845843576484354241870222071379677105257744158746363 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G004082F04AtanH2 : Rat := ((1224022275271290893568721594799412447207109377746764889717142871790087802613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G004082F04AtanH3 : Rat := ((144636841409184536848921127470767849030772356755359 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G004082F04AtanH4 : Rat := ((13293171924034013433055655 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G004082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082F04AtanP1 : Rat := ((556899080767498745809 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G004082F04AtanP2 : Rat := ((310136586159685091473426236258387995064481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G004082F04AtanP3 : Rat := ((172714779744698801438310090924408992914842116645571249583510129 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G004082F04AtanP4 : Rat := ((96184702074783774234831573710888237766914748591873406634233990240474257615347799361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G004082F04AtanP5 : Rat := ((53565172169342813278714274204642487060676536382722852050758194071123940342671722373295291038895671628049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G004082F04AtanP6 : Rat := ((29830395142259819378541523838614009381131497113428636758817298146070754499926210887698248753607224532400654905846312645596641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G004082F04AtanH6_exact : hsum (-q11EdgeS002G004082F04AtanDown ^ 2) 6 0 = q11EdgeS002G004082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G004082F04AtanDown = N3.frac (23598709303) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23598709303 : Int) * (23598709303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (556899080767498745809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanDown) = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F04AtanDown ^ 2) = (q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanDown) := pow_two q11EdgeS002G004082F04AtanDown
  have hBridge8 : (q11EdgeS002G004082F04AtanDown ^ 2) = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F04AtanDown ^ 2)) = N3.frac (-556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G004082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G004082F04AtanH5_exact : hsum (-q11EdgeS002G004082F04AtanDown ^ 2) 5 1 = q11EdgeS002G004082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G004082F04AtanDown = N3.frac (23598709303) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23598709303 : Int) * (23598709303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (556899080767498745809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanDown) = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F04AtanDown ^ 2) = (q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanDown) := pow_two q11EdgeS002G004082F04AtanDown
  have hBridge8 : (q11EdgeS002G004082F04AtanDown ^ 2) = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F04AtanDown ^ 2)) = N3.frac (-556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-556899080767498745809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F04AtanDown ^ 2)) * q11EdgeS002G004082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082F04AtanDown ^ 2)) * q11EdgeS002G004082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082F04AtanDown ^ 2)) * q11EdgeS002G004082F04AtanH6)) = q11EdgeS002G004082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F04AtanDown ^ 2) 5 0 q11EdgeS002G004082F04AtanH6 q11EdgeS002G004082F04AtanH5 q11EdgeS002G004082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_355101771e9aa774 : q11EdgeS002G004082F04AtanH4 = N3.frac (13293171924034013433055655) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G004082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F04AtanH4_exact : hsum (-q11EdgeS002G004082F04AtanDown ^ 2) 4 2 = q11EdgeS002G004082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G004082F04AtanDown = N3.frac (23598709303) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23598709303 : Int) * (23598709303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (556899080767498745809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanDown) = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F04AtanDown ^ 2) = (q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanDown) := pow_two q11EdgeS002G004082F04AtanDown
  have hBridge8 : (q11EdgeS002G004082F04AtanDown ^ 2) = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F04AtanDown ^ 2)) = N3.frac (-556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F04AtanH4 = N3.frac (13293171924034013433055655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_355101771e9aa774
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-556899080767498745809 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-556899080767498745809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F04AtanDown ^ 2)) * q11EdgeS002G004082F04AtanH5) = N3.frac (-556899080767498745809) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-556899080767498745809 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293171924034013433055655 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082F04AtanDown ^ 2)) * q11EdgeS002G004082F04AtanH5)) = N3.frac (13293171924034013433055655) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293171924034013433055655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293171924034013433055655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082F04AtanDown ^ 2)) * q11EdgeS002G004082F04AtanH5)) = q11EdgeS002G004082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F04AtanDown ^ 2) 4 1 q11EdgeS002G004082F04AtanH5 q11EdgeS002G004082F04AtanH4 q11EdgeS002G004082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7cf30916d6f2bd98 : q11EdgeS002G004082F04AtanH3 = N3.frac (144636841409184536848921127470767849030772356755359) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G004082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F04AtanH3_exact : hsum (-q11EdgeS002G004082F04AtanDown ^ 2) 3 3 = q11EdgeS002G004082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G004082F04AtanDown = N3.frac (23598709303) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23598709303 : Int) * (23598709303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (556899080767498745809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanDown) = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F04AtanDown ^ 2) = (q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanDown) := pow_two q11EdgeS002G004082F04AtanDown
  have hBridge8 : (q11EdgeS002G004082F04AtanDown ^ 2) = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F04AtanDown ^ 2)) = N3.frac (-556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F04AtanH3 = N3.frac (144636841409184536848921127470767849030772356755359) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7cf30916d6f2bd98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F04AtanH4 = N3.frac (13293171924034013433055655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_355101771e9aa774
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-556899080767498745809 : Int) * (13293171924034013433055655 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-7402955224978864749095852592024273594994999895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F04AtanDown ^ 2)) * q11EdgeS002G004082F04AtanH4) = N3.frac (-7402955224978864749095852592024273594994999895) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-7402955224978864749095852592024273594994999895 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144636841409184536848921127470767849030772356755359 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082F04AtanDown ^ 2)) * q11EdgeS002G004082F04AtanH4)) = N3.frac (144636841409184536848921127470767849030772356755359) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144636841409184536848921127470767849030772356755359 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144636841409184536848921127470767849030772356755359 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082F04AtanDown ^ 2)) * q11EdgeS002G004082F04AtanH4)) = q11EdgeS002G004082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F04AtanDown ^ 2) 3 2 q11EdgeS002G004082F04AtanH4 q11EdgeS002G004082F04AtanH3 q11EdgeS002G004082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4c8859c185b170ee : q11EdgeS002G004082F04AtanH2 = N3.frac (1224022275271290893568721594799412447207109377746764889717142871790087802613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G004082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F04AtanH2_exact : hsum (-q11EdgeS002G004082F04AtanDown ^ 2) 2 4 = q11EdgeS002G004082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G004082F04AtanDown = N3.frac (23598709303) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23598709303 : Int) * (23598709303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (556899080767498745809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanDown) = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F04AtanDown ^ 2) = (q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanDown) := pow_two q11EdgeS002G004082F04AtanDown
  have hBridge8 : (q11EdgeS002G004082F04AtanDown ^ 2) = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F04AtanDown ^ 2)) = N3.frac (-556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F04AtanH2 = N3.frac (1224022275271290893568721594799412447207109377746764889717142871790087802613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4c8859c185b170ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F04AtanH3 = N3.frac (144636841409184536848921127470767849030772356755359) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7cf30916d6f2bd98
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-556899080767498745809 : Int) * (144636841409184536848921127470767849030772356755359 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-80548124025889366500714643086016852267392557607809652226045141139540431 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F04AtanDown ^ 2)) * q11EdgeS002G004082F04AtanH3) = N3.frac (-80548124025889366500714643086016852267392557607809652226045141139540431) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-80548124025889366500714643086016852267392557607809652226045141139540431 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224022275271290893568721594799412447207109377746764889717142871790087802613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082F04AtanDown ^ 2)) * q11EdgeS002G004082F04AtanH3)) = N3.frac (1224022275271290893568721594799412447207109377746764889717142871790087802613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224022275271290893568721594799412447207109377746764889717142871790087802613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224022275271290893568721594799412447207109377746764889717142871790087802613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082F04AtanDown ^ 2)) * q11EdgeS002G004082F04AtanH3)) = q11EdgeS002G004082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F04AtanDown ^ 2) 2 3 q11EdgeS002G004082F04AtanH3 q11EdgeS002G004082F04AtanH2 q11EdgeS002G004082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a73aad15a53b2634 : q11EdgeS002G004082F04AtanH1 = N3.frac (2466383369608713620956096277336874370061573492189845843576484354241870222071379677105257744158746363) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G004082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F04AtanH1_exact : hsum (-q11EdgeS002G004082F04AtanDown ^ 2) 1 5 = q11EdgeS002G004082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G004082F04AtanDown = N3.frac (23598709303) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23598709303 : Int) * (23598709303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (556899080767498745809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanDown) = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F04AtanDown ^ 2) = (q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanDown) := pow_two q11EdgeS002G004082F04AtanDown
  have hBridge8 : (q11EdgeS002G004082F04AtanDown ^ 2) = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F04AtanDown ^ 2)) = N3.frac (-556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F04AtanH1 = N3.frac (2466383369608713620956096277336874370061573492189845843576484354241870222071379677105257744158746363) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a73aad15a53b2634
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F04AtanH2 = N3.frac (1224022275271290893568721594799412447207109377746764889717142871790087802613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4c8859c185b170ee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-556899080767498745809 : Int) * (1224022275271290893568721594799412447207109377746764889717142871790087802613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-681656879937524210153793288958322304550231132088105712348702792793561205260158171263466252998917 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F04AtanDown ^ 2)) * q11EdgeS002G004082F04AtanH2) = N3.frac (-681656879937524210153793288958322304550231132088105712348702792793561205260158171263466252998917) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-681656879937524210153793288958322304550231132088105712348702792793561205260158171263466252998917 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466383369608713620956096277336874370061573492189845843576484354241870222071379677105257744158746363 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082F04AtanDown ^ 2)) * q11EdgeS002G004082F04AtanH2)) = N3.frac (2466383369608713620956096277336874370061573492189845843576484354241870222071379677105257744158746363) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466383369608713620956096277336874370061573492189845843576484354241870222071379677105257744158746363 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466383369608713620956096277336874370061573492189845843576484354241870222071379677105257744158746363 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082F04AtanDown ^ 2)) * q11EdgeS002G004082F04AtanH2)) = q11EdgeS002G004082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F04AtanDown ^ 2) 1 4 q11EdgeS002G004082F04AtanH2 q11EdgeS002G004082F04AtanH1 q11EdgeS002G004082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a67f105c4e7ff597 : q11EdgeS002G004082F04AtanH0 = N3.frac (8946122300939782924439407149262034155453358997422496105029244315424962315323357645690736205802540167991574922416169824305173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G004082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F04AtanH0_exact : hsum (-q11EdgeS002G004082F04AtanDown ^ 2) 0 6 = q11EdgeS002G004082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G004082F04AtanDown = N3.frac (23598709303) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23598709303 : Int) * (23598709303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (556899080767498745809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanDown) = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F04AtanDown ^ 2) = (q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanDown) := pow_two q11EdgeS002G004082F04AtanDown
  have hBridge8 : (q11EdgeS002G004082F04AtanDown ^ 2) = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F04AtanDown ^ 2)) = N3.frac (-556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F04AtanH0 = N3.frac (8946122300939782924439407149262034155453358997422496105029244315424962315323357645690736205802540167991574922416169824305173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a67f105c4e7ff597
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F04AtanH1 = N3.frac (2466383369608713620956096277336874370061573492189845843576484354241870222071379677105257744158746363) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a73aad15a53b2634
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-556899080767498745809 : Int) * (2466383369608713620956096277336874370061573492189845843576484354241870222071379677105257744158746363 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1373526631355338718352781728401989099071574730763366928990354988381694964997093700984943313137417933829568469400240242667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F04AtanDown ^ 2)) * q11EdgeS002G004082F04AtanH1) = N3.frac (-1373526631355338718352781728401989099071574730763366928990354988381694964997093700984943313137417933829568469400240242667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1373526631355338718352781728401989099071574730763366928990354988381694964997093700984943313137417933829568469400240242667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946122300939782924439407149262034155453358997422496105029244315424962315323357645690736205802540167991574922416169824305173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082F04AtanDown ^ 2)) * q11EdgeS002G004082F04AtanH1)) = N3.frac (8946122300939782924439407149262034155453358997422496105029244315424962315323357645690736205802540167991574922416169824305173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946122300939782924439407149262034155453358997422496105029244315424962315323357645690736205802540167991574922416169824305173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946122300939782924439407149262034155453358997422496105029244315424962315323357645690736205802540167991574922416169824305173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082F04AtanDown ^ 2)) * q11EdgeS002G004082F04AtanH1)) = q11EdgeS002G004082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F04AtanDown ^ 2) 0 5 q11EdgeS002G004082F04AtanH1 q11EdgeS002G004082F04AtanH0 q11EdgeS002G004082F04AtanH1_exact hBridge33
theorem q11EdgeS002G004082F04AtanP0_exact : (q11EdgeS002G004082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G004082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G004082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1d66a8bd13a9b7a6 : q11EdgeS002G004082F04AtanP1 = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G004082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F04AtanP1_exact : (q11EdgeS002G004082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G004082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G004082F04AtanP1 = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1d66a8bd13a9b7a6
  have hBridge2 : q11EdgeS002G004082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082F04AtanDown = N3.frac (23598709303) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23598709303 : Int) * (23598709303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (556899080767498745809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanDown) = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F04AtanDown ^ 2) = (q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanDown) := pow_two q11EdgeS002G004082F04AtanDown
  have hBridge10 : (q11EdgeS002G004082F04AtanDown ^ 2) = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (556899080767498745809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (556899080767498745809 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F04AtanP0 * (q11EdgeS002G004082F04AtanDown ^ 2)) = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (556899080767498745809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (556899080767498745809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F04AtanP0 * (q11EdgeS002G004082F04AtanDown ^ 2)) = q11EdgeS002G004082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F04AtanDown ^ 2) 0 q11EdgeS002G004082F04AtanP0 q11EdgeS002G004082F04AtanP1 q11EdgeS002G004082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8bd71b31c0bf7ab9 : q11EdgeS002G004082F04AtanP2 = N3.frac (310136586159685091473426236258387995064481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G004082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F04AtanP2_exact : (q11EdgeS002G004082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G004082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G004082F04AtanP2 = N3.frac (310136586159685091473426236258387995064481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8bd71b31c0bf7ab9
  have hBridge2 : q11EdgeS002G004082F04AtanP1 = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1d66a8bd13a9b7a6
  have hBridge3 : q11EdgeS002G004082F04AtanDown = N3.frac (23598709303) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23598709303 : Int) * (23598709303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (556899080767498745809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanDown) = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F04AtanDown ^ 2) = (q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanDown) := pow_two q11EdgeS002G004082F04AtanDown
  have hBridge10 : (q11EdgeS002G004082F04AtanDown ^ 2) = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (556899080767498745809 : Int) * (556899080767498745809 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (310136586159685091473426236258387995064481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F04AtanP1 * (q11EdgeS002G004082F04AtanDown ^ 2)) = N3.frac (310136586159685091473426236258387995064481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (310136586159685091473426236258387995064481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (310136586159685091473426236258387995064481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F04AtanP1 * (q11EdgeS002G004082F04AtanDown ^ 2)) = q11EdgeS002G004082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F04AtanDown ^ 2) 1 q11EdgeS002G004082F04AtanP1 q11EdgeS002G004082F04AtanP2 q11EdgeS002G004082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1ef6e0fdd8ae2813 : q11EdgeS002G004082F04AtanP3 = N3.frac (172714779744698801438310090924408992914842116645571249583510129) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G004082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F04AtanP3_exact : (q11EdgeS002G004082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G004082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G004082F04AtanP3 = N3.frac (172714779744698801438310090924408992914842116645571249583510129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1ef6e0fdd8ae2813
  have hBridge2 : q11EdgeS002G004082F04AtanP2 = N3.frac (310136586159685091473426236258387995064481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8bd71b31c0bf7ab9
  have hBridge3 : q11EdgeS002G004082F04AtanDown = N3.frac (23598709303) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23598709303 : Int) * (23598709303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (556899080767498745809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanDown) = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F04AtanDown ^ 2) = (q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanDown) := pow_two q11EdgeS002G004082F04AtanDown
  have hBridge10 : (q11EdgeS002G004082F04AtanDown ^ 2) = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (310136586159685091473426236258387995064481 : Int) * (556899080767498745809 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (172714779744698801438310090924408992914842116645571249583510129 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F04AtanP2 * (q11EdgeS002G004082F04AtanDown ^ 2)) = N3.frac (172714779744698801438310090924408992914842116645571249583510129) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (172714779744698801438310090924408992914842116645571249583510129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (172714779744698801438310090924408992914842116645571249583510129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F04AtanP2 * (q11EdgeS002G004082F04AtanDown ^ 2)) = q11EdgeS002G004082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F04AtanDown ^ 2) 2 q11EdgeS002G004082F04AtanP2 q11EdgeS002G004082F04AtanP3 q11EdgeS002G004082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a2291072a0d64de4 : q11EdgeS002G004082F04AtanP4 = N3.frac (96184702074783774234831573710888237766914748591873406634233990240474257615347799361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G004082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F04AtanP4_exact : (q11EdgeS002G004082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G004082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G004082F04AtanP4 = N3.frac (96184702074783774234831573710888237766914748591873406634233990240474257615347799361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a2291072a0d64de4
  have hBridge2 : q11EdgeS002G004082F04AtanP3 = N3.frac (172714779744698801438310090924408992914842116645571249583510129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1ef6e0fdd8ae2813
  have hBridge3 : q11EdgeS002G004082F04AtanDown = N3.frac (23598709303) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23598709303 : Int) * (23598709303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (556899080767498745809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanDown) = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F04AtanDown ^ 2) = (q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanDown) := pow_two q11EdgeS002G004082F04AtanDown
  have hBridge10 : (q11EdgeS002G004082F04AtanDown ^ 2) = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (172714779744698801438310090924408992914842116645571249583510129 : Int) * (556899080767498745809 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (96184702074783774234831573710888237766914748591873406634233990240474257615347799361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F04AtanP3 * (q11EdgeS002G004082F04AtanDown ^ 2)) = N3.frac (96184702074783774234831573710888237766914748591873406634233990240474257615347799361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96184702074783774234831573710888237766914748591873406634233990240474257615347799361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (96184702074783774234831573710888237766914748591873406634233990240474257615347799361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F04AtanP3 * (q11EdgeS002G004082F04AtanDown ^ 2)) = q11EdgeS002G004082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F04AtanDown ^ 2) 3 q11EdgeS002G004082F04AtanP3 q11EdgeS002G004082F04AtanP4 q11EdgeS002G004082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bf20899c24a8ea1a : q11EdgeS002G004082F04AtanP5 = N3.frac (53565172169342813278714274204642487060676536382722852050758194071123940342671722373295291038895671628049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G004082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F04AtanP5_exact : (q11EdgeS002G004082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G004082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G004082F04AtanP5 = N3.frac (53565172169342813278714274204642487060676536382722852050758194071123940342671722373295291038895671628049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bf20899c24a8ea1a
  have hBridge2 : q11EdgeS002G004082F04AtanP4 = N3.frac (96184702074783774234831573710888237766914748591873406634233990240474257615347799361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a2291072a0d64de4
  have hBridge3 : q11EdgeS002G004082F04AtanDown = N3.frac (23598709303) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23598709303 : Int) * (23598709303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (556899080767498745809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanDown) = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F04AtanDown ^ 2) = (q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanDown) := pow_two q11EdgeS002G004082F04AtanDown
  have hBridge10 : (q11EdgeS002G004082F04AtanDown ^ 2) = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96184702074783774234831573710888237766914748591873406634233990240474257615347799361 : Int) * (556899080767498745809 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (53565172169342813278714274204642487060676536382722852050758194071123940342671722373295291038895671628049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F04AtanP4 * (q11EdgeS002G004082F04AtanDown ^ 2)) = N3.frac (53565172169342813278714274204642487060676536382722852050758194071123940342671722373295291038895671628049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53565172169342813278714274204642487060676536382722852050758194071123940342671722373295291038895671628049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (53565172169342813278714274204642487060676536382722852050758194071123940342671722373295291038895671628049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F04AtanP4 * (q11EdgeS002G004082F04AtanDown ^ 2)) = q11EdgeS002G004082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F04AtanDown ^ 2) 4 q11EdgeS002G004082F04AtanP4 q11EdgeS002G004082F04AtanP5 q11EdgeS002G004082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_238a939d26ef3fdb : q11EdgeS002G004082F04AtanP6 = N3.frac (29830395142259819378541523838614009381131497113428636758817298146070754499926210887698248753607224532400654905846312645596641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G004082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F04AtanP6_exact : (q11EdgeS002G004082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G004082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G004082F04AtanP6 = N3.frac (29830395142259819378541523838614009381131497113428636758817298146070754499926210887698248753607224532400654905846312645596641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_238a939d26ef3fdb
  have hBridge2 : q11EdgeS002G004082F04AtanP5 = N3.frac (53565172169342813278714274204642487060676536382722852050758194071123940342671722373295291038895671628049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bf20899c24a8ea1a
  have hBridge3 : q11EdgeS002G004082F04AtanDown = N3.frac (23598709303) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23598709303 : Int) * (23598709303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (556899080767498745809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanDown) = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F04AtanDown ^ 2) = (q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanDown) := pow_two q11EdgeS002G004082F04AtanDown
  have hBridge10 : (q11EdgeS002G004082F04AtanDown ^ 2) = N3.frac (556899080767498745809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53565172169342813278714274204642487060676536382722852050758194071123940342671722373295291038895671628049 : Int) * (556899080767498745809 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (29830395142259819378541523838614009381131497113428636758817298146070754499926210887698248753607224532400654905846312645596641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F04AtanP5 * (q11EdgeS002G004082F04AtanDown ^ 2)) = N3.frac (29830395142259819378541523838614009381131497113428636758817298146070754499926210887698248753607224532400654905846312645596641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29830395142259819378541523838614009381131497113428636758817298146070754499926210887698248753607224532400654905846312645596641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (29830395142259819378541523838614009381131497113428636758817298146070754499926210887698248753607224532400654905846312645596641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F04AtanP5 * (q11EdgeS002G004082F04AtanDown ^ 2)) = q11EdgeS002G004082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F04AtanDown ^ 2) 5 q11EdgeS002G004082F04AtanP5 q11EdgeS002G004082F04AtanP6 q11EdgeS002G004082F04AtanP5_exact hBridge19
def q11EdgeS002G004082F04AtanSeries : QI := ⟨((255224719202941240976647565230500988298703945090738898881804882970143831264000916513347875870765880030453899838543393619265962686625576835734186316562553674229 : Rat) / (3465 * 2 ^ 520)), ((255224719213758099703867742515765590604515697773440247606761612264472895751748435982157320794490241435632377775477702675844618019401359734040840517309549209099 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS002G004082F04AtanShifted : QI := ⟨((255224719202941240976647565230500988298703945090738898881804882970143831264000916513347875870765880030453899838543393619265962686625576835734186316562553674229 : Rat) / (3465 * 2 ^ 520)), ((255224719213758099703867742515765590604515697773440247606761612264472895751748435982157320794490241435632377775477702675844618019401359734040840517309549209099 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS002G004082F04AtanPositive : QI := ⟨((351460789860715257193173738430640775014251804868199443824107084201361603965599423236977754346150908332328378947175888543432712648900578924609641326519096516805357466375713889 : Rat) / (66089630126953125 * 2 ^ 520)), ((351460789860921572401354861916513921242314290913173654896448110747493128005757257465188283916728654856313100146672427833652391234529174006531280262023905723994849167884651423 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS002G004082F04AtanValue : QI := ⟨((1703513739503 : Rat) / 1099511627776), ((1703513739505 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6f3e80c233afa904 : q11EdgeS002G004082F04AtanSeries.lo = N3.frac (255224719202941240976647565230500988298703945090738898881804882970143831264000916513347875870765880030453899838543393619265962686625576835734186316562553674229) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b3a0fa75119eebc : q11EdgeS002G004082F04AtanSeries.hi = N3.frac (255224719213758099703867742515765590604515697773440247606761612264472895751748435982157320794490241435632377775477702675844618019401359734040840517309549209099) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F04AtanSeries_exact : atser q11EdgeS002G004082F04AtanRatio = q11EdgeS002G004082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G004082F04AtanRatio q11EdgeS002G004082F04AtanDown q11EdgeS002G004082F04AtanUp q11EdgeS002G004082F04AtanH0 q11EdgeS002G004082F04AtanP6 q11EdgeS002G004082F04AtanSeries
    q11EdgeS002G004082F04AtanDown_exact q11EdgeS002G004082F04AtanUp_exact q11EdgeS002G004082F04AtanH0_exact q11EdgeS002G004082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F04AtanDown = N3.frac (23598709303) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G004082F04AtanUp = N3.frac (2949838663) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G004082F04AtanH0 = N3.frac (8946122300939782924439407149262034155453358997422496105029244315424962315323357645690736205802540167991574922416169824305173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a67f105c4e7ff597
  have hBridge7 : q11EdgeS002G004082F04AtanP6 = N3.frac (29830395142259819378541523838614009381131497113428636758817298146070754499926210887698248753607224532400654905846312645596641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_238a939d26ef3fdb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (23598709303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23598709303 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G004082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (23598709303 : Int) * (8946122300939782924439407149262034155453358997422496105029244315424962315323357645690736205802540167991574922416169824305173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (211116939568963420941768783553094675009000931155073011855234892913478924589045739526558154360791327243413961947243970070458361586124419 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanH0) = N3.frac (211116939568963420941768783553094675009000931155073011855234892913478924589045739526558154360791327243413961947243970070458361586124419) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23598709303 : Int) * (29830395142259819378541523838614009381131497113428636758817298146070754499926210887698248753607224532400654905846312645596641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (703958823355812808011487537182096693808637133596986016506909541037004567113637785689064551118558964380773159849887967317887993952251223 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanP6) = N3.frac (703958823355812808011487537182096693808637133596986016506909541037004567113637785689064551118558964380773159849887967317887993952251223) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (703958823355812808011487537182096693808637133596986016506909541037004567113637785689064551118558964380773159849887967317887993952251223 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (54150678719677908308575964398622822600664394892075847423608426233615735931818291206851119316812228029290243065375997485991384150173171 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanP6) / (13 : Rat)) = N3.frac (54150678719677908308575964398622822600664394892075847423608426233615735931818291206851119316812228029290243065375997485991384150173171) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((211116939568963420941768783553094675009000931155073011855234892913478924589045739526558154360791327243413961947243970070458361586124419 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (54150678719677908308575964398622822600664394892075847423608426233615735931818291206851119316812228029290243065375997485991384150173171 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (255224719202941240976647565230500988298703945090738898881804882970143831264000916513347875870765880030453899838543393619265962686625576835734186316562553674229 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanH0) - ((q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanP6) / (13 : Rat))) = N3.frac (255224719202941240976647565230500988298703945090738898881804882970143831264000916513347875870765880030453899838543393619265962686625576835734186316562553674229) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((211116939568963420941768783553094675009000931155073011855234892913478924589045739526558154360791327243413961947243970070458361586124419 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (54150678719677908308575964398622822600664394892075847423608426233615735931818291206851119316812228029290243065375997485991384150173171 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (255224719202941240977022829434028356203282376524021355042427487226745916886646522907146832920773380788517378095408902359508944071068632498312106608723253749259 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanH0) + ((q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanP6) / (13 : Rat))) = N3.frac (255224719202941240977022829434028356203282376524021355042427487226745916886646522907146832920773380788517378095408902359508944071068632498312106608723253749259) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2949838663 : Int) * 1099511627776 - (23598709303 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G004082F04AtanUp - q11EdgeS002G004082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((255224719202941240977022829434028356203282376524021355042427487226745916886646522907146832920773380788517378095408902359508944071068632498312106608723253749259 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (255224719213758099703867742515765590604515697773440247606761612264472895751748435982157320794490241435632377775477702675844618019401359734040840517309549209099 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanH0) + ((q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G004082F04AtanUp - q11EdgeS002G004082F04AtanDown)) = N3.frac (255224719213758099703867742515765590604515697773440247606761612264472895751748435982157320794490241435632377775477702675844618019401359734040840517309549209099) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G004082F04AtanSeries.lo = N3.frac (255224719202941240976647565230500988298703945090738898881804882970143831264000916513347875870765880030453899838543393619265962686625576835734186316562553674229) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f3e80c233afa904
  have hBridge52 : q11EdgeS002G004082F04AtanSeries.hi = N3.frac (255224719213758099703867742515765590604515697773440247606761612264472895751748435982157320794490241435632377775477702675844618019401359734040840517309549209099) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b3a0fa75119eebc
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (255224719202941240976647565230500988298703945090738898881804882970143831264000916513347875870765880030453899838543393619265962686625576835734186316562553674229 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (255224719202941240976647565230500988298703945090738898881804882970143831264000916513347875870765880030453899838543393619265962686625576835734186316562553674229 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanH0) - ((q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanP6) / (13 : Rat))) = q11EdgeS002G004082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (255224719213758099703867742515765590604515697773440247606761612264472895751748435982157320794490241435632377775477702675844618019401359734040840517309549209099 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (255224719213758099703867742515765590604515697773440247606761612264472895751748435982157320794490241435632377775477702675844618019401359734040840517309549209099 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanH0) + ((q11EdgeS002G004082F04AtanDown * q11EdgeS002G004082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G004082F04AtanUp - q11EdgeS002G004082F04AtanDown)) = q11EdgeS002G004082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5f4ac5ae7bec77eb : q11EdgeS002G004082F04AtanShifted.lo = N3.frac (255224719202941240976647565230500988298703945090738898881804882970143831264000916513347875870765880030453899838543393619265962686625576835734186316562553674229) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_52d91d0323e5f405 : q11EdgeS002G004082F04AtanShifted.hi = N3.frac (255224719213758099703867742515765590604515697773440247606761612264472895751748435982157320794490241435632377775477702675844618019401359734040840517309549209099) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F04AtanShifted_exact : atanS q11EdgeS002G004082F04AtanReduced = q11EdgeS002G004082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G004082F04AtanReduced q11EdgeS002G004082F04AtanRatio q11EdgeS002G004082F04AtanIndex q11EdgeS002G004082F04AtanSeries q11EdgeS002G004082F04AtanShifted
    q11EdgeS002G004082F04AtanIndex_exact q11EdgeS002G004082F04AtanRatio_exact q11EdgeS002G004082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F04AtanSeries.lo = N3.frac (255224719202941240976647565230500988298703945090738898881804882970143831264000916513347875870765880030453899838543393619265962686625576835734186316562553674229) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f3e80c233afa904
  have hBridge5 : q11EdgeS002G004082F04AtanSeries.hi = N3.frac (255224719213758099703867742515765590604515697773440247606761612264472895751748435982157320794490241435632377775477702675844618019401359734040840517309549209099) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b3a0fa75119eebc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (255224719202941240976647565230500988298703945090738898881804882970143831264000916513347875870765880030453899838543393619265962686625576835734186316562553674229 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (255224719202941240976647565230500988298703945090738898881804882970143831264000916513347875870765880030453899838543393619265962686625576835734186316562553674229 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G004082F04AtanSeries.lo) = N3.frac (255224719202941240976647565230500988298703945090738898881804882970143831264000916513347875870765880030453899838543393619265962686625576835734186316562553674229) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (255224719213758099703867742515765590604515697773440247606761612264472895751748435982157320794490241435632377775477702675844618019401359734040840517309549209099 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (255224719213758099703867742515765590604515697773440247606761612264472895751748435982157320794490241435632377775477702675844618019401359734040840517309549209099 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G004082F04AtanSeries.hi) = N3.frac (255224719213758099703867742515765590604515697773440247606761612264472895751748435982157320794490241435632377775477702675844618019401359734040840517309549209099) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G004082F04AtanShifted.lo = N3.frac (255224719202941240976647565230500988298703945090738898881804882970143831264000916513347875870765880030453899838543393619265962686625576835734186316562553674229) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f4ac5ae7bec77eb
  have hBridge17 : q11EdgeS002G004082F04AtanShifted.hi = N3.frac (255224719213758099703867742515765590604515697773440247606761612264472895751748435982157320794490241435632377775477702675844618019401359734040840517309549209099) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52d91d0323e5f405
  have hInt18 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (255224719202941240976647565230500988298703945090738898881804882970143831264000916513347875870765880030453899838543393619265962686625576835734186316562553674229 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (255224719202941240976647565230500988298703945090738898881804882970143831264000916513347875870765880030453899838543393619265962686625576835734186316562553674229 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G004082F04AtanSeries.lo) = q11EdgeS002G004082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (255224719213758099703867742515765590604515697773440247606761612264472895751748435982157320794490241435632377775477702675844618019401359734040840517309549209099 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (255224719213758099703867742515765590604515697773440247606761612264472895751748435982157320794490241435632377775477702675844618019401359734040840517309549209099 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G004082F04AtanSeries.hi) = q11EdgeS002G004082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G004082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_becdb4f25eea44d1 : q11EdgeS002G004082F04AtanPositive.lo = N3.frac (351460789860715257193173738430640775014251804868199443824107084201361603965599423236977754346150908332328378947175888543432712648900578924609641326519096516805357466375713889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_61882c6b2233bb7b : q11EdgeS002G004082F04AtanPositive.hi = N3.frac (351460789860921572401354861916513921242314290913173654896448110747493128005757257465188283916728654856313100146672427833652391234529174006531280262023905723994849167884651423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F04AtanPositive_exact : atanP q11EdgeS002G004082F04AtanMagnitude = q11EdgeS002G004082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G004082F04AtanMagnitude q11EdgeS002G004082F04AtanReduced q11EdgeS002G004082F04AtanShifted q11EdgeS002G004082F04AtanPositive
    q11EdgeS002G004082F04AtanReduced_exact q11EdgeS002G004082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F04AtanMagnitude = N3.frac (1384944459201266215261) (29724925930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt7 : (1 : Int) * 29724925930000000000 < (1384944459201266215261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1355219533271266215260 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G004082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G004082F04AtanShifted.lo = N3.frac (255224719202941240976647565230500988298703945090738898881804882970143831264000916513347875870765880030453899838543393619265962686625576835734186316562553674229) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f4ac5ae7bec77eb
  have hBridge24 : q11EdgeS002G004082F04AtanShifted.hi = N3.frac (255224719213758099703867742515765590604515697773440247606761612264472895751748435982157320794490241435632377775477702675844618019401359734040840517309549209099) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_52d91d0323e5f405
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (255224719213758099703867742515765590604515697773440247606761612264472895751748435982157320794490241435632377775477702675844618019401359734040840517309549209099 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (351460789860715257193173738430640775014251804868199443824107084201361603965599423236977754346150908332328378947175888543432712648900578924609641326519096516805357466375713889 : Int) * 100000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082F04AtanShifted.hi) = N3.frac (351460789860715257193173738430640775014251804868199443824107084201361603965599423236977754346150908332328378947175888543432712648900578924609641326519096516805357466375713889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (255224719202941240976647565230500988298703945090738898881804882970143831264000916513347875870765880030453899838543393619265962686625576835734186316562553674229 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (351460789860921572401354861916513921242314290913173654896448110747493128005757257465188283916728654856313100146672427833652391234529174006531280262023905723994849167884651423 : Int) * 200000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082F04AtanShifted.lo) = N3.frac (351460789860921572401354861916513921242314290913173654896448110747493128005757257465188283916728654856313100146672427833652391234529174006531280262023905723994849167884651423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G004082F04AtanPositive.lo = N3.frac (351460789860715257193173738430640775014251804868199443824107084201361603965599423236977754346150908332328378947175888543432712648900578924609641326519096516805357466375713889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_becdb4f25eea44d1
  have hBridge46 : q11EdgeS002G004082F04AtanPositive.hi = N3.frac (351460789860921572401354861916513921242314290913173654896448110747493128005757257465188283916728654856313100146672427833652391234529174006531280262023905723994849167884651423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61882c6b2233bb7b
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (351460789860715257193173738430640775014251804868199443824107084201361603965599423236977754346150908332328378947175888543432712648900578924609641326519096516805357466375713889 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (351460789860715257193173738430640775014251804868199443824107084201361603965599423236977754346150908332328378947175888543432712648900578924609641326519096516805357466375713889 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082F04AtanShifted.hi) = q11EdgeS002G004082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (351460789860921572401354861916513921242314290913173654896448110747493128005757257465188283916728654856313100146672427833652391234529174006531280262023905723994849167884651423 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (351460789860921572401354861916513921242314290913173654896448110747493128005757257465188283916728654856313100146672427833652391234529174006531280262023905723994849167884651423 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082F04AtanShifted.lo) = q11EdgeS002G004082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G004082F04AtanValue_exact : atanI q11EdgeS002G004082F04AtanArgument = q11EdgeS002G004082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G004082F04AtanArgument q11EdgeS002G004082F04AtanMagnitude q11EdgeS002G004082F04AtanPositive q11EdgeS002G004082F04AtanValue
    q11EdgeS002G004082F04AtanMagnitude_exact q11EdgeS002G004082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F04AtanArgument = N3.frac (1384944459201266215261) (29724925930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt7 : (0 : Int) * 29724925930000000000 ≤ (1384944459201266215261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1384944459201266215261 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G004082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082F04AtanPositive.lo = N3.frac (351460789860715257193173738430640775014251804868199443824107084201361603965599423236977754346150908332328378947175888543432712648900578924609641326519096516805357466375713889) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_becdb4f25eea44d1
  have hBridge10 : q11EdgeS002G004082F04AtanPositive.hi = N3.frac (351460789860921572401354861916513921242314290913173654896448110747493128005757257465188283916728654856313100146672427833652391234529174006531280262023905723994849167884651423) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61882c6b2233bb7b
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1703513739503 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (351460789860715257193173738430640775014251804868199443824107084201361603965599423236977754346150908332328378947175888543432712648900578924609641326519096516805357466375713889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 130664727341007675413472073715342410682805040048583989755963441283137060093606562891052756182289003487626984735983943274766949922298642251331391209125456812316365288441380864 rfl
  have hInt13 : (351460789860715257193173738430640775014251804868199443824107084201361603965599423236977754346150908332328378947175888543432712648900578924609641326519096516805357466375713889 : Int) * 1099511627776 < ((1703513739503 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 96181241786194956178441972274810210565808253742200400155228650525925011997237383762357861215896154602929462474055969646171805956331215487264275752818299987683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS002G004082F04AtanPositive.lo) = N3.frac (1703513739503) 1099511627776 := root129_rdn_cert (1703513739503 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1703513739505 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (351460789860921572401354861916513921242314290913173654896448110747493128005757257465188283916728654856313100146672427833652391234529174006531280262023905723994849167884651423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 130664728595976440010404377588648351385070906348884188568670502655691292221290644006562496132470477209045684194122508665854172739318080567368375920411762820452188709084725247 rfl
  have hInt17 : (351460789860921572401354861916513921242314290913173654896448110747493128005757257465188283916728654856313100146672427833652391234529174006531280262023905723994849167884651423 : Int) * 1099511627776 ≤ (1703513739505 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 96181240531226191581509668401504269863542387441900201342521589153370779869553302646848121265714680881510763015917404255084583139311777171227291041531993979547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS002G004082F04AtanPositive.hi) = N3.frac (1703513739505) 1099511627776 := root129_rup_cert (1703513739505 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G004082F04AtanValue.lo = N3.frac (1703513739503) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G004082F04AtanValue.hi = N3.frac (1703513739505) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1703513739503 : Int) * 1099511627776 = (1703513739503 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G004082F04AtanPositive.lo) = q11EdgeS002G004082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1703513739505 : Int) * 1099511627776 = (1703513739505 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G004082F04AtanPositive.hi) = q11EdgeS002G004082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G004082F04 : EV := ⟨⟨((7311795472983 : Rat) / 1099511627776), ((7311795473229 : Rat) / 1099511627776)⟩, ⟨((530823558309 : Rat) / 274877906944), ((4246588466543 : Rat) / 2199023255552)⟩, ⟨((1703513739503 : Rat) / 1099511627776), ((1703513739505 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G004082F04AtU_exact : edge q11EdgeS002G004082F04U q11EdgeS002G004082Y = q11EdgeS002G004082F04 := by
  refine q11Edge082_exact q11EdgeS002G004082F04U q11EdgeS002G004082Y q11EdgeS002G004082F04LogArgument q11EdgeS002G004082F04AtanArgument q11EdgeS002G004082F04LogValue q11EdgeS002G004082F04AtanValue q11EdgeS002G004082F04
    q11EdgeS002G004082F04LogArgument_exact q11EdgeS002G004082F04AtanArgument_exact q11EdgeS002G004082F04LogValue_exact q11EdgeS002G004082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F04U = N3.frac (1384944459201266215261) (200842443147102445000) := rfl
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
  have hInt18 : (0 : Int) * 200842443147102445000 ≤ (1384944459201266215261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1384944459201266215261 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G004082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40168488629420489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40168488629420488 rfl
  have hInt22 : (0 : Int) * 40168488629420489 ≤ (5944985186000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5944985186000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G004082F04LogValue.lo = N3.frac (530823558309) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G004082F04LogValue.hi = N3.frac (4246588466543) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (530823558309 : Int) * (274877906944 : Int) = (530823558309 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F04LogValue.lo) = N3.frac (530823558309) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4246588466543 : Int) * (2199023255552 : Int) = (4246588466543 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F04LogValue.hi) = N3.frac (4246588466543) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G004082F04AtanValue.lo = N3.frac (1703513739503) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G004082F04AtanValue.hi = N3.frac (1703513739505) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((530823558309 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (255945651365 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F04LogValue.lo) - (1 : Rat)) = N3.frac (255945651365) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11041430079558967275988975616000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1384944459201266215261 : Int) * (255945651365 : Int) * (11041430079558967275988975616000 : Int) = (70894102342923149819548989696253 : Int) * 200842443147102445000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F04LogValue.lo) - (1 : Rat))) = N3.frac (70894102342923149819548989696253) (11041430079558967275988975616000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5944985186000000 : Int) * (1703513739503 : Int) * (345044689986217727374655488 : Int) = (79120030824162484394984375 : Int) * 40168488629420489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G004082Y * q11EdgeS002G004082F04AtanValue.lo) = N3.frac (79120030824162484394984375) (345044689986217727374655488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11041430079558967275988975616000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11041430079558967275988975616000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((70894102342923149819548989696253 : Int) * 345044689986217727374655488 + (79120030824162484394984375 : Int) * 11041430079558967275988975616000) * (11041430079558967275988975616000 : Int) = (73425943329296349320188489696253 : Int) * 11041430079558967275988975616000 * 345044689986217727374655488 := rfl
  have hBridge57 : ((q11EdgeS002G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F04AtanValue.lo)) = N3.frac (73425943329296349320188489696253) (11041430079558967275988975616000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4246588466543 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2047565210991 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F04LogValue.hi) - (1 : Rat)) = N3.frac (2047565210991) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441657203182358691039559024640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1384944459201266215261 : Int) * (2047565210991 : Int) * (441657203182358691039559024640000 : Int) = (2835764093815257049385249489133651 : Int) * 200842443147102445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F04LogValue.hi) - (1 : Rat))) = N3.frac (2835764093815257049385249489133651) (441657203182358691039559024640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5944985186000000 : Int) * (1703513739505 : Int) * (345044689986217727374655488 : Int) = (79120030824255374788515625 : Int) * 40168488629420489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G004082Y * q11EdgeS002G004082F04AtanValue.hi) = N3.frac (79120030824255374788515625) (345044689986217727374655488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441657203182358691039559024640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441657203182358691039559024640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2835764093815257049385249489133651 : Int) * 345044689986217727374655488 + (79120030824255374788515625 : Int) * 441657203182358691039559024640000) * (441657203182358691039559024640000 : Int) = (2937037733270303929114549489133651 : Int) * 441657203182358691039559024640000 * 345044689986217727374655488 := rfl
  have hBridge77 : ((q11EdgeS002G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F04AtanValue.hi)) = N3.frac (2937037733270303929114549489133651) (441657203182358691039559024640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11041430079558967275988975616000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7311795472983 : Int) * 11041430079558967275988975616000 ≤ (73425943329296349320188489696253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5375375955926261781766055395328 rfl
  have hInt80 : (73425943329296349320188489696253 : Int) * 1099511627776 < ((7311795472983 : Int)+1) * 11041430079558967275988975616000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5666054123632705494222920220671 rfl
  have hBridge81 : (rdn ((q11EdgeS002G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F04AtanValue.lo))) = N3.frac (7311795472983) 1099511627776 := root129_rdn_cert (7311795472983 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441657203182358691039559024640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7311795473229 : Int)-1) * 441657203182358691039559024640000 < (2937037733270303929114549489133651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255871972155705326182922689970175 rfl
  have hInt84 : (2937037733270303929114549489133651 : Int) * 1099511627776 ≤ (7311795473229 : Int) * 441657203182358691039559024640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185785231026653364856636334669824 rfl
  have hBridge85 : (rup ((q11EdgeS002G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F04AtanValue.hi))) = N3.frac (7311795473229) 1099511627776 := root129_rup_cert (7311795473229 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G004082F04.g.lo = N3.frac (7311795472983) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7311795472983 : Int) * 1099511627776 = (7311795472983 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F04AtanValue.lo))) = q11EdgeS002G004082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G004082F04.g.hi = N3.frac (7311795473229) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7311795473229 : Int) * 1099511627776 = (7311795473229 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F04AtanValue.hi))) = q11EdgeS002G004082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G004082F04.l.lo = N3.frac (530823558309) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (530823558309 : Int) * 274877906944 = (530823558309 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F04LogValue.lo) = q11EdgeS002G004082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G004082F04.l.hi = N3.frac (4246588466543) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4246588466543 : Int) * 2199023255552 = (4246588466543 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F04LogValue.hi) = q11EdgeS002G004082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G004082F04.a.lo = N3.frac (1703513739503) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1703513739503 : Int) * 1099511627776 = (1703513739503 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G004082F04AtanValue.lo = q11EdgeS002G004082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G004082F04.a.hi = N3.frac (1703513739505) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1703513739505 : Int) * 1099511627776 = (1703513739505 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G004082F04AtanValue.hi = q11EdgeS002G004082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G004082F04_exact : edge (q11EdgeS002G004082X + frequencyEdge 4) q11EdgeS002G004082Y = q11EdgeS002G004082F04 := by
  rw [q11EdgeS002G004082F04U_exact]
  exact q11EdgeS002G004082F04AtU_exact

end Li2Lean.P0.Q11Data
end
