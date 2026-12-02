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
def q11EdgeS002G004082F00U : Rat := ((581574686612856435261 : Rat) / 200842443147102445000)
def q11EdgeS002G004082F00LogArgument : Rat := ((339112687330386160540483816332820284138121 : Rat) / 40337686969297077871785399324978025000000)
def q11EdgeS002G004082F00AtanArgument : Rat := ((83082098087550919323 : Rat) / 4246417990000000000)
theorem q11EdgeS002G004082F00U_exact : q11EdgeS002G004082X + frequencyEdge 0 = q11EdgeS002G004082F00U := by
  have hBridge1 : q11EdgeS002G004082X = N3.frac (481153465039305212761) (200842443147102445000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481153465039305212761 : Int) * 2 + (1 : Int) * 200842443147102445000) * (200842443147102445000 : Int) = (581574686612856435261 : Int) * 200842443147102445000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G004082X + frequencyEdge 0) = N3.frac (581574686612856435261) (200842443147102445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G004082F00U = N3.frac (581574686612856435261) (200842443147102445000) := rfl
  have hInt9 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (581574686612856435261 : Int) * 200842443147102445000 = (581574686612856435261 : Int) * 200842443147102445000 := rfl
  have hBridge12 : (q11EdgeS002G004082X + frequencyEdge 0) = q11EdgeS002G004082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G004082F00LogArgument_exact : q11EdgeS002G004082F00U ^ 2 + q11EdgeS002G004082Y ^ 2 = q11EdgeS002G004082F00LogArgument := by
  have hBridge1 : q11EdgeS002G004082F00U = N3.frac (581574686612856435261) (200842443147102445000) := rfl
  have hInt2 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (581574686612856435261 : Int) * (581574686612856435261 : Int) * (40337686969297077871785399324978025000000 : Int) = (338229116108842174175583816332820284138121 : Int) * 200842443147102445000 * 200842443147102445000 := rfl
  have hBridge6 : (q11EdgeS002G004082F00U * q11EdgeS002G004082F00U) = N3.frac (338229116108842174175583816332820284138121) (40337686969297077871785399324978025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F00U ^ 2) = (q11EdgeS002G004082F00U * q11EdgeS002G004082F00U) := pow_two q11EdgeS002G004082F00U
  have hBridge8 : (q11EdgeS002G004082F00U ^ 2) = N3.frac (338229116108842174175583816332820284138121) (40337686969297077871785399324978025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((338229116108842174175583816332820284138121 : Int) * 1613507478771883114871415972999121 + (35342848861759454596000000000000 : Int) * 40337686969297077871785399324978025000000) * (40337686969297077871785399324978025000000 : Int) = (339112687330386160540483816332820284138121 : Int) * 40337686969297077871785399324978025000000 * 1613507478771883114871415972999121 := rfl
  have hBridge21 : ((q11EdgeS002G004082F00U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = N3.frac (339112687330386160540483816332820284138121) (40337686969297077871785399324978025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G004082F00LogArgument = N3.frac (339112687330386160540483816332820284138121) (40337686969297077871785399324978025000000) := rfl
  have hInt23 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (339112687330386160540483816332820284138121 : Int) * 40337686969297077871785399324978025000000 = (339112687330386160540483816332820284138121 : Int) * 40337686969297077871785399324978025000000 := rfl
  have hBridge26 : ((q11EdgeS002G004082F00U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = q11EdgeS002G004082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G004082F00AtanArgument_exact : q11EdgeS002G004082F00U / q11EdgeS002G004082Y = q11EdgeS002G004082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G004082F00U = N3.frac (581574686612856435261) (200842443147102445000) := rfl
  have hBridge2 : q11EdgeS002G004082Y = N3.frac (5944985186000000) (40168488629420489) := rfl
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4246417990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5944985186000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (581574686612856435261 : Int) * 40168488629420489 * (4246417990000000000 : Int) = (83082098087550919323 : Int) * 200842443147102445000 * (5944985186000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G004082F00U / q11EdgeS002G004082Y) = N3.frac (83082098087550919323) (4246417990000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G004082F00AtanArgument = N3.frac (83082098087550919323) (4246417990000000000) := rfl
  have hInt10 : (4246417990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4246417990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (83082098087550919323 : Int) * 4246417990000000000 = (83082098087550919323 : Int) * 4246417990000000000 := rfl
  have hBridge13 : (q11EdgeS002G004082F00U / q11EdgeS002G004082Y) = q11EdgeS002G004082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G004082F00LogK : Int := 3
def q11EdgeS002G004082F00LogDown : Rat := ((1155427996931 : Rat) / 1099511627776)
def q11EdgeS002G004082F00LogUp : Rat := ((288856999233 : Rat) / 274877906944)
def q11EdgeS002G004082F00LogY : Rat := ((55916369155 : Rat) / 2254939624707)
theorem q11EdgeS002G004082F00LogK_exact : logRed q11EdgeS002G004082F00LogArgument = q11EdgeS002G004082F00LogK := by
  have hBridge1 : q11EdgeS002G004082F00LogArgument = N3.frac (339112687330386160540483816332820284138121) (40337686969297077871785399324978025000000) := rfl
  have hInt2 : (40337686969297077871785399324978025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-14097275916882726881634734576285716171719 : Int) * 339112687330386160540483816332820284138121 + (118513615415052165638513649268637329241422 : Int) * 40337686969297077871785399324978025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G004082F00LogArgument.num = (339112687330386160540483816332820284138121 : Int) ∧ q11EdgeS002G004082F00LogArgument.den = (40337686969297077871785399324978025000000 : Nat) := N3.canonical hInt2 (-14097275916882726881634734576285716171719) (118513615415052165638513649268637329241422) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 339112687330386160540483816332820284138121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (339112687330386160540483816332820284138121 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 339112687330386160540483816332820284138121 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (339112687330386160540483816332820284138121 : Int) * 1 * (322701495754376622974283194599824200000000 : Int) = (339112687330386160540483816332820284138121 : Int) * 40337686969297077871785399324978025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G004082F00LogArgument / pow2z (3 : Int)) = N3.frac (339112687330386160540483816332820284138121) (322701495754376622974283194599824200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (339112687330386160540483816332820284138121 : Int) * 3 ≤ (4 : Int) * 322701495754376622974283194599824200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 273467921026348010275681329400835947585637 rfl
  have hBridge42 : (q11EdgeS002G004082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (322701495754376622974283194599824200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322701495754376622974283194599824199999999 rfl
  have hInt45 : (2 : Int) * 322701495754376622974283194599824200000000 ≤ (339112687330386160540483816332820284138121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 371935070482405235672885059798812452414363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G004082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G004082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G004082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 339112687330386160540483816332820284138121 : Int) - (Nat.log2 40337686969297077871785399324978025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G004082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G004082F00LogDown_exact : rdn (q11EdgeS002G004082F00LogArgument / pow2z q11EdgeS002G004082F00LogK) = q11EdgeS002G004082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G004082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G004082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F00LogArgument = N3.frac (339112687330386160540483816332820284138121) (40337686969297077871785399324978025000000) := rfl
  have hInt10 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (322701495754376622974283194599824200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (339112687330386160540483816332820284138121 : Int) * 1 * (322701495754376622974283194599824200000000 : Int) = (339112687330386160540483816332820284138121 : Int) * 40337686969297077871785399324978025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F00LogArgument / pow2z q11EdgeS002G004082F00LogK) = N3.frac (339112687330386160540483816332820284138121) (322701495754376622974283194599824200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (322701495754376622974283194599824200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1155427996931 : Int) * 322701495754376622974283194599824200000000 ≤ (339112687330386160540483816332820284138121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9637022781993780673294054836723724048896 rfl
  have hInt18 : (339112687330386160540483816332820284138121 : Int) * 1099511627776 < ((1155427996931 : Int)+1) * 322701495754376622974283194599824200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313064472972382842300989139763100475951103 rfl
  have hBridge19 : (rdn (q11EdgeS002G004082F00LogArgument / pow2z q11EdgeS002G004082F00LogK)) = N3.frac (1155427996931) 1099511627776 := root129_rdn_cert (1155427996931 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082F00LogDown = N3.frac (1155427996931) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1155427996931 : Int) * 1099511627776 = (1155427996931 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G004082F00LogArgument / pow2z q11EdgeS002G004082F00LogK)) = q11EdgeS002G004082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082F00LogUp_exact : rup (q11EdgeS002G004082F00LogArgument / pow2z q11EdgeS002G004082F00LogK) = q11EdgeS002G004082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G004082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G004082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F00LogArgument = N3.frac (339112687330386160540483816332820284138121) (40337686969297077871785399324978025000000) := rfl
  have hInt10 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (322701495754376622974283194599824200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (339112687330386160540483816332820284138121 : Int) * 1 * (322701495754376622974283194599824200000000 : Int) = (339112687330386160540483816332820284138121 : Int) * 40337686969297077871785399324978025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F00LogArgument / pow2z q11EdgeS002G004082F00LogK) = N3.frac (339112687330386160540483816332820284138121) (322701495754376622974283194599824200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (322701495754376622974283194599824200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1155427996932 : Int)-1) * 322701495754376622974283194599824200000000 < (339112687330386160540483816332820284138121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9637022781993780673294054836723724048895 rfl
  have hInt18 : (339112687330386160540483816332820284138121 : Int) * 1099511627776 ≤ (1155427996932 : Int) * 322701495754376622974283194599824200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 313064472972382842300989139763100475951104 rfl
  have hBridge19 : (rup (q11EdgeS002G004082F00LogArgument / pow2z q11EdgeS002G004082F00LogK)) = N3.frac (1155427996932) 1099511627776 := root129_rup_cert (1155427996932 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082F00LogUp = N3.frac (288856999233) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1155427996932 : Int) * 274877906944 = (288856999233 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G004082F00LogArgument / pow2z q11EdgeS002G004082F00LogK)) = q11EdgeS002G004082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082F00LogY_exact : logCoordinate q11EdgeS002G004082F00LogDown = q11EdgeS002G004082F00LogY := by
  have hBridge1 : q11EdgeS002G004082F00LogDown = N3.frac (1155427996931) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1155427996931 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (55916369155 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G004082F00LogDown - (1 : Rat)) = N3.frac (55916369155) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1155427996931 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2254939624707 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G004082F00LogDown + (1 : Rat)) = N3.frac (2254939624707) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55916369155 : Int) * 1099511627776 * (2254939624707 : Int) = (55916369155 : Int) * 1099511627776 * (2254939624707 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G004082F00LogDown - (1 : Rat)) / (q11EdgeS002G004082F00LogDown + (1 : Rat))) = N3.frac (55916369155) (2254939624707) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G004082F00LogDown = ((q11EdgeS002G004082F00LogDown - (1 : Rat)) / (q11EdgeS002G004082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G004082F00LogDown = N3.frac (55916369155) (2254939624707) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G004082F00LogY = N3.frac (55916369155) (2254939624707) := rfl
  have hInt23 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55916369155 : Int) * 2254939624707 = (55916369155 : Int) * 2254939624707 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G004082F00LogDown = q11EdgeS002G004082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G004082F00LogH0 : Rat := ((12465498578519324547753601913146185827400188163920930589373619858897297082522925538092614008237545692096114242656586507365388 : Rat) / 12462943126568715188178106427778031628737772631304131333947210752692716095165235434271611827958845876399061230293262687998913)
def q11EdgeS002G004082F00LogH1 : Rat := ((817315608176348775505955159458238672036443955948282947438640542571475402604752117503590196708260019 : Rat) / 2451042132182062102890993164774132436389595949373263557060826133897106488399651972848498782923052537)
def q11EdgeS002G004082F00LogH2 : Rat := ((482249448159637082458997485996350731880996984969150214654517950971935569888 : Rat) / 2410188136430017386639137950460814291012196269924630761616841690616600192565)
def q11EdgeS002G004082F00LogH3 : Rat := ((13549423703076330065713491539015382935720781905291 : Rat) / 94800603820163303029126291361909265901675930352937)
def q11EdgeS002G004082F00LogH4 : Rat := ((2072608132772833710071132 : Rat) / 18644093273937068684398113)
def q11EdgeS002G004082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082F00LogP1 : Rat := ((3126640339478235414025 : Rat) / 5084752711073746004835849)
def q11EdgeS002G004082F00LogP2 : Rat := ((9775879812452575195286571820177663166700625 : Rat) / 25854710132771809917034443098702527064093435550801)
def q11EdgeS002G004082F00LogP3 : Rat := ((30565660175505148059580694767183454706706218255095940990101265625 : Rat) / 131464807441637311998498433661498961327937978359525314270009546760905465049)
def q11EdgeS002G004082F00LogP4 : Rat := ((95567826107517796774232734330514501829248206263312644646082037203577094067848375390625 : Rat) / 668466036049653300788452681302036119015344349829071879198407127426483587745359628958681486251741601)
def q11EdgeS002G004082F00LogP5 : Rat := ((298806220264006413440718120637437801198078165719842906296036396604339640065100478224486846667734167978515625 : Rat) / 3398984489064195051321301753030372262383028899446581272894693841643468025954155118437712316716048875381562153716344369454249)
def q11EdgeS002G004082F00LogP6 : Rat := ((934259581964461398479663513050358578045738685985936356185526107885775186430829213183124477523158343339539579898641192226806640625 : Rat) / 17282995595666777166806277091481577120307353110804222050924420831722371434404580112650422120266702744155333729967057678145095684575842249434960572401)
theorem q11EdgeS002G004082F00LogH6_exact : hsum (q11EdgeS002G004082F00LogY ^ 2) 6 0 = q11EdgeS002G004082F00LogH6 := by
  have hBridge1 : q11EdgeS002G004082F00LogY = N3.frac (55916369155) (2254939624707) := rfl
  have hInt2 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55916369155 : Int) * (55916369155 : Int) * (5084752711073746004835849 : Int) = (3126640339478235414025 : Int) * 2254939624707 * 2254939624707 := rfl
  have hBridge6 : (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogY) = N3.frac (3126640339478235414025) (5084752711073746004835849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F00LogY ^ 2) = (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogY) := pow_two q11EdgeS002G004082F00LogY
  have hBridge8 : (q11EdgeS002G004082F00LogY ^ 2) = N3.frac (3126640339478235414025) (5084752711073746004835849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G004082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G004082F00LogH5_exact : hsum (q11EdgeS002G004082F00LogY ^ 2) 5 1 = q11EdgeS002G004082F00LogH5 := by
  have hBridge1 : q11EdgeS002G004082F00LogY = N3.frac (55916369155) (2254939624707) := rfl
  have hInt2 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55916369155 : Int) * (55916369155 : Int) * (5084752711073746004835849 : Int) = (3126640339478235414025 : Int) * 2254939624707 * 2254939624707 := rfl
  have hBridge6 : (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogY) = N3.frac (3126640339478235414025) (5084752711073746004835849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F00LogY ^ 2) = (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogY) := pow_two q11EdgeS002G004082F00LogY
  have hBridge8 : (q11EdgeS002G004082F00LogY ^ 2) = N3.frac (3126640339478235414025) (5084752711073746004835849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3126640339478235414025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5084752711073746004835849 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G004082F00LogY ^ 2) * q11EdgeS002G004082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082F00LogY ^ 2) * q11EdgeS002G004082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082F00LogY ^ 2) * q11EdgeS002G004082F00LogH6)) = q11EdgeS002G004082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F00LogY ^ 2) 5 0 q11EdgeS002G004082F00LogH6 q11EdgeS002G004082F00LogH5 q11EdgeS002G004082F00LogH6_exact hBridge32
theorem q11EdgeS002G004082F00LogH4_exact : hsum (q11EdgeS002G004082F00LogY ^ 2) 4 2 = q11EdgeS002G004082F00LogH4 := by
  have hBridge1 : q11EdgeS002G004082F00LogY = N3.frac (55916369155) (2254939624707) := rfl
  have hInt2 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55916369155 : Int) * (55916369155 : Int) * (5084752711073746004835849 : Int) = (3126640339478235414025 : Int) * 2254939624707 * 2254939624707 := rfl
  have hBridge6 : (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogY) = N3.frac (3126640339478235414025) (5084752711073746004835849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F00LogY ^ 2) = (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogY) := pow_two q11EdgeS002G004082F00LogY
  have hBridge8 : (q11EdgeS002G004082F00LogY ^ 2) = N3.frac (3126640339478235414025) (5084752711073746004835849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F00LogH4 = N3.frac (2072608132772833710071132) (18644093273937068684398113) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55932279821811206053194339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3126640339478235414025 : Int) * (1 : Int) * (55932279821811206053194339 : Int) = (3126640339478235414025 : Int) * 5084752711073746004835849 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G004082F00LogY ^ 2) * q11EdgeS002G004082F00LogH5) = N3.frac (3126640339478235414025) (55932279821811206053194339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55932279821811206053194339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18644093273937068684398113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55932279821811206053194339 + (3126640339478235414025 : Int) * 9) * (18644093273937068684398113 : Int) = (2072608132772833710071132 : Int) * 9 * 55932279821811206053194339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082F00LogY ^ 2) * q11EdgeS002G004082F00LogH5)) = N3.frac (2072608132772833710071132) (18644093273937068684398113) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18644093273937068684398113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18644093273937068684398113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2072608132772833710071132 : Int) * 18644093273937068684398113 = (2072608132772833710071132 : Int) * 18644093273937068684398113 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082F00LogY ^ 2) * q11EdgeS002G004082F00LogH5)) = q11EdgeS002G004082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F00LogY ^ 2) 4 1 q11EdgeS002G004082F00LogH5 q11EdgeS002G004082F00LogH4 q11EdgeS002G004082F00LogH5_exact hBridge32
theorem q11EdgeS002G004082F00LogH3_exact : hsum (q11EdgeS002G004082F00LogY ^ 2) 3 3 = q11EdgeS002G004082F00LogH3 := by
  have hBridge1 : q11EdgeS002G004082F00LogY = N3.frac (55916369155) (2254939624707) := rfl
  have hInt2 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55916369155 : Int) * (55916369155 : Int) * (5084752711073746004835849 : Int) = (3126640339478235414025 : Int) * 2254939624707 * 2254939624707 := rfl
  have hBridge6 : (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogY) = N3.frac (3126640339478235414025) (5084752711073746004835849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F00LogY ^ 2) = (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogY) := pow_two q11EdgeS002G004082F00LogY
  have hBridge8 : (q11EdgeS002G004082F00LogY ^ 2) = N3.frac (3126640339478235414025) (5084752711073746004835849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F00LogH3 = N3.frac (13549423703076330065713491539015382935720781905291) (94800603820163303029126291361909265901675930352937) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F00LogH4 = N3.frac (2072608132772833710071132) (18644093273937068684398113) := rfl
  have hInt19 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18644093273937068684398113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (94800603820163303029126291361909265901675930352937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3126640339478235414025 : Int) * (2072608132772833710071132 : Int) * (94800603820163303029126291361909265901675930352937 : Int) = (6480300195858204409735630171202092624220426300 : Int) * 5084752711073746004835849 * 18644093273937068684398113 := rfl
  have hBridge23 : ((q11EdgeS002G004082F00LogY ^ 2) * q11EdgeS002G004082F00LogH4) = N3.frac (6480300195858204409735630171202092624220426300) (94800603820163303029126291361909265901675930352937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94800603820163303029126291361909265901675930352937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (94800603820163303029126291361909265901675930352937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 94800603820163303029126291361909265901675930352937 + (6480300195858204409735630171202092624220426300 : Int) * 7) * (94800603820163303029126291361909265901675930352937 : Int) = (13549423703076330065713491539015382935720781905291 : Int) * 7 * 94800603820163303029126291361909265901675930352937 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082F00LogY ^ 2) * q11EdgeS002G004082F00LogH4)) = N3.frac (13549423703076330065713491539015382935720781905291) (94800603820163303029126291361909265901675930352937) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (94800603820163303029126291361909265901675930352937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94800603820163303029126291361909265901675930352937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13549423703076330065713491539015382935720781905291 : Int) * 94800603820163303029126291361909265901675930352937 = (13549423703076330065713491539015382935720781905291 : Int) * 94800603820163303029126291361909265901675930352937 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082F00LogY ^ 2) * q11EdgeS002G004082F00LogH4)) = q11EdgeS002G004082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F00LogY ^ 2) 3 2 q11EdgeS002G004082F00LogH4 q11EdgeS002G004082F00LogH3 q11EdgeS002G004082F00LogH4_exact hBridge32
theorem q11EdgeS002G004082F00LogH2_exact : hsum (q11EdgeS002G004082F00LogY ^ 2) 2 4 = q11EdgeS002G004082F00LogH2 := by
  have hBridge1 : q11EdgeS002G004082F00LogY = N3.frac (55916369155) (2254939624707) := rfl
  have hInt2 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55916369155 : Int) * (55916369155 : Int) * (5084752711073746004835849 : Int) = (3126640339478235414025 : Int) * 2254939624707 * 2254939624707 := rfl
  have hBridge6 : (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogY) = N3.frac (3126640339478235414025) (5084752711073746004835849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F00LogY ^ 2) = (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogY) := pow_two q11EdgeS002G004082F00LogY
  have hBridge8 : (q11EdgeS002G004082F00LogY ^ 2) = N3.frac (3126640339478235414025) (5084752711073746004835849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F00LogH2 = N3.frac (482249448159637082458997485996350731880996984969150214654517950971935569888) (2410188136430017386639137950460814291012196269924630761616841690616600192565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F00LogH3 = N3.frac (13549423703076330065713491539015382935720781905291) (94800603820163303029126291361909265901675930352937) := rfl
  have hInt19 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94800603820163303029126291361909265901675930352937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (482037627286003477327827590092162858202439253984926152323368338123320038513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3126640339478235414025 : Int) * (13549423703076330065713491539015382935720781905291 : Int) * (482037627286003477327827590092162858202439253984926152323368338123320038513 : Int) = (42364174726721026233979180837574735711546196844812466229922569723106275 : Int) * 5084752711073746004835849 * 94800603820163303029126291361909265901675930352937 := rfl
  have hBridge23 : ((q11EdgeS002G004082F00LogY ^ 2) * q11EdgeS002G004082F00LogH3) = N3.frac (42364174726721026233979180837574735711546196844812466229922569723106275) (482037627286003477327827590092162858202439253984926152323368338123320038513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (482037627286003477327827590092162858202439253984926152323368338123320038513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2410188136430017386639137950460814291012196269924630761616841690616600192565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 482037627286003477327827590092162858202439253984926152323368338123320038513 + (42364174726721026233979180837574735711546196844812466229922569723106275 : Int) * 5) * (2410188136430017386639137950460814291012196269924630761616841690616600192565 : Int) = (482249448159637082458997485996350731880996984969150214654517950971935569888 : Int) * 5 * 482037627286003477327827590092162858202439253984926152323368338123320038513 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082F00LogY ^ 2) * q11EdgeS002G004082F00LogH3)) = N3.frac (482249448159637082458997485996350731880996984969150214654517950971935569888) (2410188136430017386639137950460814291012196269924630761616841690616600192565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2410188136430017386639137950460814291012196269924630761616841690616600192565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2410188136430017386639137950460814291012196269924630761616841690616600192565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (482249448159637082458997485996350731880996984969150214654517950971935569888 : Int) * 2410188136430017386639137950460814291012196269924630761616841690616600192565 = (482249448159637082458997485996350731880996984969150214654517950971935569888 : Int) * 2410188136430017386639137950460814291012196269924630761616841690616600192565 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082F00LogY ^ 2) * q11EdgeS002G004082F00LogH3)) = q11EdgeS002G004082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F00LogY ^ 2) 2 3 q11EdgeS002G004082F00LogH3 q11EdgeS002G004082F00LogH2 q11EdgeS002G004082F00LogH3_exact hBridge32
theorem q11EdgeS002G004082F00LogH1_exact : hsum (q11EdgeS002G004082F00LogY ^ 2) 1 5 = q11EdgeS002G004082F00LogH1 := by
  have hBridge1 : q11EdgeS002G004082F00LogY = N3.frac (55916369155) (2254939624707) := rfl
  have hInt2 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55916369155 : Int) * (55916369155 : Int) * (5084752711073746004835849 : Int) = (3126640339478235414025 : Int) * 2254939624707 * 2254939624707 := rfl
  have hBridge6 : (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogY) = N3.frac (3126640339478235414025) (5084752711073746004835849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F00LogY ^ 2) = (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogY) := pow_two q11EdgeS002G004082F00LogY
  have hBridge8 : (q11EdgeS002G004082F00LogY ^ 2) = N3.frac (3126640339478235414025) (5084752711073746004835849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F00LogH1 = N3.frac (817315608176348775505955159458238672036443955948282947438640542571475402604752117503590196708260019) (2451042132182062102890993164774132436389595949373263557060826133897106488399651972848498782923052537) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F00LogH2 = N3.frac (482249448159637082458997485996350731880996984969150214654517950971935569888) (2410188136430017386639137950460814291012196269924630761616841690616600192565) := rfl
  have hInt19 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2410188136430017386639137950460814291012196269924630761616841690616600192565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2451042132182062102890993164774132436389595949373263557060826133897106488399651972848498782923052537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3126640339478235414025 : Int) * (482249448159637082458997485996350731880996984969150214654517950971935569888 : Int) * (2451042132182062102890993164774132436389595949373263557060826133897106488399651972848498782923052537 : Int) = (301564115661407875624104533527859906578639490528428418365164605773239804868126554090602400575840 : Int) * 5084752711073746004835849 * 2410188136430017386639137950460814291012196269924630761616841690616600192565 := rfl
  have hBridge23 : ((q11EdgeS002G004082F00LogY ^ 2) * q11EdgeS002G004082F00LogH2) = N3.frac (301564115661407875624104533527859906578639490528428418365164605773239804868126554090602400575840) (2451042132182062102890993164774132436389595949373263557060826133897106488399651972848498782923052537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2451042132182062102890993164774132436389595949373263557060826133897106488399651972848498782923052537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2451042132182062102890993164774132436389595949373263557060826133897106488399651972848498782923052537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2451042132182062102890993164774132436389595949373263557060826133897106488399651972848498782923052537 + (301564115661407875624104533527859906578639490528428418365164605773239804868126554090602400575840 : Int) * 3) * (2451042132182062102890993164774132436389595949373263557060826133897106488399651972848498782923052537 : Int) = (817315608176348775505955159458238672036443955948282947438640542571475402604752117503590196708260019 : Int) * 3 * 2451042132182062102890993164774132436389595949373263557060826133897106488399651972848498782923052537 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082F00LogY ^ 2) * q11EdgeS002G004082F00LogH2)) = N3.frac (817315608176348775505955159458238672036443955948282947438640542571475402604752117503590196708260019) (2451042132182062102890993164774132436389595949373263557060826133897106488399651972848498782923052537) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2451042132182062102890993164774132436389595949373263557060826133897106488399651972848498782923052537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2451042132182062102890993164774132436389595949373263557060826133897106488399651972848498782923052537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (817315608176348775505955159458238672036443955948282947438640542571475402604752117503590196708260019 : Int) * 2451042132182062102890993164774132436389595949373263557060826133897106488399651972848498782923052537 = (817315608176348775505955159458238672036443955948282947438640542571475402604752117503590196708260019 : Int) * 2451042132182062102890993164774132436389595949373263557060826133897106488399651972848498782923052537 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082F00LogY ^ 2) * q11EdgeS002G004082F00LogH2)) = q11EdgeS002G004082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F00LogY ^ 2) 1 4 q11EdgeS002G004082F00LogH2 q11EdgeS002G004082F00LogH1 q11EdgeS002G004082F00LogH2_exact hBridge32
theorem q11EdgeS002G004082F00LogH0_exact : hsum (q11EdgeS002G004082F00LogY ^ 2) 0 6 = q11EdgeS002G004082F00LogH0 := by
  have hBridge1 : q11EdgeS002G004082F00LogY = N3.frac (55916369155) (2254939624707) := rfl
  have hInt2 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55916369155 : Int) * (55916369155 : Int) * (5084752711073746004835849 : Int) = (3126640339478235414025 : Int) * 2254939624707 * 2254939624707 := rfl
  have hBridge6 : (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogY) = N3.frac (3126640339478235414025) (5084752711073746004835849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F00LogY ^ 2) = (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogY) := pow_two q11EdgeS002G004082F00LogY
  have hBridge8 : (q11EdgeS002G004082F00LogY ^ 2) = N3.frac (3126640339478235414025) (5084752711073746004835849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F00LogH0 = N3.frac (12465498578519324547753601913146185827400188163920930589373619858897297082522925538092614008237545692096114242656586507365388) (12462943126568715188178106427778031628737772631304131333947210752692716095165235434271611827958845876399061230293262687998913) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F00LogH1 = N3.frac (817315608176348775505955159458238672036443955948282947438640542571475402604752117503590196708260019) (2451042132182062102890993164774132436389595949373263557060826133897106488399651972848498782923052537) := rfl
  have hInt19 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2451042132182062102890993164774132436389595949373263557060826133897106488399651972848498782923052537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12462943126568715188178106427778031628737772631304131333947210752692716095165235434271611827958845876399061230293262687998913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3126640339478235414025 : Int) * (817315608176348775505955159458238672036443955948282947438640542571475402604752117503590196708260019 : Int) * (12462943126568715188178106427778031628737772631304131333947210752692716095165235434271611827958845876399061230293262687998913 : Int) = (2555451950609359575495485368154198662415532616799255426409106204580987357690103821002180278699815697053012363323819366475 : Int) * 5084752711073746004835849 * 2451042132182062102890993164774132436389595949373263557060826133897106488399651972848498782923052537 := rfl
  have hBridge23 : ((q11EdgeS002G004082F00LogY ^ 2) * q11EdgeS002G004082F00LogH1) = N3.frac (2555451950609359575495485368154198662415532616799255426409106204580987357690103821002180278699815697053012363323819366475) (12462943126568715188178106427778031628737772631304131333947210752692716095165235434271611827958845876399061230293262687998913) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12462943126568715188178106427778031628737772631304131333947210752692716095165235434271611827958845876399061230293262687998913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12462943126568715188178106427778031628737772631304131333947210752692716095165235434271611827958845876399061230293262687998913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12462943126568715188178106427778031628737772631304131333947210752692716095165235434271611827958845876399061230293262687998913 + (2555451950609359575495485368154198662415532616799255426409106204580987357690103821002180278699815697053012363323819366475 : Int) * 1) * (12462943126568715188178106427778031628737772631304131333947210752692716095165235434271611827958845876399061230293262687998913 : Int) = (12465498578519324547753601913146185827400188163920930589373619858897297082522925538092614008237545692096114242656586507365388 : Int) * 1 * 12462943126568715188178106427778031628737772631304131333947210752692716095165235434271611827958845876399061230293262687998913 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082F00LogY ^ 2) * q11EdgeS002G004082F00LogH1)) = N3.frac (12465498578519324547753601913146185827400188163920930589373619858897297082522925538092614008237545692096114242656586507365388) (12462943126568715188178106427778031628737772631304131333947210752692716095165235434271611827958845876399061230293262687998913) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12462943126568715188178106427778031628737772631304131333947210752692716095165235434271611827958845876399061230293262687998913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12462943126568715188178106427778031628737772631304131333947210752692716095165235434271611827958845876399061230293262687998913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12465498578519324547753601913146185827400188163920930589373619858897297082522925538092614008237545692096114242656586507365388 : Int) * 12462943126568715188178106427778031628737772631304131333947210752692716095165235434271611827958845876399061230293262687998913 = (12465498578519324547753601913146185827400188163920930589373619858897297082522925538092614008237545692096114242656586507365388 : Int) * 12462943126568715188178106427778031628737772631304131333947210752692716095165235434271611827958845876399061230293262687998913 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082F00LogY ^ 2) * q11EdgeS002G004082F00LogH1)) = q11EdgeS002G004082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F00LogY ^ 2) 0 5 q11EdgeS002G004082F00LogH1 q11EdgeS002G004082F00LogH0 q11EdgeS002G004082F00LogH1_exact hBridge32
theorem q11EdgeS002G004082F00LogP0_exact : (q11EdgeS002G004082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G004082F00LogP0 := by
  have hBridge1 : q11EdgeS002G004082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G004082F00LogP1_exact : (q11EdgeS002G004082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G004082F00LogP1 := by
  have hBridge1 : q11EdgeS002G004082F00LogP1 = N3.frac (3126640339478235414025) (5084752711073746004835849) := rfl
  have hBridge2 : q11EdgeS002G004082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082F00LogY = N3.frac (55916369155) (2254939624707) := rfl
  have hInt4 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55916369155 : Int) * (55916369155 : Int) * (5084752711073746004835849 : Int) = (3126640339478235414025 : Int) * 2254939624707 * 2254939624707 := rfl
  have hBridge8 : (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogY) = N3.frac (3126640339478235414025) (5084752711073746004835849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F00LogY ^ 2) = (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogY) := pow_two q11EdgeS002G004082F00LogY
  have hBridge10 : (q11EdgeS002G004082F00LogY ^ 2) = N3.frac (3126640339478235414025) (5084752711073746004835849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3126640339478235414025 : Int) * (5084752711073746004835849 : Int) = (3126640339478235414025 : Int) * 1 * 5084752711073746004835849 := rfl
  have hBridge15 : (q11EdgeS002G004082F00LogP0 * (q11EdgeS002G004082F00LogY ^ 2)) = N3.frac (3126640339478235414025) (5084752711073746004835849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3126640339478235414025 : Int) * 5084752711073746004835849 = (3126640339478235414025 : Int) * 5084752711073746004835849 := rfl
  have hBridge19 : (q11EdgeS002G004082F00LogP0 * (q11EdgeS002G004082F00LogY ^ 2)) = q11EdgeS002G004082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F00LogY ^ 2) 0 q11EdgeS002G004082F00LogP0 q11EdgeS002G004082F00LogP1 q11EdgeS002G004082F00LogP0_exact hBridge19
theorem q11EdgeS002G004082F00LogP2_exact : (q11EdgeS002G004082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G004082F00LogP2 := by
  have hBridge1 : q11EdgeS002G004082F00LogP2 = N3.frac (9775879812452575195286571820177663166700625) (25854710132771809917034443098702527064093435550801) := rfl
  have hBridge2 : q11EdgeS002G004082F00LogP1 = N3.frac (3126640339478235414025) (5084752711073746004835849) := rfl
  have hBridge3 : q11EdgeS002G004082F00LogY = N3.frac (55916369155) (2254939624707) := rfl
  have hInt4 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55916369155 : Int) * (55916369155 : Int) * (5084752711073746004835849 : Int) = (3126640339478235414025 : Int) * 2254939624707 * 2254939624707 := rfl
  have hBridge8 : (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogY) = N3.frac (3126640339478235414025) (5084752711073746004835849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F00LogY ^ 2) = (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogY) := pow_two q11EdgeS002G004082F00LogY
  have hBridge10 : (q11EdgeS002G004082F00LogY ^ 2) = N3.frac (3126640339478235414025) (5084752711073746004835849) := hBridge9.trans hBridge8
  have hInt11 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25854710132771809917034443098702527064093435550801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3126640339478235414025 : Int) * (3126640339478235414025 : Int) * (25854710132771809917034443098702527064093435550801 : Int) = (9775879812452575195286571820177663166700625 : Int) * 5084752711073746004835849 * 5084752711073746004835849 := rfl
  have hBridge15 : (q11EdgeS002G004082F00LogP1 * (q11EdgeS002G004082F00LogY ^ 2)) = N3.frac (9775879812452575195286571820177663166700625) (25854710132771809917034443098702527064093435550801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25854710132771809917034443098702527064093435550801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25854710132771809917034443098702527064093435550801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9775879812452575195286571820177663166700625 : Int) * 25854710132771809917034443098702527064093435550801 = (9775879812452575195286571820177663166700625 : Int) * 25854710132771809917034443098702527064093435550801 := rfl
  have hBridge19 : (q11EdgeS002G004082F00LogP1 * (q11EdgeS002G004082F00LogY ^ 2)) = q11EdgeS002G004082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F00LogY ^ 2) 1 q11EdgeS002G004082F00LogP1 q11EdgeS002G004082F00LogP2 q11EdgeS002G004082F00LogP1_exact hBridge19
theorem q11EdgeS002G004082F00LogP3_exact : (q11EdgeS002G004082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G004082F00LogP3 := by
  have hBridge1 : q11EdgeS002G004082F00LogP3 = N3.frac (30565660175505148059580694767183454706706218255095940990101265625) (131464807441637311998498433661498961327937978359525314270009546760905465049) := rfl
  have hBridge2 : q11EdgeS002G004082F00LogP2 = N3.frac (9775879812452575195286571820177663166700625) (25854710132771809917034443098702527064093435550801) := rfl
  have hBridge3 : q11EdgeS002G004082F00LogY = N3.frac (55916369155) (2254939624707) := rfl
  have hInt4 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55916369155 : Int) * (55916369155 : Int) * (5084752711073746004835849 : Int) = (3126640339478235414025 : Int) * 2254939624707 * 2254939624707 := rfl
  have hBridge8 : (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogY) = N3.frac (3126640339478235414025) (5084752711073746004835849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F00LogY ^ 2) = (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogY) := pow_two q11EdgeS002G004082F00LogY
  have hBridge10 : (q11EdgeS002G004082F00LogY ^ 2) = N3.frac (3126640339478235414025) (5084752711073746004835849) := hBridge9.trans hBridge8
  have hInt11 : (25854710132771809917034443098702527064093435550801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (131464807441637311998498433661498961327937978359525314270009546760905465049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9775879812452575195286571820177663166700625 : Int) * (3126640339478235414025 : Int) * (131464807441637311998498433661498961327937978359525314270009546760905465049 : Int) = (30565660175505148059580694767183454706706218255095940990101265625 : Int) * 25854710132771809917034443098702527064093435550801 * 5084752711073746004835849 := rfl
  have hBridge15 : (q11EdgeS002G004082F00LogP2 * (q11EdgeS002G004082F00LogY ^ 2)) = N3.frac (30565660175505148059580694767183454706706218255095940990101265625) (131464807441637311998498433661498961327937978359525314270009546760905465049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (131464807441637311998498433661498961327937978359525314270009546760905465049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (131464807441637311998498433661498961327937978359525314270009546760905465049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30565660175505148059580694767183454706706218255095940990101265625 : Int) * 131464807441637311998498433661498961327937978359525314270009546760905465049 = (30565660175505148059580694767183454706706218255095940990101265625 : Int) * 131464807441637311998498433661498961327937978359525314270009546760905465049 := rfl
  have hBridge19 : (q11EdgeS002G004082F00LogP2 * (q11EdgeS002G004082F00LogY ^ 2)) = q11EdgeS002G004082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F00LogY ^ 2) 2 q11EdgeS002G004082F00LogP2 q11EdgeS002G004082F00LogP3 q11EdgeS002G004082F00LogP2_exact hBridge19
theorem q11EdgeS002G004082F00LogP4_exact : (q11EdgeS002G004082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G004082F00LogP4 := by
  have hBridge1 : q11EdgeS002G004082F00LogP4 = N3.frac (95567826107517796774232734330514501829248206263312644646082037203577094067848375390625) (668466036049653300788452681302036119015344349829071879198407127426483587745359628958681486251741601) := rfl
  have hBridge2 : q11EdgeS002G004082F00LogP3 = N3.frac (30565660175505148059580694767183454706706218255095940990101265625) (131464807441637311998498433661498961327937978359525314270009546760905465049) := rfl
  have hBridge3 : q11EdgeS002G004082F00LogY = N3.frac (55916369155) (2254939624707) := rfl
  have hInt4 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55916369155 : Int) * (55916369155 : Int) * (5084752711073746004835849 : Int) = (3126640339478235414025 : Int) * 2254939624707 * 2254939624707 := rfl
  have hBridge8 : (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogY) = N3.frac (3126640339478235414025) (5084752711073746004835849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F00LogY ^ 2) = (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogY) := pow_two q11EdgeS002G004082F00LogY
  have hBridge10 : (q11EdgeS002G004082F00LogY ^ 2) = N3.frac (3126640339478235414025) (5084752711073746004835849) := hBridge9.trans hBridge8
  have hInt11 : (131464807441637311998498433661498961327937978359525314270009546760905465049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (668466036049653300788452681302036119015344349829071879198407127426483587745359628958681486251741601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30565660175505148059580694767183454706706218255095940990101265625 : Int) * (3126640339478235414025 : Int) * (668466036049653300788452681302036119015344349829071879198407127426483587745359628958681486251741601 : Int) = (95567826107517796774232734330514501829248206263312644646082037203577094067848375390625 : Int) * 131464807441637311998498433661498961327937978359525314270009546760905465049 * 5084752711073746004835849 := rfl
  have hBridge15 : (q11EdgeS002G004082F00LogP3 * (q11EdgeS002G004082F00LogY ^ 2)) = N3.frac (95567826107517796774232734330514501829248206263312644646082037203577094067848375390625) (668466036049653300788452681302036119015344349829071879198407127426483587745359628958681486251741601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (668466036049653300788452681302036119015344349829071879198407127426483587745359628958681486251741601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (668466036049653300788452681302036119015344349829071879198407127426483587745359628958681486251741601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95567826107517796774232734330514501829248206263312644646082037203577094067848375390625 : Int) * 668466036049653300788452681302036119015344349829071879198407127426483587745359628958681486251741601 = (95567826107517796774232734330514501829248206263312644646082037203577094067848375390625 : Int) * 668466036049653300788452681302036119015344349829071879198407127426483587745359628958681486251741601 := rfl
  have hBridge19 : (q11EdgeS002G004082F00LogP3 * (q11EdgeS002G004082F00LogY ^ 2)) = q11EdgeS002G004082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F00LogY ^ 2) 3 q11EdgeS002G004082F00LogP3 q11EdgeS002G004082F00LogP4 q11EdgeS002G004082F00LogP3_exact hBridge19
theorem q11EdgeS002G004082F00LogP5_exact : (q11EdgeS002G004082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G004082F00LogP5 := by
  have hBridge1 : q11EdgeS002G004082F00LogP5 = N3.frac (298806220264006413440718120637437801198078165719842906296036396604339640065100478224486846667734167978515625) (3398984489064195051321301753030372262383028899446581272894693841643468025954155118437712316716048875381562153716344369454249) := rfl
  have hBridge2 : q11EdgeS002G004082F00LogP4 = N3.frac (95567826107517796774232734330514501829248206263312644646082037203577094067848375390625) (668466036049653300788452681302036119015344349829071879198407127426483587745359628958681486251741601) := rfl
  have hBridge3 : q11EdgeS002G004082F00LogY = N3.frac (55916369155) (2254939624707) := rfl
  have hInt4 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55916369155 : Int) * (55916369155 : Int) * (5084752711073746004835849 : Int) = (3126640339478235414025 : Int) * 2254939624707 * 2254939624707 := rfl
  have hBridge8 : (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogY) = N3.frac (3126640339478235414025) (5084752711073746004835849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F00LogY ^ 2) = (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogY) := pow_two q11EdgeS002G004082F00LogY
  have hBridge10 : (q11EdgeS002G004082F00LogY ^ 2) = N3.frac (3126640339478235414025) (5084752711073746004835849) := hBridge9.trans hBridge8
  have hInt11 : (668466036049653300788452681302036119015344349829071879198407127426483587745359628958681486251741601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3398984489064195051321301753030372262383028899446581272894693841643468025954155118437712316716048875381562153716344369454249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95567826107517796774232734330514501829248206263312644646082037203577094067848375390625 : Int) * (3126640339478235414025 : Int) * (3398984489064195051321301753030372262383028899446581272894693841643468025954155118437712316716048875381562153716344369454249 : Int) = (298806220264006413440718120637437801198078165719842906296036396604339640065100478224486846667734167978515625 : Int) * 668466036049653300788452681302036119015344349829071879198407127426483587745359628958681486251741601 * 5084752711073746004835849 := rfl
  have hBridge15 : (q11EdgeS002G004082F00LogP4 * (q11EdgeS002G004082F00LogY ^ 2)) = N3.frac (298806220264006413440718120637437801198078165719842906296036396604339640065100478224486846667734167978515625) (3398984489064195051321301753030372262383028899446581272894693841643468025954155118437712316716048875381562153716344369454249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3398984489064195051321301753030372262383028899446581272894693841643468025954155118437712316716048875381562153716344369454249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3398984489064195051321301753030372262383028899446581272894693841643468025954155118437712316716048875381562153716344369454249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (298806220264006413440718120637437801198078165719842906296036396604339640065100478224486846667734167978515625 : Int) * 3398984489064195051321301753030372262383028899446581272894693841643468025954155118437712316716048875381562153716344369454249 = (298806220264006413440718120637437801198078165719842906296036396604339640065100478224486846667734167978515625 : Int) * 3398984489064195051321301753030372262383028899446581272894693841643468025954155118437712316716048875381562153716344369454249 := rfl
  have hBridge19 : (q11EdgeS002G004082F00LogP4 * (q11EdgeS002G004082F00LogY ^ 2)) = q11EdgeS002G004082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F00LogY ^ 2) 4 q11EdgeS002G004082F00LogP4 q11EdgeS002G004082F00LogP5 q11EdgeS002G004082F00LogP4_exact hBridge19
theorem q11EdgeS002G004082F00LogP6_exact : (q11EdgeS002G004082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G004082F00LogP6 := by
  have hBridge1 : q11EdgeS002G004082F00LogP6 = N3.frac (934259581964461398479663513050358578045738685985936356185526107885775186430829213183124477523158343339539579898641192226806640625) (17282995595666777166806277091481577120307353110804222050924420831722371434404580112650422120266702744155333729967057678145095684575842249434960572401) := rfl
  have hBridge2 : q11EdgeS002G004082F00LogP5 = N3.frac (298806220264006413440718120637437801198078165719842906296036396604339640065100478224486846667734167978515625) (3398984489064195051321301753030372262383028899446581272894693841643468025954155118437712316716048875381562153716344369454249) := rfl
  have hBridge3 : q11EdgeS002G004082F00LogY = N3.frac (55916369155) (2254939624707) := rfl
  have hInt4 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55916369155 : Int) * (55916369155 : Int) * (5084752711073746004835849 : Int) = (3126640339478235414025 : Int) * 2254939624707 * 2254939624707 := rfl
  have hBridge8 : (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogY) = N3.frac (3126640339478235414025) (5084752711073746004835849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F00LogY ^ 2) = (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogY) := pow_two q11EdgeS002G004082F00LogY
  have hBridge10 : (q11EdgeS002G004082F00LogY ^ 2) = N3.frac (3126640339478235414025) (5084752711073746004835849) := hBridge9.trans hBridge8
  have hInt11 : (3398984489064195051321301753030372262383028899446581272894693841643468025954155118437712316716048875381562153716344369454249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17282995595666777166806277091481577120307353110804222050924420831722371434404580112650422120266702744155333729967057678145095684575842249434960572401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (298806220264006413440718120637437801198078165719842906296036396604339640065100478224486846667734167978515625 : Int) * (3126640339478235414025 : Int) * (17282995595666777166806277091481577120307353110804222050924420831722371434404580112650422120266702744155333729967057678145095684575842249434960572401 : Int) = (934259581964461398479663513050358578045738685985936356185526107885775186430829213183124477523158343339539579898641192226806640625 : Int) * 3398984489064195051321301753030372262383028899446581272894693841643468025954155118437712316716048875381562153716344369454249 * 5084752711073746004835849 := rfl
  have hBridge15 : (q11EdgeS002G004082F00LogP5 * (q11EdgeS002G004082F00LogY ^ 2)) = N3.frac (934259581964461398479663513050358578045738685985936356185526107885775186430829213183124477523158343339539579898641192226806640625) (17282995595666777166806277091481577120307353110804222050924420831722371434404580112650422120266702744155333729967057678145095684575842249434960572401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17282995595666777166806277091481577120307353110804222050924420831722371434404580112650422120266702744155333729967057678145095684575842249434960572401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17282995595666777166806277091481577120307353110804222050924420831722371434404580112650422120266702744155333729967057678145095684575842249434960572401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (934259581964461398479663513050358578045738685985936356185526107885775186430829213183124477523158343339539579898641192226806640625 : Int) * 17282995595666777166806277091481577120307353110804222050924420831722371434404580112650422120266702744155333729967057678145095684575842249434960572401 = (934259581964461398479663513050358578045738685985936356185526107885775186430829213183124477523158343339539579898641192226806640625 : Int) * 17282995595666777166806277091481577120307353110804222050924420831722371434404580112650422120266702744155333729967057678145095684575842249434960572401 := rfl
  have hBridge19 : (q11EdgeS002G004082F00LogP5 * (q11EdgeS002G004082F00LogY ^ 2)) = q11EdgeS002G004082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F00LogY ^ 2) 5 q11EdgeS002G004082F00LogP5 q11EdgeS002G004082F00LogP6 q11EdgeS002G004082F00LogP5_exact hBridge19
def q11EdgeS002G004082F00LogPositive : QI := ⟨((585227782665 : Rat) / 274877906944), ((1170455565331 : Rat) / 549755813888)⟩
theorem q11EdgeS002G004082F00LogPositive_exact : logPos q11EdgeS002G004082F00LogArgument q11EdgeS002G004082F00LogK = q11EdgeS002G004082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G004082F00LogArgument q11EdgeS002G004082F00LogK q11EdgeS002G004082F00LogDown q11EdgeS002G004082F00LogUp q11EdgeS002G004082F00LogY q11EdgeS002G004082F00LogH0 q11EdgeS002G004082F00LogP6 q11EdgeS002G004082F00LogPositive
    q11EdgeS002G004082F00LogDown_exact q11EdgeS002G004082F00LogUp_exact q11EdgeS002G004082F00LogY_exact q11EdgeS002G004082F00LogH0_exact q11EdgeS002G004082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F00LogDown = N3.frac (1155427996931) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G004082F00LogUp = N3.frac (288856999233) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G004082F00LogY = N3.frac (55916369155) (2254939624707) := rfl
  have hBridge7 : q11EdgeS002G004082F00LogH0 = N3.frac (12465498578519324547753601913146185827400188163920930589373619858897297082522925538092614008237545692096114242656586507365388) (12462943126568715188178106427778031628737772631304131333947210752692716095165235434271611827958845876399061230293262687998913) := rfl
  have hBridge8 : q11EdgeS002G004082F00LogP6 = N3.frac (934259581964461398479663513050358578045738685985936356185526107885775186430829213183124477523158343339539579898641192226806640625) (17282995595666777166806277091481577120307353110804222050924420831722371434404580112650422120266702744155333729967057678145095684575842249434960572401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1155427996931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1155427996930 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G004082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2254939624707 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2254939624706 rfl
  have hInt15 : (0 : Int) * 2254939624707 ≤ (55916369155 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55916369155 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G004082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12462943126568715188178106427778031628737772631304131333947210752692716095165235434271611827958845876399061230293262687998913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28103184296569543827077510191327699040805128973348033790149562703626348221324394487309726541241502170368153639204603465226834913043943491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55916369155 : Int) * (12465498578519324547753601913146185827400188163920930589373619858897297082522925538092614008237545692096114242656586507365388 : Int) * (28103184296569543827077510191327699040805128973348033790149562703626348221324394487309726541241502170368153639204603465226834913043943491 : Int) = (697025420217614304713443830556396374205138035290264407066547048248740274898056403138563619463534815850426289733438939038035161877807140 : Int) * 2254939624707 * 12462943126568715188178106427778031628737772631304131333947210752692716095165235434271611827958845876399061230293262687998913 := rfl
  have hBridge21 : (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogH0) = N3.frac (697025420217614304713443830556396374205138035290264407066547048248740274898056403138563619463534815850426289733438939038035161877807140) (28103184296569543827077510191327699040805128973348033790149562703626348221324394487309726541241502170368153639204603465226834913043943491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (28103184296569543827077510191327699040805128973348033790149562703626348221324394487309726541241502170368153639204603465226834913043943491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28103184296569543827077510191327699040805128973348033790149562703626348221324394487309726541241502170368153639204603465226834913043943491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (697025420217614304713443830556396374205138035290264407066547048248740274898056403138563619463534815850426289733438939038035161877807140 : Int) * (28103184296569543827077510191327699040805128973348033790149562703626348221324394487309726541241502170368153639204603465226834913043943491 : Int) = (1394050840435228609426887661112792748410276070580528814133094096497480549796112806277127238927069631700852579466877878076070323755614280 : Int) * 1 * 28103184296569543827077510191327699040805128973348033790149562703626348221324394487309726541241502170368153639204603465226834913043943491 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogH0)) = N3.frac (1394050840435228609426887661112792748410276070580528814133094096497480549796112806277127238927069631700852579466877878076070323755614280) (28103184296569543827077510191327699040805128973348033790149562703626348221324394487309726541241502170368153639204603465226834913043943491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17282995595666777166806277091481577120307353110804222050924420831722371434404580112650422120266702744155333729967057678145095684575842249434960572401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (38972111602305576419946343202437319018270340612169401458462607352705377042712321147221858638959329904653955278764255520229524858870054970419304675935252841911507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55916369155 : Int) * (934259581964461398479663513050358578045738685985936356185526107885775186430829213183124477523158343339539579898641192226806640625 : Int) * (38972111602305576419946343202437319018270340612169401458462607352705377042712321147221858638959329904653955278764255520229524858870054970419304675935252841911507 : Int) = (52240403671720803648136420755908010355126402840254242430805445516431361897805193157105780901501421987691930657346038387443436603992919921875 : Int) * 2254939624707 * 17282995595666777166806277091481577120307353110804222050924420831722371434404580112650422120266702744155333729967057678145095684575842249434960572401 := rfl
  have hBridge31 : (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogP6) = N3.frac (52240403671720803648136420755908010355126402840254242430805445516431361897805193157105780901501421987691930657346038387443436603992919921875) (38972111602305576419946343202437319018270340612169401458462607352705377042712321147221858638959329904653955278764255520229524858870054970419304675935252841911507) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2254939624707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (55916369155 : Int) * (55916369155 : Int) * (5084752711073746004835849 : Int) = (3126640339478235414025 : Int) * 2254939624707 * 2254939624707 := rfl
  have hBridge36 : (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogY) = N3.frac (3126640339478235414025) (5084752711073746004835849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G004082F00LogY ^ 2) = (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogY) := pow_two q11EdgeS002G004082F00LogY
  have hBridge38 : (q11EdgeS002G004082F00LogY ^ 2) = N3.frac (3126640339478235414025) (5084752711073746004835849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5084752711073746004835849 - (3126640339478235414025 : Int) * 1) * (5084752711073746004835849 : Int) = (5081626070734267769421824 : Int) * 1 * 5084752711073746004835849 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G004082F00LogY ^ 2)) = N3.frac (5081626070734267769421824) (5084752711073746004835849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (38972111602305576419946343202437319018270340612169401458462607352705377042712321147221858638959329904653955278764255520229524858870054970419304675935252841911507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5084752711073746004835849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38948147452390273070939235984794618130666390971514474825401190269871989795070967911725687082035045643970040020397733961562834705278883482396456409034133635858432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5081626070734267769421824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (52240403671720803648136420755908010355126402840254242430805445516431361897805193157105780901501421987691930657346038387443436603992919921875 : Int) * 5084752711073746004835849 * (38948147452390273070939235984794618130666390971514474825401190269871989795070967911725687082035045643970040020397733961562834705278883482396456409034133635858432 : Int) = (52240403671720803648136420755908010355126402840254242430805445516431361897805193157105780901501421987691930657346038387443436603992919921875 : Int) * 38972111602305576419946343202437319018270340612169401458462607352705377042712321147221858638959329904653955278764255520229524858870054970419304675935252841911507 * (5081626070734267769421824 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogP6) / ((1 : Rat) - (q11EdgeS002G004082F00LogY ^ 2))) = N3.frac (52240403671720803648136420755908010355126402840254242430805445516431361897805193157105780901501421987691930657346038387443436603992919921875) (38948147452390273070939235984794618130666390971514474825401190269871989795070967911725687082035045643970040020397733961562834705278883482396456409034133635858432) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38948147452390273070939235984794618130666390971514474825401190269871989795070967911725687082035045643970040020397733961562834705278883482396456409034133635858432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19474073726195136535469617992397309065333195485757237412700595134935994897535483955862843541017522821985020010198866980781417352639441741198228204517066817929216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (52240403671720803648136420755908010355126402840254242430805445516431361897805193157105780901501421987691930657346038387443436603992919921875 : Int) * (19474073726195136535469617992397309065333195485757237412700595134935994897535483955862843541017522821985020010198866980781417352639441741198228204517066817929216 : Int) = (52240403671720803648136420755908010355126402840254242430805445516431361897805193157105780901501421987691930657346038387443436603992919921875 : Int) * 1 * 38948147452390273070939235984794618130666390971514474825401190269871989795070967911725687082035045643970040020397733961562834705278883482396456409034133635858432 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogP6) / ((1 : Rat) - (q11EdgeS002G004082F00LogY ^ 2)))) = N3.frac (52240403671720803648136420755908010355126402840254242430805445516431361897805193157105780901501421987691930657346038387443436603992919921875) (19474073726195136535469617992397309065333195485757237412700595134935994897535483955862843541017522821985020010198866980781417352639441741198228204517066817929216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G004082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G004082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G004082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G004082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((288856999233 : Int) * 1099511627776 - (1155427996931 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G004082F00LogUp - q11EdgeS002G004082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1155427996931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1155427996931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1155427996931 : Int) = (1 : Int) * 1099511627776 * (1155427996931 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G004082F00LogUp - q11EdgeS002G004082F00LogDown) / q11EdgeS002G004082F00LogDown) = N3.frac (1) (1155427996931) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (28103184296569543827077510191327699040805128973348033790149562703626348221324394487309726541241502170368153639204603465226834913043943491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19474073726195136535469617992397309065333195485757237412700595134935994897535483955862843541017522821985020010198866980781417352639441741198228204517066817929216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (214214810988146501890165797916370399718665150343329611539706546484295943872890323514491278951192751041835220112187536788595590879033859153180510249687734997221376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1394050840435228609426887661112792748410276070580528814133094096497480549796112806277127238927069631700852579466877878076070323755614280 : Int) * 19474073726195136535469617992397309065333195485757237412700595134935994897535483955862843541017522821985020010198866980781417352639441741198228204517066817929216 - (52240403671720803648136420755908010355126402840254242430805445516431361897805193157105780901501421987691930657346038387443436603992919921875 : Int) * 28103184296569543827077510191327699040805128973348033790149562703626348221324394487309726541241502170368153639204603465226834913043943491) * (214214810988146501890165797916370399718665150343329611539706546484295943872890323514491278951192751041835220112187536788595590879033859153180510249687734997221376 : Int) = (10626067642027011673136127308766114987836123050167526363507984265129668096696661193248276738044463031783091212566647727110279464411108023335595927628122217929455 : Int) * 28103184296569543827077510191327699040805128973348033790149562703626348221324394487309726541241502170368153639204603465226834913043943491 * 19474073726195136535469617992397309065333195485757237412700595134935994897535483955862843541017522821985020010198866980781417352639441741198228204517066817929216 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogP6) / ((1 : Rat) - (q11EdgeS002G004082F00LogY ^ 2))))) = N3.frac (10626067642027011673136127308766114987836123050167526363507984265129668096696661193248276738044463031783091212566647727110279464411108023335595927628122217929455) (214214810988146501890165797916370399718665150343329611539706546484295943872890323514491278951192751041835220112187536788595590879033859153180510249687734997221376) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G004082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (214214810988146501890165797916370399718665150343329611539706546484295943872890323514491278951192751041835220112187536788595590879033859153180510249687734997221376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (102145581716607333130915545423684310778935027286209874887326501123569461761899148709531440234753013153951273017972725290582461776272706581678633808940761088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((10626067642027011673136127308766114987836123050167526363507984265129668096696661193248276738044463031783091212566647727110279464411108023335595927628122217929455 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 214214810988146501890165797916370399718665150343329611539706546484295943872890323514491278951192751041835220112187536788595590879033859153180510249687734997221376) * (102145581716607333130915545423684310778935027286209874887326501123569461761899148709531440234753013153951273017972725290582461776272706581678633808940761088000000000000000000000 : Int) = (217472669817863956055937289497355155649362040569580156607088425532042407654324549314132283550340391312634743890226596025150110539714296230266591979916737381891910997536711243963 : Int) * 214214810988146501890165797916370399718665150343329611539706546484295943872890323514491278951192751041835220112187536788595590879033859153180510249687734997221376 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogP6) / ((1 : Rat) - (q11EdgeS002G004082F00LogY ^ 2))))) + ((q11EdgeS002G004082F00LogK : Rat) * L2.lo)) = N3.frac (217472669817863956055937289497355155649362040569580156607088425532042407654324549314132283550340391312634743890226596025150110539714296230266591979916737381891910997536711243963) (102145581716607333130915545423684310778935027286209874887326501123569461761899148709531440234753013153951273017972725290582461776272706581678633808940761088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (28103184296569543827077510191327699040805128973348033790149562703626348221324394487309726541241502170368153639204603465226834913043943491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19474073726195136535469617992397309065333195485757237412700595134935994897535483955862843541017522821985020010198866980781417352639441741198228204517066817929216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (214214810988146501890165797916370399718665150343329611539706546484295943872890323514491278951192751041835220112187536788595590879033859153180510249687734997221376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1394050840435228609426887661112792748410276070580528814133094096497480549796112806277127238927069631700852579466877878076070323755614280 : Int) * 19474073726195136535469617992397309065333195485757237412700595134935994897535483955862843541017522821985020010198866980781417352639441741198228204517066817929216 + (52240403671720803648136420755908010355126402840254242430805445516431361897805193157105780901501421987691930657346038387443436603992919921875 : Int) * 28103184296569543827077510191327699040805128973348033790149562703626348221324394487309726541241502170368153639204603465226834913043943491) * (214214810988146501890165797916370399718665150343329611539706546484295943872890323514491278951192751041835220112187536788595590879033859153180510249687734997221376 : Int) = (10626067642027011674285416189543972668095124306797502591320765127615261430174380994609766699796177281239418392399679010839501938872720867859351532915966456210705 : Int) * 28103184296569543827077510191327699040805128973348033790149562703626348221324394487309726541241502170368153639204603465226834913043943491 * 19474073726195136535469617992397309065333195485757237412700595134935994897535483955862843541017522821985020010198866980781417352639441741198228204517066817929216 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogP6) / ((1 : Rat) - (q11EdgeS002G004082F00LogY ^ 2))))) = N3.frac (10626067642027011674285416189543972668095124306797502591320765127615261430174380994609766699796177281239418392399679010839501938872720867859351532915966456210705) (214214810988146501890165797916370399718665150343329611539706546484295943872890323514491278951192751041835220112187536788595590879033859153180510249687734997221376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (214214810988146501890165797916370399718665150343329611539706546484295943872890323514491278951192751041835220112187536788595590879033859153180510249687734997221376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1155427996931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (214214810988146501890165797916370399718665150343329611539706546484295943872890323514491278951192751041835220112187536788595590879033859153180510249687734997221376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((10626067642027011674285416189543972668095124306797502591320765127615261430174380994609766699796177281239418392399679010839501938872720867859351532915966456210705 : Int) * 1155427996931 + (1 : Int) * 214214810988146501890165797916370399718665150343329611539706546484295943872890323514491278951192751041835220112187536788595590879033859153180510249687734997221376) * (214214810988146501890165797916370399718665150343329611539706546484295943872890323514491278951192751041835220112187536788595590879033859153180510249687734997221376 : Int) = (10626067642212410341755076793540547263467451992223456278539338225734319809070933708155232623579854151666045639083292563725703009468505872669255775252811876246801 : Int) * 214214810988146501890165797916370399718665150343329611539706546484295943872890323514491278951192751041835220112187536788595590879033859153180510249687734997221376 * 1155427996931 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogP6) / ((1 : Rat) - (q11EdgeS002G004082F00LogY ^ 2))))) + ((q11EdgeS002G004082F00LogUp - q11EdgeS002G004082F00LogDown) / q11EdgeS002G004082F00LogDown)) = N3.frac (10626067642212410341755076793540547263467451992223456278539338225734319809070933708155232623579854151666045639083292563725703009468505872669255775252811876246801) (214214810988146501890165797916370399718665150343329611539706546484295943872890323514491278951192751041835220112187536788595590879033859153180510249687734997221376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G004082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (214214810988146501890165797916370399718665150343329611539706546484295943872890323514491278951192751041835220112187536788595590879033859153180510249687734997221376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (102145581716607333130915545423684310778935027286209874887326501123569461761899148709531440234753013153951273017972725290582461776272706581678633808940761088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((10626067642212410341755076793540547263467451992223456278539338225734319809070933708155232623579854151666045639083292563725703009468505872669255775252811876246801 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 214214810988146501890165797916370399718665150343329611539706546484295943872890323514491278951192751041835220112187536788595590879033859153180510249687734997221376) * (102145581716607333130915545423684310778935027286209874887326501123569461761899148709531440234753013153951273017972725290582461776272706581678633808940761088000000000000000000000 : Int) = (217472669817952361030522629004333606320225109310331919528511073681358547136342730234904761519106633383036139813540796946085230743397176851079697858871525225489746314551912433477 : Int) * 214214810988146501890165797916370399718665150343329611539706546484295943872890323514491278951192751041835220112187536788595590879033859153180510249687734997221376 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogP6) / ((1 : Rat) - (q11EdgeS002G004082F00LogY ^ 2))))) + ((q11EdgeS002G004082F00LogUp - q11EdgeS002G004082F00LogDown) / q11EdgeS002G004082F00LogDown)) + ((q11EdgeS002G004082F00LogK : Rat) * L2.hi)) = N3.frac (217472669817952361030522629004333606320225109310331919528511073681358547136342730234904761519106633383036139813540796946085230743397176851079697858871525225489746314551912433477) (102145581716607333130915545423684310778935027286209874887326501123569461761899148709531440234753013153951273017972725290582461776272706581678633808940761088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (102145581716607333130915545423684310778935027286209874887326501123569461761899148709531440234753013153951273017972725290582461776272706581678633808940761088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2340911130660 : Int) * 102145581716607333130915545423684310778935027286209874887326501123569461761899148709531440234753013153951273017972725290582461776272706581678633808940761088000000000000000000000 ≤ (217472669817863956055937289497355155649362040569580156607088425532042407654324549314132283550340391312634743890226596025150110539714296230266591979916737381891910997536711243963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85487867643754845886887346396279487364518531420176166948157377773575227658447768672860242977909403027032392081401827606826217502926755818659164240071849308905306167439983116288 rfl
  have hInt114 : (217472669817863956055937289497355155649362040569580156607088425532042407654324549314132283550340391312634743890226596025150110539714296230266591979916737381891910997536711243963 : Int) * 1099511627776 < ((2340911130660 : Int)+1) * 102145581716607333130915545423684310778935027286209874887326501123569461761899148709531440234753013153951273017972725290582461776272706581678633808940761088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16657714072852487244028199027404823414416495866033707939169123349994234103451380036671197256843610126918880936570897683756244273345950763019469568868911779094693832560016883711 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogP6) / ((1 : Rat) - (q11EdgeS002G004082F00LogY ^ 2))))) + ((q11EdgeS002G004082F00LogK : Rat) * L2.lo))) = N3.frac (2340911130660) 1099511627776 := root129_rdn_cert (2340911130660 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (102145581716607333130915545423684310778935027286209874887326501123569461761899148709531440234753013153951273017972725290582461776272706581678633808940761088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2340911130662 : Int)-1) * 102145581716607333130915545423684310778935027286209874887326501123569461761899148709531440234753013153951273017972725290582461776272706581678633808940761088000000000000000000000 < (217472669817952361030522629004333606320225109310331919528511073681358547136342730234904761519106633383036139813540796946085230743397176851079697858871525225489746314551912433477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80544583436970064699449409447767102532136899809023340387933299752077351721562362742597708008647611218928642337521393553832497221557518880794533854123897942270155786109585457151 rfl
  have hInt118 : (217472669817952361030522629004333606320225109310331919528511073681358547136342730234904761519106633383036139813540796946085230743397176851079697858871525225489746314551912433477 : Int) * 1099511627776 ≤ (2340911130662 : Int) * 102145581716607333130915545423684310778935027286209874887326501123569461761899148709531440234753013153951273017972725290582461776272706581678633808940761088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21600998279637268431466135975917208246798127477186534499393201371492110040336785966933732226105401935022630680451331736749964554715187700884099954816863145729844213890414542848 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogP6) / ((1 : Rat) - (q11EdgeS002G004082F00LogY ^ 2))))) + ((q11EdgeS002G004082F00LogUp - q11EdgeS002G004082F00LogDown) / q11EdgeS002G004082F00LogDown)) + ((q11EdgeS002G004082F00LogK : Rat) * L2.hi))) = N3.frac (2340911130662) 1099511627776 := root129_rup_cert (2340911130662 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G004082F00LogPositive.lo = N3.frac (585227782665) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G004082F00LogPositive.hi = N3.frac (1170455565331) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2340911130660 : Int) * 274877906944 = (585227782665 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogP6) / ((1 : Rat) - (q11EdgeS002G004082F00LogY ^ 2))))) + ((q11EdgeS002G004082F00LogK : Rat) * L2.lo))) = q11EdgeS002G004082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2340911130662 : Int) * 549755813888 = (1170455565331 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G004082F00LogY * q11EdgeS002G004082F00LogP6) / ((1 : Rat) - (q11EdgeS002G004082F00LogY ^ 2))))) + ((q11EdgeS002G004082F00LogUp - q11EdgeS002G004082F00LogDown) / q11EdgeS002G004082F00LogDown)) + ((q11EdgeS002G004082F00LogK : Rat) * L2.hi))) = q11EdgeS002G004082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G004082F00LogValue : QI := ⟨((585227782665 : Rat) / 274877906944), ((1170455565331 : Rat) / 549755813888)⟩
theorem q11EdgeS002G004082F00LogValue_exact : logI q11EdgeS002G004082F00LogArgument = q11EdgeS002G004082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G004082F00LogArgument q11EdgeS002G004082F00LogK q11EdgeS002G004082F00LogPositive q11EdgeS002G004082F00LogValue q11EdgeS002G004082F00LogK_exact q11EdgeS002G004082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F00LogArgument = N3.frac (339112687330386160540483816332820284138121) (40337686969297077871785399324978025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40337686969297077871785399324978025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40337686969297077871785399324978024999999 rfl
  have hInt7 : (0 : Int) * 40337686969297077871785399324978025000000 < (339112687330386160540483816332820284138121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 339112687330386160540483816332820284138120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G004082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082F00LogPositive.lo = N3.frac (585227782665) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G004082F00LogPositive.hi = N3.frac (1170455565331) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G004082F00LogValue.lo = N3.frac (585227782665) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G004082F00LogValue.hi = N3.frac (1170455565331) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (585227782665 : Int) * 274877906944 = (585227782665 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G004082F00LogPositive.lo = q11EdgeS002G004082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1170455565331 : Int) * 549755813888 = (1170455565331 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G004082F00LogPositive.hi = q11EdgeS002G004082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G004082F00AtanMagnitude : Rat := ((83082098087550919323 : Rat) / 4246417990000000000)
def q11EdgeS002G004082F00AtanReduced : Rat := ((4246417990000000000 : Rat) / 83082098087550919323)
def q11EdgeS002G004082F00AtanRatio : Rat := ((4246417990000000000 : Rat) / 83082098087550919323)
def q11EdgeS002G004082F00AtanDown : Rat := ((28098628127 : Rat) / 549755813888)
def q11EdgeS002G004082F00AtanUp : Rat := ((56197256255 : Rat) / 1099511627776)
def q11EdgeS002G004082F00AtanIndex : Nat := 0
theorem q11EdgeS002G004082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G004082F00AtanArgument = q11EdgeS002G004082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G004082F00AtanArgument = N3.frac (83082098087550919323) (4246417990000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4246417990000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4246417989999999999 rfl
  have hInt5 : (0 : Int) * 4246417990000000000 ≤ (83082098087550919323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83082098087550919323 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G004082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G004082F00AtanMagnitude = N3.frac (83082098087550919323) (4246417990000000000) := rfl
  have hInt8 : (4246417990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4246417990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (83082098087550919323 : Int) * 4246417990000000000 = (83082098087550919323 : Int) * 4246417990000000000 := rfl
  have hBridge11 : q11EdgeS002G004082F00AtanArgument = q11EdgeS002G004082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G004082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G004082F00AtanMagnitude = q11EdgeS002G004082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G004082F00AtanMagnitude = N3.frac (83082098087550919323) (4246417990000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4246417990000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4246417989999999999 rfl
  have hInt5 : (1 : Int) * 4246417990000000000 < (83082098087550919323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78835680097550919322 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G004082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4246417990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83082098087550919323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (83082098087550919323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4246417990000000000 * (83082098087550919323 : Int) = (4246417990000000000 : Int) * 1 * (83082098087550919323 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G004082F00AtanMagnitude) = N3.frac (4246417990000000000) (83082098087550919323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G004082F00AtanReduced = N3.frac (4246417990000000000) (83082098087550919323) := rfl
  have hInt14 : (83082098087550919323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (83082098087550919323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4246417990000000000 : Int) * 83082098087550919323 = (4246417990000000000 : Int) * 83082098087550919323 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G004082F00AtanMagnitude) = q11EdgeS002G004082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G004082F00AtanIndex_exact : atIdx q11EdgeS002G004082F00AtanReduced = q11EdgeS002G004082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G004082F00AtanReduced = N3.frac (4246417990000000000) (83082098087550919323) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (83082098087550919323 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83082098087550919322 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4246417990000000000 : Int) * 8 < (1 : Int) * 83082098087550919323 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49110754167550919322 rfl
  have hBridge13 : q11EdgeS002G004082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G004082F00AtanIndex]
theorem q11EdgeS002G004082F00AtanRatio_exact : (q11EdgeS002G004082F00AtanReduced - (q11EdgeS002G004082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G004082F00AtanReduced * ((q11EdgeS002G004082F00AtanIndex : Rat) / 4)) = q11EdgeS002G004082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G004082F00AtanReduced = N3.frac (4246417990000000000) (83082098087550919323) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G004082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G004082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G004082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G004082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (83082098087550919323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83082098087550919323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4246417990000000000 : Int) * 1 - (0 : Int) * 83082098087550919323) * (83082098087550919323 : Int) = (4246417990000000000 : Int) * 83082098087550919323 * 1 := rfl
  have hBridge16 : (q11EdgeS002G004082F00AtanReduced - ((q11EdgeS002G004082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (4246417990000000000) (83082098087550919323) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (83082098087550919323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4246417990000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 83082098087550919323 * 1 := rfl
  have hBridge22 : (q11EdgeS002G004082F00AtanReduced * ((q11EdgeS002G004082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G004082F00AtanReduced * ((q11EdgeS002G004082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (83082098087550919323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83082098087550919323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4246417990000000000 : Int) * 1 * (83082098087550919323 : Int) = (4246417990000000000 : Int) * 83082098087550919323 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082F00AtanReduced - ((q11EdgeS002G004082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082F00AtanReduced * ((q11EdgeS002G004082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4246417990000000000) (83082098087550919323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G004082F00AtanRatio = N3.frac (4246417990000000000) (83082098087550919323) := rfl
  have hInt35 : (83082098087550919323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (83082098087550919323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4246417990000000000 : Int) * 83082098087550919323 = (4246417990000000000 : Int) * 83082098087550919323 := rfl
  have hBridge38 : ((q11EdgeS002G004082F00AtanReduced - ((q11EdgeS002G004082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082F00AtanReduced * ((q11EdgeS002G004082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G004082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G004082F00AtanDown_exact : rdn q11EdgeS002G004082F00AtanRatio = q11EdgeS002G004082F00AtanDown := by
  have hBridge1 : q11EdgeS002G004082F00AtanRatio = N3.frac (4246417990000000000) (83082098087550919323) := rfl
  have hInt2 : 0 < (83082098087550919323 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (56197256254 : Int) * 83082098087550919323 ≤ (4246417990000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56127749772088803958 rfl
  have hInt4 : (4246417990000000000 : Int) * 1099511627776 < ((56197256254 : Int)+1) * 83082098087550919323 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26954348315462115364 rfl
  have hBridge5 : (rdn q11EdgeS002G004082F00AtanRatio) = N3.frac (56197256254) 1099511627776 := root129_rdn_cert (56197256254 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082F00AtanDown = N3.frac (28098628127) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56197256254 : Int) * 549755813888 = (28098628127 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G004082F00AtanRatio) = q11EdgeS002G004082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G004082F00AtanUp_exact : rup q11EdgeS002G004082F00AtanRatio = q11EdgeS002G004082F00AtanUp := by
  have hBridge1 : q11EdgeS002G004082F00AtanRatio = N3.frac (4246417990000000000) (83082098087550919323) := rfl
  have hInt2 : 0 < (83082098087550919323 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((56197256255 : Int)-1) * 83082098087550919323 < (4246417990000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56127749772088803957 rfl
  have hInt4 : (4246417990000000000 : Int) * 1099511627776 ≤ (56197256255 : Int) * 83082098087550919323 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26954348315462115365 rfl
  have hBridge5 : (rup q11EdgeS002G004082F00AtanRatio) = N3.frac (56197256255) 1099511627776 := root129_rup_cert (56197256255 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082F00AtanUp = N3.frac (56197256255) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56197256255 : Int) * 1099511627776 = (56197256255 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G004082F00AtanRatio) = q11EdgeS002G004082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G004082F00AtanH0 : Rat := ((8730192090770596798535058817141039488483434285072032144842311887662247244235487152948152767188124738312097780305275623557 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G004082F00AtanH1 : Rat := ((9621895828076291437534614731097468869476944986702682412181478284984027362653527616205971116533307 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G004082F00AtanH2 : Rat := ((19096014358592681589950740741675402107322625117128111021276871528542399237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G004082F00AtanH3 : Rat := ((9024706783609154455435469870362268576544605794495 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G004082F00AtanH4 : Rat := ((3317440207816655310688823 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G004082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082F00AtanP1 : Rat := ((789532902619435528129 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G004082F00AtanP2 : Rat := ((623362204318671064634884374224453150240641 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G004082F00AtanP3 : Rat := ((492164970558969994692403445953426791977109098975711241274490689 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G004082F00AtanP4 : Rat := ((388580437773032610505207205038962467362737697310577318640141837940415760996208090881 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G004082F00AtanP5 : Rat := ((306797040936073383005348406427953638483868286815464057030204683310455134349964751535677264603255063891649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G004082F00AtanP6 : Rat := ((242226358245311801649821257377555373480975409118163766514162430998816422475508522091102292237666359425784426689615236347694721 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G004082F00AtanH6_exact : hsum (-q11EdgeS002G004082F00AtanDown ^ 2) 6 0 = q11EdgeS002G004082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G004082F00AtanDown = N3.frac (28098628127) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28098628127 : Int) * (28098628127 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (789532902619435528129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanDown) = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F00AtanDown ^ 2) = (q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanDown) := pow_two q11EdgeS002G004082F00AtanDown
  have hBridge8 : (q11EdgeS002G004082F00AtanDown ^ 2) = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F00AtanDown ^ 2)) = N3.frac (-789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G004082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G004082F00AtanH5_exact : hsum (-q11EdgeS002G004082F00AtanDown ^ 2) 5 1 = q11EdgeS002G004082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G004082F00AtanDown = N3.frac (28098628127) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28098628127 : Int) * (28098628127 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (789532902619435528129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanDown) = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F00AtanDown ^ 2) = (q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanDown) := pow_two q11EdgeS002G004082F00AtanDown
  have hBridge8 : (q11EdgeS002G004082F00AtanDown ^ 2) = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F00AtanDown ^ 2)) = N3.frac (-789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-789532902619435528129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F00AtanDown ^ 2)) * q11EdgeS002G004082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082F00AtanDown ^ 2)) * q11EdgeS002G004082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082F00AtanDown ^ 2)) * q11EdgeS002G004082F00AtanH6)) = q11EdgeS002G004082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F00AtanDown ^ 2) 5 0 q11EdgeS002G004082F00AtanH6 q11EdgeS002G004082F00AtanH5 q11EdgeS002G004082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_61d259a2010271ca : q11EdgeS002G004082F00AtanH4 = N3.frac (3317440207816655310688823) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G004082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F00AtanH4_exact : hsum (-q11EdgeS002G004082F00AtanDown ^ 2) 4 2 = q11EdgeS002G004082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G004082F00AtanDown = N3.frac (28098628127) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28098628127 : Int) * (28098628127 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (789532902619435528129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanDown) = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F00AtanDown ^ 2) = (q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanDown) := pow_two q11EdgeS002G004082F00AtanDown
  have hBridge8 : (q11EdgeS002G004082F00AtanDown ^ 2) = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F00AtanDown ^ 2)) = N3.frac (-789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F00AtanH4 = N3.frac (3317440207816655310688823) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_61d259a2010271ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-789532902619435528129 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-789532902619435528129 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F00AtanDown ^ 2)) * q11EdgeS002G004082F00AtanH5) = N3.frac (-789532902619435528129) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-789532902619435528129 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3317440207816655310688823 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082F00AtanDown ^ 2)) * q11EdgeS002G004082F00AtanH5)) = N3.frac (3317440207816655310688823) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3317440207816655310688823 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3317440207816655310688823 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082F00AtanDown ^ 2)) * q11EdgeS002G004082F00AtanH5)) = q11EdgeS002G004082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F00AtanDown ^ 2) 4 1 q11EdgeS002G004082F00AtanH5 q11EdgeS002G004082F00AtanH4 q11EdgeS002G004082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_379bd225daafce8d : q11EdgeS002G004082F00AtanH3 = N3.frac (9024706783609154455435469870362268576544605794495) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G004082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F00AtanH3_exact : hsum (-q11EdgeS002G004082F00AtanDown ^ 2) 3 3 = q11EdgeS002G004082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G004082F00AtanDown = N3.frac (28098628127) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28098628127 : Int) * (28098628127 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (789532902619435528129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanDown) = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F00AtanDown ^ 2) = (q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanDown) := pow_two q11EdgeS002G004082F00AtanDown
  have hBridge8 : (q11EdgeS002G004082F00AtanDown ^ 2) = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F00AtanDown ^ 2)) = N3.frac (-789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F00AtanH3 = N3.frac (9024706783609154455435469870362268576544605794495) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_379bd225daafce8d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F00AtanH4 = N3.frac (3317440207816655310688823) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_61d259a2010271ca
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-789532902619435528129 : Int) * (3317440207816655310688823 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2619228196543907278547147438533229653782402167 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F00AtanDown ^ 2)) * q11EdgeS002G004082F00AtanH4) = N3.frac (-2619228196543907278547147438533229653782402167) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2619228196543907278547147438533229653782402167 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9024706783609154455435469870362268576544605794495 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082F00AtanDown ^ 2)) * q11EdgeS002G004082F00AtanH4)) = N3.frac (9024706783609154455435469870362268576544605794495) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9024706783609154455435469870362268576544605794495 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9024706783609154455435469870362268576544605794495 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082F00AtanDown ^ 2)) * q11EdgeS002G004082F00AtanH4)) = q11EdgeS002G004082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F00AtanDown ^ 2) 3 2 q11EdgeS002G004082F00AtanH4 q11EdgeS002G004082F00AtanH3 q11EdgeS002G004082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f2ed27bc093740a1 : q11EdgeS002G004082F00AtanH2 = N3.frac (19096014358592681589950740741675402107322625117128111021276871528542399237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G004082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F00AtanH2_exact : hsum (-q11EdgeS002G004082F00AtanDown ^ 2) 2 4 = q11EdgeS002G004082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G004082F00AtanDown = N3.frac (28098628127) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28098628127 : Int) * (28098628127 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (789532902619435528129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanDown) = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F00AtanDown ^ 2) = (q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanDown) := pow_two q11EdgeS002G004082F00AtanDown
  have hBridge8 : (q11EdgeS002G004082F00AtanDown ^ 2) = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F00AtanDown ^ 2)) = N3.frac (-789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F00AtanH2 = N3.frac (19096014358592681589950740741675402107322625117128111021276871528542399237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f2ed27bc093740a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F00AtanH3 = N3.frac (9024706783609154455435469870362268576544605794495) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_379bd225daafce8d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-789532902619435528129 : Int) * (9024706783609154455435469870362268576544605794495 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-7125302942152245763680501711302489374369790745640101926729123965849855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F00AtanDown ^ 2)) * q11EdgeS002G004082F00AtanH3) = N3.frac (-7125302942152245763680501711302489374369790745640101926729123965849855) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-7125302942152245763680501711302489374369790745640101926729123965849855 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19096014358592681589950740741675402107322625117128111021276871528542399237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082F00AtanDown ^ 2)) * q11EdgeS002G004082F00AtanH3)) = N3.frac (19096014358592681589950740741675402107322625117128111021276871528542399237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19096014358592681589950740741675402107322625117128111021276871528542399237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19096014358592681589950740741675402107322625117128111021276871528542399237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082F00AtanDown ^ 2)) * q11EdgeS002G004082F00AtanH3)) = q11EdgeS002G004082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F00AtanDown ^ 2) 2 3 q11EdgeS002G004082F00AtanH3 q11EdgeS002G004082F00AtanH2 q11EdgeS002G004082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4ac00884f07b5bce : q11EdgeS002G004082F00AtanH1 = N3.frac (9621895828076291437534614731097468869476944986702682412181478284984027362653527616205971116533307) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G004082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F00AtanH1_exact : hsum (-q11EdgeS002G004082F00AtanDown ^ 2) 1 5 = q11EdgeS002G004082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G004082F00AtanDown = N3.frac (28098628127) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28098628127 : Int) * (28098628127 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (789532902619435528129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanDown) = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F00AtanDown ^ 2) = (q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanDown) := pow_two q11EdgeS002G004082F00AtanDown
  have hBridge8 : (q11EdgeS002G004082F00AtanDown ^ 2) = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F00AtanDown ^ 2)) = N3.frac (-789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F00AtanH1 = N3.frac (9621895828076291437534614731097468869476944986702682412181478284984027362653527616205971116533307) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4ac00884f07b5bce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F00AtanH2 = N3.frac (19096014358592681589950740741675402107322625117128111021276871528542399237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f2ed27bc093740a1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-789532902619435528129 : Int) * (19096014358592681589950740741675402107322625117128111021276871528542399237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-15076931645002098271049607284690085078225807523622077228025844057628040770846740342939861637573 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F00AtanDown ^ 2)) * q11EdgeS002G004082F00AtanH2) = N3.frac (-15076931645002098271049607284690085078225807523622077228025844057628040770846740342939861637573) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-15076931645002098271049607284690085078225807523622077228025844057628040770846740342939861637573 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9621895828076291437534614731097468869476944986702682412181478284984027362653527616205971116533307 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082F00AtanDown ^ 2)) * q11EdgeS002G004082F00AtanH2)) = N3.frac (9621895828076291437534614731097468869476944986702682412181478284984027362653527616205971116533307) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9621895828076291437534614731097468869476944986702682412181478284984027362653527616205971116533307 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9621895828076291437534614731097468869476944986702682412181478284984027362653527616205971116533307 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082F00AtanDown ^ 2)) * q11EdgeS002G004082F00AtanH2)) = q11EdgeS002G004082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F00AtanDown ^ 2) 1 4 q11EdgeS002G004082F00AtanH2 q11EdgeS002G004082F00AtanH1 q11EdgeS002G004082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8e5b217618ee08d3 : q11EdgeS002G004082F00AtanH0 = N3.frac (8730192090770596798535058817141039488483434285072032144842311887662247244235487152948152767188124738312097780305275623557) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G004082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F00AtanH0_exact : hsum (-q11EdgeS002G004082F00AtanDown ^ 2) 0 6 = q11EdgeS002G004082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G004082F00AtanDown = N3.frac (28098628127) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28098628127 : Int) * (28098628127 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (789532902619435528129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanDown) = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F00AtanDown ^ 2) = (q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanDown) := pow_two q11EdgeS002G004082F00AtanDown
  have hBridge8 : (q11EdgeS002G004082F00AtanDown ^ 2) = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F00AtanDown ^ 2)) = N3.frac (-789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F00AtanH0 = N3.frac (8730192090770596798535058817141039488483434285072032144842311887662247244235487152948152767188124738312097780305275623557) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8e5b217618ee08d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F00AtanH1 = N3.frac (9621895828076291437534614731097468869476944986702682412181478284984027362653527616205971116533307) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4ac00884f07b5bce
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-789532902619435528129 : Int) * (9621895828076291437534614731097468869476944986702682412181478284984027362653527616205971116533307 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-7596803341842911579941115466808308931048695546385308241901657663284015811734272239074917495154154193180042825163892603 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F00AtanDown ^ 2)) * q11EdgeS002G004082F00AtanH1) = N3.frac (-7596803341842911579941115466808308931048695546385308241901657663284015811734272239074917495154154193180042825163892603) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-7596803341842911579941115466808308931048695546385308241901657663284015811734272239074917495154154193180042825163892603 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8730192090770596798535058817141039488483434285072032144842311887662247244235487152948152767188124738312097780305275623557 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082F00AtanDown ^ 2)) * q11EdgeS002G004082F00AtanH1)) = N3.frac (8730192090770596798535058817141039488483434285072032144842311887662247244235487152948152767188124738312097780305275623557) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8730192090770596798535058817141039488483434285072032144842311887662247244235487152948152767188124738312097780305275623557 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8730192090770596798535058817141039488483434285072032144842311887662247244235487152948152767188124738312097780305275623557 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082F00AtanDown ^ 2)) * q11EdgeS002G004082F00AtanH1)) = q11EdgeS002G004082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F00AtanDown ^ 2) 0 5 q11EdgeS002G004082F00AtanH1 q11EdgeS002G004082F00AtanH0 q11EdgeS002G004082F00AtanH1_exact hBridge33
theorem q11EdgeS002G004082F00AtanP0_exact : (q11EdgeS002G004082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G004082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G004082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_116b030de3b0e81e : q11EdgeS002G004082F00AtanP1 = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G004082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F00AtanP1_exact : (q11EdgeS002G004082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G004082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G004082F00AtanP1 = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_116b030de3b0e81e
  have hBridge2 : q11EdgeS002G004082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082F00AtanDown = N3.frac (28098628127) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28098628127 : Int) * (28098628127 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (789532902619435528129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanDown) = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F00AtanDown ^ 2) = (q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanDown) := pow_two q11EdgeS002G004082F00AtanDown
  have hBridge10 : (q11EdgeS002G004082F00AtanDown ^ 2) = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (789532902619435528129 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (789532902619435528129 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F00AtanP0 * (q11EdgeS002G004082F00AtanDown ^ 2)) = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (789532902619435528129 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (789532902619435528129 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F00AtanP0 * (q11EdgeS002G004082F00AtanDown ^ 2)) = q11EdgeS002G004082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F00AtanDown ^ 2) 0 q11EdgeS002G004082F00AtanP0 q11EdgeS002G004082F00AtanP1 q11EdgeS002G004082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7a542b7fcd1d92ef : q11EdgeS002G004082F00AtanP2 = N3.frac (623362204318671064634884374224453150240641) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G004082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F00AtanP2_exact : (q11EdgeS002G004082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G004082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G004082F00AtanP2 = N3.frac (623362204318671064634884374224453150240641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7a542b7fcd1d92ef
  have hBridge2 : q11EdgeS002G004082F00AtanP1 = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_116b030de3b0e81e
  have hBridge3 : q11EdgeS002G004082F00AtanDown = N3.frac (28098628127) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28098628127 : Int) * (28098628127 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (789532902619435528129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanDown) = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F00AtanDown ^ 2) = (q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanDown) := pow_two q11EdgeS002G004082F00AtanDown
  have hBridge10 : (q11EdgeS002G004082F00AtanDown ^ 2) = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (789532902619435528129 : Int) * (789532902619435528129 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (623362204318671064634884374224453150240641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F00AtanP1 * (q11EdgeS002G004082F00AtanDown ^ 2)) = N3.frac (623362204318671064634884374224453150240641) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (623362204318671064634884374224453150240641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (623362204318671064634884374224453150240641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F00AtanP1 * (q11EdgeS002G004082F00AtanDown ^ 2)) = q11EdgeS002G004082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F00AtanDown ^ 2) 1 q11EdgeS002G004082F00AtanP1 q11EdgeS002G004082F00AtanP2 q11EdgeS002G004082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ca2581db161d7a33 : q11EdgeS002G004082F00AtanP3 = N3.frac (492164970558969994692403445953426791977109098975711241274490689) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G004082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F00AtanP3_exact : (q11EdgeS002G004082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G004082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G004082F00AtanP3 = N3.frac (492164970558969994692403445953426791977109098975711241274490689) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ca2581db161d7a33
  have hBridge2 : q11EdgeS002G004082F00AtanP2 = N3.frac (623362204318671064634884374224453150240641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7a542b7fcd1d92ef
  have hBridge3 : q11EdgeS002G004082F00AtanDown = N3.frac (28098628127) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28098628127 : Int) * (28098628127 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (789532902619435528129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanDown) = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F00AtanDown ^ 2) = (q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanDown) := pow_two q11EdgeS002G004082F00AtanDown
  have hBridge10 : (q11EdgeS002G004082F00AtanDown ^ 2) = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (623362204318671064634884374224453150240641 : Int) * (789532902619435528129 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (492164970558969994692403445953426791977109098975711241274490689 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F00AtanP2 * (q11EdgeS002G004082F00AtanDown ^ 2)) = N3.frac (492164970558969994692403445953426791977109098975711241274490689) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (492164970558969994692403445953426791977109098975711241274490689 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (492164970558969994692403445953426791977109098975711241274490689 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F00AtanP2 * (q11EdgeS002G004082F00AtanDown ^ 2)) = q11EdgeS002G004082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F00AtanDown ^ 2) 2 q11EdgeS002G004082F00AtanP2 q11EdgeS002G004082F00AtanP3 q11EdgeS002G004082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2f3e33a552524726 : q11EdgeS002G004082F00AtanP4 = N3.frac (388580437773032610505207205038962467362737697310577318640141837940415760996208090881) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G004082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F00AtanP4_exact : (q11EdgeS002G004082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G004082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G004082F00AtanP4 = N3.frac (388580437773032610505207205038962467362737697310577318640141837940415760996208090881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2f3e33a552524726
  have hBridge2 : q11EdgeS002G004082F00AtanP3 = N3.frac (492164970558969994692403445953426791977109098975711241274490689) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ca2581db161d7a33
  have hBridge3 : q11EdgeS002G004082F00AtanDown = N3.frac (28098628127) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28098628127 : Int) * (28098628127 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (789532902619435528129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanDown) = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F00AtanDown ^ 2) = (q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanDown) := pow_two q11EdgeS002G004082F00AtanDown
  have hBridge10 : (q11EdgeS002G004082F00AtanDown ^ 2) = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (492164970558969994692403445953426791977109098975711241274490689 : Int) * (789532902619435528129 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (388580437773032610505207205038962467362737697310577318640141837940415760996208090881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F00AtanP3 * (q11EdgeS002G004082F00AtanDown ^ 2)) = N3.frac (388580437773032610505207205038962467362737697310577318640141837940415760996208090881) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (388580437773032610505207205038962467362737697310577318640141837940415760996208090881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (388580437773032610505207205038962467362737697310577318640141837940415760996208090881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F00AtanP3 * (q11EdgeS002G004082F00AtanDown ^ 2)) = q11EdgeS002G004082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F00AtanDown ^ 2) 3 q11EdgeS002G004082F00AtanP3 q11EdgeS002G004082F00AtanP4 q11EdgeS002G004082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_806785a7e31cbbb1 : q11EdgeS002G004082F00AtanP5 = N3.frac (306797040936073383005348406427953638483868286815464057030204683310455134349964751535677264603255063891649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G004082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F00AtanP5_exact : (q11EdgeS002G004082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G004082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G004082F00AtanP5 = N3.frac (306797040936073383005348406427953638483868286815464057030204683310455134349964751535677264603255063891649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_806785a7e31cbbb1
  have hBridge2 : q11EdgeS002G004082F00AtanP4 = N3.frac (388580437773032610505207205038962467362737697310577318640141837940415760996208090881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2f3e33a552524726
  have hBridge3 : q11EdgeS002G004082F00AtanDown = N3.frac (28098628127) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28098628127 : Int) * (28098628127 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (789532902619435528129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanDown) = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F00AtanDown ^ 2) = (q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanDown) := pow_two q11EdgeS002G004082F00AtanDown
  have hBridge10 : (q11EdgeS002G004082F00AtanDown ^ 2) = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (388580437773032610505207205038962467362737697310577318640141837940415760996208090881 : Int) * (789532902619435528129 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (306797040936073383005348406427953638483868286815464057030204683310455134349964751535677264603255063891649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F00AtanP4 * (q11EdgeS002G004082F00AtanDown ^ 2)) = N3.frac (306797040936073383005348406427953638483868286815464057030204683310455134349964751535677264603255063891649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (306797040936073383005348406427953638483868286815464057030204683310455134349964751535677264603255063891649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (306797040936073383005348406427953638483868286815464057030204683310455134349964751535677264603255063891649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F00AtanP4 * (q11EdgeS002G004082F00AtanDown ^ 2)) = q11EdgeS002G004082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F00AtanDown ^ 2) 4 q11EdgeS002G004082F00AtanP4 q11EdgeS002G004082F00AtanP5 q11EdgeS002G004082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3a9aff202a7d2e20 : q11EdgeS002G004082F00AtanP6 = N3.frac (242226358245311801649821257377555373480975409118163766514162430998816422475508522091102292237666359425784426689615236347694721) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G004082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F00AtanP6_exact : (q11EdgeS002G004082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G004082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G004082F00AtanP6 = N3.frac (242226358245311801649821257377555373480975409118163766514162430998816422475508522091102292237666359425784426689615236347694721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3a9aff202a7d2e20
  have hBridge2 : q11EdgeS002G004082F00AtanP5 = N3.frac (306797040936073383005348406427953638483868286815464057030204683310455134349964751535677264603255063891649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_806785a7e31cbbb1
  have hBridge3 : q11EdgeS002G004082F00AtanDown = N3.frac (28098628127) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28098628127 : Int) * (28098628127 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (789532902619435528129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanDown) = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F00AtanDown ^ 2) = (q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanDown) := pow_two q11EdgeS002G004082F00AtanDown
  have hBridge10 : (q11EdgeS002G004082F00AtanDown ^ 2) = N3.frac (789532902619435528129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (306797040936073383005348406427953638483868286815464057030204683310455134349964751535677264603255063891649 : Int) * (789532902619435528129 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (242226358245311801649821257377555373480975409118163766514162430998816422475508522091102292237666359425784426689615236347694721 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F00AtanP5 * (q11EdgeS002G004082F00AtanDown ^ 2)) = N3.frac (242226358245311801649821257377555373480975409118163766514162430998816422475508522091102292237666359425784426689615236347694721) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (242226358245311801649821257377555373480975409118163766514162430998816422475508522091102292237666359425784426689615236347694721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (242226358245311801649821257377555373480975409118163766514162430998816422475508522091102292237666359425784426689615236347694721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F00AtanP5 * (q11EdgeS002G004082F00AtanDown ^ 2)) = q11EdgeS002G004082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F00AtanDown ^ 2) 5 q11EdgeS002G004082F00AtanP5 q11EdgeS002G004082F00AtanP6 q11EdgeS002G004082F00AtanP5_exact hBridge19
def q11EdgeS002G004082F00AtanSeries : QI := ⟨((963811114849322112293936779019916403344275171900192811111167787276057937541980952911175477597747303162791160850026428005647257981737767642759472552701752553 : Rat) / (45045 * 2 ^ 507)), ((963811114866487584686805372690916563703849325139857594916888219444833150562690695910138275838816694745777538864028157310197162919149670332431491790679673623 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G004082F00AtanShifted : QI := ⟨((963811114849322112293936779019916403344275171900192811111167787276057937541980952911175477597747303162791160850026428005647257981737767642759472552701752553 : Rat) / (45045 * 2 ^ 507)), ((963811114866487584686805372690916563703849325139857594916888219444833150562690695910138275838816694745777538864028157310197162919149670332431491790679673623 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G004082F00AtanPositive : QI := ⟨((547079969359644860948154344005142087195698255094394844039525473760530792365908192051484629387226850798743606537117458410928654343973301158688761450613926980603422112601221 : Rat) / (859165191650390625 * 2 ^ 507)), ((547079969359972266352955455547422598195412351094523938625805220052373091240262853100212287091215125819167594781205569431402542492792051663464429436215122161291437048212347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G004082F00AtanValue : QI := ⟨((1670960428909 : Rat) / 1099511627776), ((1670960428911 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5b001f4cca719212 : q11EdgeS002G004082F00AtanSeries.lo = N3.frac (963811114849322112293936779019916403344275171900192811111167787276057937541980952911175477597747303162791160850026428005647257981737767642759472552701752553) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G004082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_521c2afffd469306 : q11EdgeS002G004082F00AtanSeries.hi = N3.frac (963811114866487584686805372690916563703849325139857594916888219444833150562690695910138275838816694745777538864028157310197162919149670332431491790679673623) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G004082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F00AtanSeries_exact : atser q11EdgeS002G004082F00AtanRatio = q11EdgeS002G004082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G004082F00AtanRatio q11EdgeS002G004082F00AtanDown q11EdgeS002G004082F00AtanUp q11EdgeS002G004082F00AtanH0 q11EdgeS002G004082F00AtanP6 q11EdgeS002G004082F00AtanSeries
    q11EdgeS002G004082F00AtanDown_exact q11EdgeS002G004082F00AtanUp_exact q11EdgeS002G004082F00AtanH0_exact q11EdgeS002G004082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F00AtanDown = N3.frac (28098628127) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G004082F00AtanUp = N3.frac (56197256255) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G004082F00AtanH0 = N3.frac (8730192090770596798535058817141039488483434285072032144842311887662247244235487152948152767188124738312097780305275623557) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8e5b217618ee08d3
  have hBridge7 : q11EdgeS002G004082F00AtanP6 = N3.frac (242226358245311801649821257377555373480975409118163766514162430998816422475508522091102292237666359425784426689615236347694721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3a9aff202a7d2e20
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (28098628127 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28098628127 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G004082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (28098628127 : Int) * (8730192090770596798535058817141039488483434285072032144842311887662247244235487152948152767188124738312097780305275623557 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (245306421035839628307893356074918561897118319176081138646114322786372884692903497927376116316805124472320825194060084282566183987739 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanH0) = N3.frac (245306421035839628307893356074918561897118319176081138646114322786372884692903497927376116316805124472320825194060084282566183987739) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28098628127 : Int) * (242226358245311801649821257377555373480975409118163766514162430998816422475508522091102292237666359425784426689615236347694721 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (6806228362892496555722712587071483675792525530042968676367105227510039832279838727457247725103465735803037860819392178847087639100017567 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanP6) = N3.frac (6806228362892496555722712587071483675792525530042968676367105227510039832279838727457247725103465735803037860819392178847087639100017567) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6806228362892496555722712587071483675792525530042968676367105227510039832279838727457247725103465735803037860819392178847087639100017567 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (6806228362892496555722712587071483675792525530042968676367105227510039832279838727457247725103465735803037860819392178847087639100017567 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanP6) / (13 : Rat)) = N3.frac (6806228362892496555722712587071483675792525530042968676367105227510039832279838727457247725103465735803037860819392178847087639100017567) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((245306421035839628307893356074918561897118319176081138646114322786372884692903497927376116316805124472320825194060084282566183987739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (6806228362892496555722712587071483675792525530042968676367105227510039832279838727457247725103465735803037860819392178847087639100017567 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (963811114849322112293936779019916403344275171900192811111167787276057937541980952911175477597747303162791160850026428005647257981737767642759472552701752553 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanH0) - ((q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanP6) / (13 : Rat))) = N3.frac (963811114849322112293936779019916403344275171900192811111167787276057937541980952911175477597747303162791160850026428005647257981737767642759472552701752553) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((245306421035839628307893356074918561897118319176081138646114322786372884692903497927376116316805124472320825194060084282566183987739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (6806228362892496555722712587071483675792525530042968676367105227510039832279838727457247725103465735803037860819392178847087639100017567 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (963811114849322159461099333864917534502673400305574684353369710473830864766020179555751515297029684441517895817043977120699633460125567053076811515823491863 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanH0) + ((q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanP6) / (13 : Rat))) = N3.frac (963811114849322159461099333864917534502673400305574684353369710473830864766020179555751515297029684441517895817043977120699633460125567053076811515823491863) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((56197256255 : Int) * 549755813888 - (28098628127 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G004082F00AtanUp - q11EdgeS002G004082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((963811114849322159461099333864917534502673400305574684353369710473830864766020179555751515297029684441517895817043977120699633460125567053076811515823491863 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (963811114866487584686805372690916563703849325139857594916888219444833150562690695910138275838816694745777538864028157310197162919149670332431491790679673623 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanH0) + ((q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G004082F00AtanUp - q11EdgeS002G004082F00AtanDown)) = N3.frac (963811114866487584686805372690916563703849325139857594916888219444833150562690695910138275838816694745777538864028157310197162919149670332431491790679673623) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G004082F00AtanSeries.lo = N3.frac (963811114849322112293936779019916403344275171900192811111167787276057937541980952911175477597747303162791160850026428005647257981737767642759472552701752553) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5b001f4cca719212
  have hBridge52 : q11EdgeS002G004082F00AtanSeries.hi = N3.frac (963811114866487584686805372690916563703849325139857594916888219444833150562690695910138275838816694745777538864028157310197162919149670332431491790679673623) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_521c2afffd469306
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (963811114849322112293936779019916403344275171900192811111167787276057937541980952911175477597747303162791160850026428005647257981737767642759472552701752553 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (963811114849322112293936779019916403344275171900192811111167787276057937541980952911175477597747303162791160850026428005647257981737767642759472552701752553 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanH0) - ((q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanP6) / (13 : Rat))) = q11EdgeS002G004082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (963811114866487584686805372690916563703849325139857594916888219444833150562690695910138275838816694745777538864028157310197162919149670332431491790679673623 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (963811114866487584686805372690916563703849325139857594916888219444833150562690695910138275838816694745777538864028157310197162919149670332431491790679673623 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanH0) + ((q11EdgeS002G004082F00AtanDown * q11EdgeS002G004082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G004082F00AtanUp - q11EdgeS002G004082F00AtanDown)) = q11EdgeS002G004082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8a9d8955eecd4f8d : q11EdgeS002G004082F00AtanShifted.lo = N3.frac (963811114849322112293936779019916403344275171900192811111167787276057937541980952911175477597747303162791160850026428005647257981737767642759472552701752553) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G004082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4f0a5cf461b4fb2f : q11EdgeS002G004082F00AtanShifted.hi = N3.frac (963811114866487584686805372690916563703849325139857594916888219444833150562690695910138275838816694745777538864028157310197162919149670332431491790679673623) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G004082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F00AtanShifted_exact : atanS q11EdgeS002G004082F00AtanReduced = q11EdgeS002G004082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G004082F00AtanReduced q11EdgeS002G004082F00AtanRatio q11EdgeS002G004082F00AtanIndex q11EdgeS002G004082F00AtanSeries q11EdgeS002G004082F00AtanShifted
    q11EdgeS002G004082F00AtanIndex_exact q11EdgeS002G004082F00AtanRatio_exact q11EdgeS002G004082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F00AtanSeries.lo = N3.frac (963811114849322112293936779019916403344275171900192811111167787276057937541980952911175477597747303162791160850026428005647257981737767642759472552701752553) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5b001f4cca719212
  have hBridge5 : q11EdgeS002G004082F00AtanSeries.hi = N3.frac (963811114866487584686805372690916563703849325139857594916888219444833150562690695910138275838816694745777538864028157310197162919149670332431491790679673623) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_521c2afffd469306
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (963811114849322112293936779019916403344275171900192811111167787276057937541980952911175477597747303162791160850026428005647257981737767642759472552701752553 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (963811114849322112293936779019916403344275171900192811111167787276057937541980952911175477597747303162791160850026428005647257981737767642759472552701752553 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G004082F00AtanSeries.lo) = N3.frac (963811114849322112293936779019916403344275171900192811111167787276057937541980952911175477597747303162791160850026428005647257981737767642759472552701752553) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (963811114866487584686805372690916563703849325139857594916888219444833150562690695910138275838816694745777538864028157310197162919149670332431491790679673623 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (963811114866487584686805372690916563703849325139857594916888219444833150562690695910138275838816694745777538864028157310197162919149670332431491790679673623 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G004082F00AtanSeries.hi) = N3.frac (963811114866487584686805372690916563703849325139857594916888219444833150562690695910138275838816694745777538864028157310197162919149670332431491790679673623) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G004082F00AtanShifted.lo = N3.frac (963811114849322112293936779019916403344275171900192811111167787276057937541980952911175477597747303162791160850026428005647257981737767642759472552701752553) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a9d8955eecd4f8d
  have hBridge17 : q11EdgeS002G004082F00AtanShifted.hi = N3.frac (963811114866487584686805372690916563703849325139857594916888219444833150562690695910138275838816694745777538864028157310197162919149670332431491790679673623) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f0a5cf461b4fb2f
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (963811114849322112293936779019916403344275171900192811111167787276057937541980952911175477597747303162791160850026428005647257981737767642759472552701752553 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (963811114849322112293936779019916403344275171900192811111167787276057937541980952911175477597747303162791160850026428005647257981737767642759472552701752553 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G004082F00AtanSeries.lo) = q11EdgeS002G004082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (963811114866487584686805372690916563703849325139857594916888219444833150562690695910138275838816694745777538864028157310197162919149670332431491790679673623 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (963811114866487584686805372690916563703849325139857594916888219444833150562690695910138275838816694745777538864028157310197162919149670332431491790679673623 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G004082F00AtanSeries.hi) = q11EdgeS002G004082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G004082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5bba6d64c54a16e7 : q11EdgeS002G004082F00AtanPositive.lo = N3.frac (547079969359644860948154344005142087195698255094394844039525473760530792365908192051484629387226850798743606537117458410928654343973301158688761450613926980603422112601221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G004082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1ad2eefa0be61c5c : q11EdgeS002G004082F00AtanPositive.hi = N3.frac (547079969359972266352955455547422598195412351094523938625805220052373091240262853100212287091215125819167594781205569431402542492792051663464429436215122161291437048212347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G004082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F00AtanPositive_exact : atanP q11EdgeS002G004082F00AtanMagnitude = q11EdgeS002G004082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G004082F00AtanMagnitude q11EdgeS002G004082F00AtanReduced q11EdgeS002G004082F00AtanShifted q11EdgeS002G004082F00AtanPositive
    q11EdgeS002G004082F00AtanReduced_exact q11EdgeS002G004082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F00AtanMagnitude = N3.frac (83082098087550919323) (4246417990000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4246417990000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4246417989999999999 rfl
  have hInt7 : (1 : Int) * 4246417990000000000 < (83082098087550919323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78835680097550919322 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G004082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G004082F00AtanShifted.lo = N3.frac (963811114849322112293936779019916403344275171900192811111167787276057937541980952911175477597747303162791160850026428005647257981737767642759472552701752553) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a9d8955eecd4f8d
  have hBridge24 : q11EdgeS002G004082F00AtanShifted.hi = N3.frac (963811114866487584686805372690916563703849325139857594916888219444833150562690695910138275838816694745777538864028157310197162919149670332431491790679673623) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4f0a5cf461b4fb2f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (963811114866487584686805372690916563703849325139857594916888219444833150562690695910138275838816694745777538864028157310197162919149670332431491790679673623 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (547079969359644860948154344005142087195698255094394844039525473760530792365908192051484629387226850798743606537117458410928654343973301158688761450613926980603422112601221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082F00AtanShifted.hi) = N3.frac (547079969359644860948154344005142087195698255094394844039525473760530792365908192051484629387226850798743606537117458410928654343973301158688761450613926980603422112601221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (963811114849322112293936779019916403344275171900192811111167787276057937541980952911175477597747303162791160850026428005647257981737767642759472552701752553 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (547079969359972266352955455547422598195412351094523938625805220052373091240262853100212287091215125819167594781205569431402542492792051663464429436215122161291437048212347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082F00AtanShifted.lo) = N3.frac (547079969359972266352955455547422598195412351094523938625805220052373091240262853100212287091215125819167594781205569431402542492792051663464429436215122161291437048212347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G004082F00AtanPositive.lo = N3.frac (547079969359644860948154344005142087195698255094394844039525473760530792365908192051484629387226850798743606537117458410928654343973301158688761450613926980603422112601221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5bba6d64c54a16e7
  have hBridge46 : q11EdgeS002G004082F00AtanPositive.hi = N3.frac (547079969359972266352955455547422598195412351094523938625805220052373091240262853100212287091215125819167594781205569431402542492792051663464429436215122161291437048212347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1ad2eefa0be61c5c
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (547079969359644860948154344005142087195698255094394844039525473760530792365908192051484629387226850798743606537117458410928654343973301158688761450613926980603422112601221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (547079969359644860948154344005142087195698255094394844039525473760530792365908192051484629387226850798743606537117458410928654343973301158688761450613926980603422112601221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082F00AtanShifted.hi) = q11EdgeS002G004082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (547079969359972266352955455547422598195412351094523938625805220052373091240262853100212287091215125819167594781205569431402542492792051663464429436215122161291437048212347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (547079969359972266352955455547422598195412351094523938625805220052373091240262853100212287091215125819167594781205569431402542492792051663464429436215122161291437048212347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082F00AtanShifted.lo) = q11EdgeS002G004082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G004082F00AtanValue_exact : atanI q11EdgeS002G004082F00AtanArgument = q11EdgeS002G004082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G004082F00AtanArgument q11EdgeS002G004082F00AtanMagnitude q11EdgeS002G004082F00AtanPositive q11EdgeS002G004082F00AtanValue
    q11EdgeS002G004082F00AtanMagnitude_exact q11EdgeS002G004082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F00AtanArgument = N3.frac (83082098087550919323) (4246417990000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4246417990000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4246417989999999999 rfl
  have hInt7 : (0 : Int) * 4246417990000000000 ≤ (83082098087550919323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83082098087550919323 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G004082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082F00AtanPositive.lo = N3.frac (547079969359644860948154344005142087195698255094394844039525473760530792365908192051484629387226850798743606537117458410928654343973301158688761450613926980603422112601221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5bba6d64c54a16e7
  have hBridge10 : q11EdgeS002G004082F00AtanPositive.hi = N3.frac (547079969359972266352955455547422598195412351094523938625805220052373091240262853100212287091215125819167594781205569431402542492792051663464429436215122161291437048212347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1ad2eefa0be61c5c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1670960428909 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (547079969359644860948154344005142087195698255094394844039525473760530792365908192051484629387226850798743606537117458410928654343973301158688761450613926980603422112601221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 247835480783057145031650504243050059446013359991385023256241847415644741506220831781282217601131977799181669249693812097231932168105715035746180334316625742201263275114496 rfl
  have hInt13 : (547079969359644860948154344005142087195698255094394844039525473760530792365908192051484629387226850798743606537117458410928654343973301158688761450613926980603422112601221 : Int) * 1099511627776 < ((1670960428909 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 112149577646341562328564656629994871734647384549654657999312009214946925630128204656014904734855211553508005277957416903281230236946549442005732569158574257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G004082F00AtanPositive.lo) = N3.frac (1670960428909) 1099511627776 := root129_rdn_cert (1670960428909 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1670960428911 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (547079969359972266352955455547422598195412351094523938625805220052373091240262853100212287091215125819167594781205569431402542492792051663464429436215122161291437048212347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 247836471929188795058421839866723891979624110147858463444513976016638945589161971167880130189883748381698951612291804508178468859369819124095310520207167210190240871350271 rfl
  have hInt17 : (547079969359972266352955455547422598195412351094523938625805220052373091240262853100212287091215125819167594781205569431402542492792051663464429436215122161291437048212347 : Int) * 1099511627776 ≤ (1670960428911 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 112148586500209912301793321006321039201036634393181217811039880613952721547187065269416992146103440970990722915359424492334693545682445353656602383268032789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G004082F00AtanPositive.hi) = N3.frac (1670960428911) 1099511627776 := root129_rup_cert (1670960428911 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G004082F00AtanValue.lo = N3.frac (1670960428909) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G004082F00AtanValue.hi = N3.frac (1670960428911) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1670960428909 : Int) * 1099511627776 = (1670960428909 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G004082F00AtanPositive.lo) = q11EdgeS002G004082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1670960428911 : Int) * 1099511627776 = (1670960428911 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G004082F00AtanPositive.hi) = q11EdgeS002G004082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G004082F00 : EV := ⟨⟨((113183712325 : Rat) / 274877906944), ((56591856163 : Rat) / 137438953472)⟩, ⟨((585227782665 : Rat) / 549755813888), ((1170455565331 : Rat) / 1099511627776)⟩, ⟨((1670960428909 : Rat) / 1099511627776), ((1670960428911 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G004082F00AtU_exact : edge q11EdgeS002G004082F00U q11EdgeS002G004082Y = q11EdgeS002G004082F00 := by
  refine q11Edge082_exact q11EdgeS002G004082F00U q11EdgeS002G004082Y q11EdgeS002G004082F00LogArgument q11EdgeS002G004082F00AtanArgument q11EdgeS002G004082F00LogValue q11EdgeS002G004082F00AtanValue q11EdgeS002G004082F00
    q11EdgeS002G004082F00LogArgument_exact q11EdgeS002G004082F00AtanArgument_exact q11EdgeS002G004082F00LogValue_exact q11EdgeS002G004082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F00U = N3.frac (581574686612856435261) (200842443147102445000) := rfl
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
  have hInt18 : (0 : Int) * 200842443147102445000 ≤ (581574686612856435261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581574686612856435261 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G004082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40168488629420489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40168488629420488 rfl
  have hInt22 : (0 : Int) * 40168488629420489 ≤ (5944985186000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5944985186000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G004082F00LogValue.lo = N3.frac (585227782665) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G004082F00LogValue.hi = N3.frac (1170455565331) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (585227782665 : Int) * (549755813888 : Int) = (585227782665 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F00LogValue.lo) = N3.frac (585227782665) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1170455565331 : Int) * (1099511627776 : Int) = (1170455565331 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F00LogValue.hi) = N3.frac (1170455565331) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G004082F00AtanValue.lo = N3.frac (1670960428909) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G004082F00AtanValue.hi = N3.frac (1670960428911) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((585227782665 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (35471968777 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F00LogValue.lo) - (1 : Rat)) = N3.frac (35471968777) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110414300795589672759889756160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (581574686612856435261 : Int) * (35471968777 : Int) * (110414300795589672759889756160000 : Int) = (20629599125024803358361713845797 : Int) * 200842443147102445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F00LogValue.lo) - (1 : Rat))) = N3.frac (20629599125024803358361713845797) (110414300795589672759889756160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5944985186000000 : Int) * (1670960428909 : Int) * (345044689986217727374655488 : Int) = (77608085908251649547453125 : Int) * 40168488629420489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G004082Y * q11EdgeS002G004082F00AtanValue.lo) = N3.frac (77608085908251649547453125) (345044689986217727374655488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110414300795589672759889756160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (8493407753506897904606904320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((20629599125024803358361713845797 : Int) * 345044689986217727374655488 + (77608085908251649547453125 : Int) * 110414300795589672759889756160000) * (8493407753506897904606904320000 : Int) = (3497245124281948554888208757369 : Int) * 110414300795589672759889756160000 * 345044689986217727374655488 := rfl
  have hBridge57 : ((q11EdgeS002G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F00AtanValue.lo)) = N3.frac (3497245124281948554888208757369) (8493407753506897904606904320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1170455565331 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (70943937555 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F00LogValue.hi) - (1 : Rat)) = N3.frac (70943937555) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (44165720318235869103955902464000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (581574686612856435261 : Int) * (70943937555 : Int) * (44165720318235869103955902464000 : Int) = (8251839650126236280667256825371 : Int) * 200842443147102445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F00LogValue.hi) - (1 : Rat))) = N3.frac (8251839650126236280667256825371) (44165720318235869103955902464000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5944985186000000 : Int) * (1670960428911 : Int) * (345044689986217727374655488 : Int) = (77608085908344539940984375 : Int) * 40168488629420489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G004082Y * q11EdgeS002G004082F00AtanValue.hi) = N3.frac (77608085908344539940984375) (345044689986217727374655488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (44165720318235869103955902464000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3397363101402759161842761728000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((8251839650126236280667256825371 : Int) * 345044689986217727374655488 + (77608085908344539940984375 : Int) * 44165720318235869103955902464000) * (3397363101402759161842761728000 : Int) = (1398898049722641337931788986567 : Int) * 44165720318235869103955902464000 * 345044689986217727374655488 := rfl
  have hBridge77 : ((q11EdgeS002G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F00AtanValue.hi)) = N3.frac (1398898049722641337931788986567) (3397363101402759161842761728000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8493407753506897904606904320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (452734849300 : Int) * 8493407753506897904606904320000 ≤ (3497245124281948554888208757369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3527709405532689468968449081344 rfl
  have hInt80 : (3497245124281948554888208757369 : Int) * 1099511627776 < ((452734849300 : Int)+1) * 8493407753506897904606904320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4965698347974208435638455238655 rfl
  have hBridge81 : (rdn ((q11EdgeS002G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F00AtanValue.lo))) = N3.frac (452734849300) 1099511627776 := root129_rdn_cert (452734849300 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3397363101402759161842761728000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((452734849304 : Int)-1) * 3397363101402759161842761728000 < (1398898049722641337931788986567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2062285746322483168615692500991 rfl
  have hInt84 : (1398898049722641337931788986567 : Int) * 1099511627776 ≤ (452734849304 : Int) * 3397363101402759161842761728000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1335077355080275993227069227008 rfl
  have hBridge85 : (rup ((q11EdgeS002G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F00AtanValue.hi))) = N3.frac (452734849304) 1099511627776 := root129_rup_cert (452734849304 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G004082F00.g.lo = N3.frac (113183712325) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (452734849300 : Int) * 274877906944 = (113183712325 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F00AtanValue.lo))) = q11EdgeS002G004082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G004082F00.g.hi = N3.frac (56591856163) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (452734849304 : Int) * 137438953472 = (56591856163 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F00AtanValue.hi))) = q11EdgeS002G004082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G004082F00.l.lo = N3.frac (585227782665) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (585227782665 : Int) * 549755813888 = (585227782665 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F00LogValue.lo) = q11EdgeS002G004082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G004082F00.l.hi = N3.frac (1170455565331) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1170455565331 : Int) * 1099511627776 = (1170455565331 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F00LogValue.hi) = q11EdgeS002G004082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G004082F00.a.lo = N3.frac (1670960428909) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1670960428909 : Int) * 1099511627776 = (1670960428909 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G004082F00AtanValue.lo = q11EdgeS002G004082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G004082F00.a.hi = N3.frac (1670960428911) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1670960428911 : Int) * 1099511627776 = (1670960428911 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G004082F00AtanValue.hi = q11EdgeS002G004082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G004082F00_exact : edge (q11EdgeS002G004082X + frequencyEdge 0) q11EdgeS002G004082Y = q11EdgeS002G004082F00 := by
  rw [q11EdgeS002G004082F00U_exact]
  exact q11EdgeS002G004082F00AtU_exact

end Li2Lean.P0.Q11Data
end
