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
def q11EdgeS002G004082F01U : Rat := ((782417129759958880261 : Rat) / 200842443147102445000)
def q11EdgeS002G004082F01LogArgument : Rat := ((613060136163356318446170281025552935428121 : Rat) / 40337686969297077871785399324978025000000)
def q11EdgeS002G004082F01AtanArgument : Rat := ((782417129759958880261 : Rat) / 29724925930000000000)
theorem q11EdgeS002G004082F01U_exact : q11EdgeS002G004082X + frequencyEdge 1 = q11EdgeS002G004082F01U := by
  have hBridge1 : q11EdgeS002G004082X = N3.frac (481153465039305212761) (200842443147102445000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481153465039305212761 : Int) * 2 + (3 : Int) * 200842443147102445000) * (200842443147102445000 : Int) = (782417129759958880261 : Int) * 200842443147102445000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G004082X + frequencyEdge 1) = N3.frac (782417129759958880261) (200842443147102445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G004082F01U = N3.frac (782417129759958880261) (200842443147102445000) := rfl
  have hInt9 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (782417129759958880261 : Int) * 200842443147102445000 = (782417129759958880261 : Int) * 200842443147102445000 := rfl
  have hBridge12 : (q11EdgeS002G004082X + frequencyEdge 1) = q11EdgeS002G004082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G004082F01LogArgument_exact : q11EdgeS002G004082F01U ^ 2 + q11EdgeS002G004082Y ^ 2 = q11EdgeS002G004082F01LogArgument := by
  have hBridge1 : q11EdgeS002G004082F01U = N3.frac (782417129759958880261) (200842443147102445000) := rfl
  have hInt2 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (782417129759958880261 : Int) * (782417129759958880261 : Int) * (40337686969297077871785399324978025000000 : Int) = (612176564941812332081270281025552935428121 : Int) * 200842443147102445000 * 200842443147102445000 := rfl
  have hBridge6 : (q11EdgeS002G004082F01U * q11EdgeS002G004082F01U) = N3.frac (612176564941812332081270281025552935428121) (40337686969297077871785399324978025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F01U ^ 2) = (q11EdgeS002G004082F01U * q11EdgeS002G004082F01U) := pow_two q11EdgeS002G004082F01U
  have hBridge8 : (q11EdgeS002G004082F01U ^ 2) = N3.frac (612176564941812332081270281025552935428121) (40337686969297077871785399324978025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((612176564941812332081270281025552935428121 : Int) * 1613507478771883114871415972999121 + (35342848861759454596000000000000 : Int) * 40337686969297077871785399324978025000000) * (40337686969297077871785399324978025000000 : Int) = (613060136163356318446170281025552935428121 : Int) * 40337686969297077871785399324978025000000 * 1613507478771883114871415972999121 := rfl
  have hBridge21 : ((q11EdgeS002G004082F01U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = N3.frac (613060136163356318446170281025552935428121) (40337686969297077871785399324978025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G004082F01LogArgument = N3.frac (613060136163356318446170281025552935428121) (40337686969297077871785399324978025000000) := rfl
  have hInt23 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (613060136163356318446170281025552935428121 : Int) * 40337686969297077871785399324978025000000 = (613060136163356318446170281025552935428121 : Int) * 40337686969297077871785399324978025000000 := rfl
  have hBridge26 : ((q11EdgeS002G004082F01U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = q11EdgeS002G004082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G004082F01AtanArgument_exact : q11EdgeS002G004082F01U / q11EdgeS002G004082Y = q11EdgeS002G004082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G004082F01U = N3.frac (782417129759958880261) (200842443147102445000) := rfl
  have hBridge2 : q11EdgeS002G004082Y = N3.frac (5944985186000000) (40168488629420489) := rfl
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5944985186000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (782417129759958880261 : Int) * 40168488629420489 * (29724925930000000000 : Int) = (782417129759958880261 : Int) * 200842443147102445000 * (5944985186000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G004082F01U / q11EdgeS002G004082Y) = N3.frac (782417129759958880261) (29724925930000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G004082F01AtanArgument = N3.frac (782417129759958880261) (29724925930000000000) := rfl
  have hInt10 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (782417129759958880261 : Int) * 29724925930000000000 = (782417129759958880261 : Int) * 29724925930000000000 := rfl
  have hBridge13 : (q11EdgeS002G004082F01U / q11EdgeS002G004082Y) = q11EdgeS002G004082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G004082F01LogK : Int := 4
def q11EdgeS002G004082F01LogDown : Rat := ((1044412184489 : Rat) / 1099511627776)
def q11EdgeS002G004082F01LogUp : Rat := ((522206092245 : Rat) / 549755813888)
def q11EdgeS002G004082F01LogY : Rat := ((-55099443287 : Rat) / 2143923812265)
theorem q11EdgeS002G004082F01LogK_exact : logRed q11EdgeS002G004082F01LogArgument = q11EdgeS002G004082F01LogK := by
  have hBridge1 : q11EdgeS002G004082F01LogArgument = N3.frac (613060136163356318446170281025552935428121) (40337686969297077871785399324978025000000) := rfl
  have hInt2 : (40337686969297077871785399324978025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6219655977799399456170630115963084138281 : Int) * 613060136163356318446170281025552935428121 + (-94527560381466722155278617100411679455884 : Int) * 40337686969297077871785399324978025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G004082F01LogArgument.num = (613060136163356318446170281025552935428121 : Int) ∧ q11EdgeS002G004082F01LogArgument.den = (40337686969297077871785399324978025000000 : Nat) := N3.canonical hInt2 (6219655977799399456170630115963084138281) (-94527560381466722155278617100411679455884) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 613060136163356318446170281025552935428121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (613060136163356318446170281025552935428121 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 613060136163356318446170281025552935428121 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40337686969297077871785399324978025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40337686969297077871785399324978025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40337686969297077871785399324978025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (645402991508753245948566389199648400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (613060136163356318446170281025552935428121 : Int) * 1 * (645402991508753245948566389199648400000000 : Int) = (613060136163356318446170281025552935428121 : Int) * 40337686969297077871785399324978025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G004082F01LogArgument / pow2z (4 : Int)) = N3.frac (613060136163356318446170281025552935428121) (645402991508753245948566389199648400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (645402991508753245948566389199648400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 645402991508753245948566389199648399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (613060136163356318446170281025552935428121 : Int) * 3 ≤ (4 : Int) * 645402991508753245948566389199648400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 742431557544944028455754713721934793715637 rfl
  have hBridge42 : (q11EdgeS002G004082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (645402991508753245948566389199648400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 645402991508753245948566389199648399999999 rfl
  have hInt45 : (2 : Int) * 645402991508753245948566389199648400000000 ≤ (613060136163356318446170281025552935428121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 548374425472562463441378064677362006284363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G004082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 134 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G004082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G004082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 613060136163356318446170281025552935428121 : Int) - (Nat.log2 40337686969297077871785399324978025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G004082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G004082F01LogDown_exact : rdn (q11EdgeS002G004082F01LogArgument / pow2z q11EdgeS002G004082F01LogK) = q11EdgeS002G004082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G004082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G004082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F01LogArgument = N3.frac (613060136163356318446170281025552935428121) (40337686969297077871785399324978025000000) := rfl
  have hInt10 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (645402991508753245948566389199648400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (613060136163356318446170281025552935428121 : Int) * 1 * (645402991508753245948566389199648400000000 : Int) = (613060136163356318446170281025552935428121 : Int) * 40337686969297077871785399324978025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F01LogArgument / pow2z q11EdgeS002G004082F01LogK) = N3.frac (613060136163356318446170281025552935428121) (645402991508753245948566389199648400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (645402991508753245948566389199648400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1044412184489 : Int) * 645402991508753245948566389199648400000000 ≤ (613060136163356318446170281025552935428121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155613572231589241833312888294672555088896 rfl
  have hInt18 : (613060136163356318446170281025552935428121 : Int) * 1099511627776 < ((1044412184489 : Int)+1) * 645402991508753245948566389199648400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 489789419277164004115253500904975844911103 rfl
  have hBridge19 : (rdn (q11EdgeS002G004082F01LogArgument / pow2z q11EdgeS002G004082F01LogK)) = N3.frac (1044412184489) 1099511627776 := root129_rdn_cert (1044412184489 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082F01LogDown = N3.frac (1044412184489) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1044412184489 : Int) * 1099511627776 = (1044412184489 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G004082F01LogArgument / pow2z q11EdgeS002G004082F01LogK)) = q11EdgeS002G004082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082F01LogUp_exact : rup (q11EdgeS002G004082F01LogArgument / pow2z q11EdgeS002G004082F01LogK) = q11EdgeS002G004082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G004082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G004082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F01LogArgument = N3.frac (613060136163356318446170281025552935428121) (40337686969297077871785399324978025000000) := rfl
  have hInt10 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (645402991508753245948566389199648400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (613060136163356318446170281025552935428121 : Int) * 1 * (645402991508753245948566389199648400000000 : Int) = (613060136163356318446170281025552935428121 : Int) * 40337686969297077871785399324978025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F01LogArgument / pow2z q11EdgeS002G004082F01LogK) = N3.frac (613060136163356318446170281025552935428121) (645402991508753245948566389199648400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (645402991508753245948566389199648400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1044412184490 : Int)-1) * 645402991508753245948566389199648400000000 < (613060136163356318446170281025552935428121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155613572231589241833312888294672555088895 rfl
  have hInt18 : (613060136163356318446170281025552935428121 : Int) * 1099511627776 ≤ (1044412184490 : Int) * 645402991508753245948566389199648400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 489789419277164004115253500904975844911104 rfl
  have hBridge19 : (rup (q11EdgeS002G004082F01LogArgument / pow2z q11EdgeS002G004082F01LogK)) = N3.frac (1044412184490) 1099511627776 := root129_rup_cert (1044412184490 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082F01LogUp = N3.frac (522206092245) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1044412184490 : Int) * 549755813888 = (522206092245 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G004082F01LogArgument / pow2z q11EdgeS002G004082F01LogK)) = q11EdgeS002G004082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082F01LogY_exact : logCoordinate q11EdgeS002G004082F01LogDown = q11EdgeS002G004082F01LogY := by
  have hBridge1 : q11EdgeS002G004082F01LogDown = N3.frac (1044412184489) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1044412184489 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-55099443287 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G004082F01LogDown - (1 : Rat)) = N3.frac (-55099443287) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1044412184489 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2143923812265 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G004082F01LogDown + (1 : Rat)) = N3.frac (2143923812265) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-55099443287 : Int) * 1099511627776 * (2143923812265 : Int) = (-55099443287 : Int) * 1099511627776 * (2143923812265 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G004082F01LogDown - (1 : Rat)) / (q11EdgeS002G004082F01LogDown + (1 : Rat))) = N3.frac (-55099443287) (2143923812265) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G004082F01LogDown = ((q11EdgeS002G004082F01LogDown - (1 : Rat)) / (q11EdgeS002G004082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G004082F01LogDown = N3.frac (-55099443287) (2143923812265) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G004082F01LogY = N3.frac (-55099443287) (2143923812265) := rfl
  have hInt23 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-55099443287 : Int) * 2143923812265 = (-55099443287 : Int) * 2143923812265 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G004082F01LogDown = q11EdgeS002G004082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G004082F01LogH0 : Rat := ((2508067961249818601689092238921357240533826655242571707291873762658715978586485356948964460978603293241930927004593104611236 : Rat) / 2507515667300280659484183971539548600104956156718258061698771398001664779501855848082300124975121093395737055149474326171875)
def q11EdgeS002G004082F01LogH1 : Rat := ((181918080017655199341119235744935554928649151682116316190394732047885743942017051639406117337669169 : Rat) / 545537939869517522300304237743743497699277749871690884608950379464612253781642653733025823757421875)
def q11EdgeS002G004082F01LogH2 : Rat := ((23748774913105878856862372137717388863640750730098647619188930401191308576 : Rat) / 118687850177024497096525144116335827815592815022243721903859348814832671875)
def q11EdgeS002G004082F01LogH3 : Rat := ((25835135219752180629071771948594154868757565372703 : Rat) / 180753038883220114796498082622552436412692755933125)
def q11EdgeS002G004082F01LogH4 : Rat := ((624541061464452303370516 : Rat) / 5617833604529533400970275)
def q11EdgeS002G004082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082F01LogP1 : Rat := ((3035948650537329364369 : Rat) / 4596409312796890964430225)
def q11EdgeS002G004082F01LogP2 : Rat := ((9216984208699431217011570149513193566768161 : Rat) / 21126978570765987443746529137700934126158893550625)
def q11EdgeS002G004082F01LogP3 : Rat := ((27982290770424912725313709245803541254375061844943445911717055409 : Rat) / 97108241053929133988066027004274768212757757745472136103157649030317640625)
def q11EdgeS002G004082F01LogP4 : Rat := ((84952797903414680228044930070024894121608570804685184863493939779424204922294323321921 : Rat) / 446349223529605245518430739972153770844863613531383451043686674107410025821343989417930219437890625)
def q11EdgeS002G004082F01LogP5 : Rat := ((257912332154242261727324623566995257016990007381283858599628881986376671405324377887559185144354783494032849 : Rat) / 2051603727791138721396150522168721581904055037314938414117176598364998455956063875703700102252371803687421226940478994140625)
def q11EdgeS002G004082F01LogP6 : Rat := ((783008596760607255763383253990757711077309598912875793482144068736047835561522038823458085866686495976235054300677133657576157281 : Rat) / 9430010480588007683377165241190022786111964034526056020124332098728650325464960606608218447116949266330514379194097433860444061122940583066650390625)
theorem q11EdgeS002G004082F01LogH6_exact : hsum (q11EdgeS002G004082F01LogY ^ 2) 6 0 = q11EdgeS002G004082F01LogH6 := by
  have hBridge1 : q11EdgeS002G004082F01LogY = N3.frac (-55099443287) (2143923812265) := rfl
  have hInt2 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55099443287 : Int) * (-55099443287 : Int) * (4596409312796890964430225 : Int) = (3035948650537329364369 : Int) * 2143923812265 * 2143923812265 := rfl
  have hBridge6 : (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogY) = N3.frac (3035948650537329364369) (4596409312796890964430225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F01LogY ^ 2) = (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogY) := pow_two q11EdgeS002G004082F01LogY
  have hBridge8 : (q11EdgeS002G004082F01LogY ^ 2) = N3.frac (3035948650537329364369) (4596409312796890964430225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G004082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G004082F01LogH5_exact : hsum (q11EdgeS002G004082F01LogY ^ 2) 5 1 = q11EdgeS002G004082F01LogH5 := by
  have hBridge1 : q11EdgeS002G004082F01LogY = N3.frac (-55099443287) (2143923812265) := rfl
  have hInt2 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55099443287 : Int) * (-55099443287 : Int) * (4596409312796890964430225 : Int) = (3035948650537329364369 : Int) * 2143923812265 * 2143923812265 := rfl
  have hBridge6 : (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogY) = N3.frac (3035948650537329364369) (4596409312796890964430225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F01LogY ^ 2) = (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogY) := pow_two q11EdgeS002G004082F01LogY
  have hBridge8 : (q11EdgeS002G004082F01LogY ^ 2) = N3.frac (3035948650537329364369) (4596409312796890964430225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3035948650537329364369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4596409312796890964430225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G004082F01LogY ^ 2) * q11EdgeS002G004082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082F01LogY ^ 2) * q11EdgeS002G004082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082F01LogY ^ 2) * q11EdgeS002G004082F01LogH6)) = q11EdgeS002G004082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F01LogY ^ 2) 5 0 q11EdgeS002G004082F01LogH6 q11EdgeS002G004082F01LogH5 q11EdgeS002G004082F01LogH6_exact hBridge32
theorem q11EdgeS002G004082F01LogH4_exact : hsum (q11EdgeS002G004082F01LogY ^ 2) 4 2 = q11EdgeS002G004082F01LogH4 := by
  have hBridge1 : q11EdgeS002G004082F01LogY = N3.frac (-55099443287) (2143923812265) := rfl
  have hInt2 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55099443287 : Int) * (-55099443287 : Int) * (4596409312796890964430225 : Int) = (3035948650537329364369 : Int) * 2143923812265 * 2143923812265 := rfl
  have hBridge6 : (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogY) = N3.frac (3035948650537329364369) (4596409312796890964430225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F01LogY ^ 2) = (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogY) := pow_two q11EdgeS002G004082F01LogY
  have hBridge8 : (q11EdgeS002G004082F01LogY ^ 2) = N3.frac (3035948650537329364369) (4596409312796890964430225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F01LogH4 = N3.frac (624541061464452303370516) (5617833604529533400970275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50560502440765800608732475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3035948650537329364369 : Int) * (1 : Int) * (50560502440765800608732475 : Int) = (3035948650537329364369 : Int) * 4596409312796890964430225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G004082F01LogY ^ 2) * q11EdgeS002G004082F01LogH5) = N3.frac (3035948650537329364369) (50560502440765800608732475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50560502440765800608732475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5617833604529533400970275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50560502440765800608732475 + (3035948650537329364369 : Int) * 9) * (5617833604529533400970275 : Int) = (624541061464452303370516 : Int) * 9 * 50560502440765800608732475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082F01LogY ^ 2) * q11EdgeS002G004082F01LogH5)) = N3.frac (624541061464452303370516) (5617833604529533400970275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5617833604529533400970275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5617833604529533400970275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (624541061464452303370516 : Int) * 5617833604529533400970275 = (624541061464452303370516 : Int) * 5617833604529533400970275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082F01LogY ^ 2) * q11EdgeS002G004082F01LogH5)) = q11EdgeS002G004082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F01LogY ^ 2) 4 1 q11EdgeS002G004082F01LogH5 q11EdgeS002G004082F01LogH4 q11EdgeS002G004082F01LogH5_exact hBridge32
theorem q11EdgeS002G004082F01LogH3_exact : hsum (q11EdgeS002G004082F01LogY ^ 2) 3 3 = q11EdgeS002G004082F01LogH3 := by
  have hBridge1 : q11EdgeS002G004082F01LogY = N3.frac (-55099443287) (2143923812265) := rfl
  have hInt2 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55099443287 : Int) * (-55099443287 : Int) * (4596409312796890964430225 : Int) = (3035948650537329364369 : Int) * 2143923812265 * 2143923812265 := rfl
  have hBridge6 : (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogY) = N3.frac (3035948650537329364369) (4596409312796890964430225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F01LogY ^ 2) = (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogY) := pow_two q11EdgeS002G004082F01LogY
  have hBridge8 : (q11EdgeS002G004082F01LogY ^ 2) = N3.frac (3035948650537329364369) (4596409312796890964430225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F01LogH3 = N3.frac (25835135219752180629071771948594154868757565372703) (180753038883220114796498082622552436412692755933125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F01LogH4 = N3.frac (624541061464452303370516) (5617833604529533400970275) := rfl
  have hInt19 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5617833604529533400970275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25821862697602873542356868946078919487527536561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3035948650537329364369 : Int) * (624541061464452303370516 : Int) * (25821862697602873542356868946078919487527536561875 : Int) = (1896074592758155244986143216462197318575544404 : Int) * 4596409312796890964430225 * 5617833604529533400970275 := rfl
  have hBridge23 : ((q11EdgeS002G004082F01LogY ^ 2) * q11EdgeS002G004082F01LogH4) = N3.frac (1896074592758155244986143216462197318575544404) (25821862697602873542356868946078919487527536561875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25821862697602873542356868946078919487527536561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (180753038883220114796498082622552436412692755933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25821862697602873542356868946078919487527536561875 + (1896074592758155244986143216462197318575544404 : Int) * 7) * (180753038883220114796498082622552436412692755933125 : Int) = (25835135219752180629071771948594154868757565372703 : Int) * 7 * 25821862697602873542356868946078919487527536561875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082F01LogY ^ 2) * q11EdgeS002G004082F01LogH4)) = N3.frac (25835135219752180629071771948594154868757565372703) (180753038883220114796498082622552436412692755933125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (180753038883220114796498082622552436412692755933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (180753038883220114796498082622552436412692755933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25835135219752180629071771948594154868757565372703 : Int) * 180753038883220114796498082622552436412692755933125 = (25835135219752180629071771948594154868757565372703 : Int) * 180753038883220114796498082622552436412692755933125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082F01LogY ^ 2) * q11EdgeS002G004082F01LogH4)) = q11EdgeS002G004082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F01LogY ^ 2) 3 2 q11EdgeS002G004082F01LogH4 q11EdgeS002G004082F01LogH3 q11EdgeS002G004082F01LogH4_exact hBridge32
theorem q11EdgeS002G004082F01LogH2_exact : hsum (q11EdgeS002G004082F01LogY ^ 2) 2 4 = q11EdgeS002G004082F01LogH2 := by
  have hBridge1 : q11EdgeS002G004082F01LogY = N3.frac (-55099443287) (2143923812265) := rfl
  have hInt2 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55099443287 : Int) * (-55099443287 : Int) * (4596409312796890964430225 : Int) = (3035948650537329364369 : Int) * 2143923812265 * 2143923812265 := rfl
  have hBridge6 : (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogY) = N3.frac (3035948650537329364369) (4596409312796890964430225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F01LogY ^ 2) = (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogY) := pow_two q11EdgeS002G004082F01LogY
  have hBridge8 : (q11EdgeS002G004082F01LogY ^ 2) = N3.frac (3035948650537329364369) (4596409312796890964430225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F01LogH2 = N3.frac (23748774913105878856862372137717388863640750730098647619188930401191308576) (118687850177024497096525144116335827815592815022243721903859348814832671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F01LogH3 = N3.frac (25835135219752180629071771948594154868757565372703) (180753038883220114796498082622552436412692755933125) := rfl
  have hInt19 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (180753038883220114796498082622552436412692755933125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (118687850177024497096525144116335827815592815022243721903859348814832671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3035948650537329364369 : Int) * (25835135219752180629071771948594154868757565372703 : Int) * (118687850177024497096525144116335827815592815022243721903859348814832671875 : Int) = (11204877700979437557343314450223300522187725649903238417060638224774201 : Int) * 4596409312796890964430225 * 180753038883220114796498082622552436412692755933125 := rfl
  have hBridge23 : ((q11EdgeS002G004082F01LogY ^ 2) * q11EdgeS002G004082F01LogH3) = N3.frac (11204877700979437557343314450223300522187725649903238417060638224774201) (118687850177024497096525144116335827815592815022243721903859348814832671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118687850177024497096525144116335827815592815022243721903859348814832671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (118687850177024497096525144116335827815592815022243721903859348814832671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 118687850177024497096525144116335827815592815022243721903859348814832671875 + (11204877700979437557343314450223300522187725649903238417060638224774201 : Int) * 5) * (118687850177024497096525144116335827815592815022243721903859348814832671875 : Int) = (23748774913105878856862372137717388863640750730098647619188930401191308576 : Int) * 5 * 118687850177024497096525144116335827815592815022243721903859348814832671875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082F01LogY ^ 2) * q11EdgeS002G004082F01LogH3)) = N3.frac (23748774913105878856862372137717388863640750730098647619188930401191308576) (118687850177024497096525144116335827815592815022243721903859348814832671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118687850177024497096525144116335827815592815022243721903859348814832671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118687850177024497096525144116335827815592815022243721903859348814832671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23748774913105878856862372137717388863640750730098647619188930401191308576 : Int) * 118687850177024497096525144116335827815592815022243721903859348814832671875 = (23748774913105878856862372137717388863640750730098647619188930401191308576 : Int) * 118687850177024497096525144116335827815592815022243721903859348814832671875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082F01LogY ^ 2) * q11EdgeS002G004082F01LogH3)) = q11EdgeS002G004082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F01LogY ^ 2) 2 3 q11EdgeS002G004082F01LogH3 q11EdgeS002G004082F01LogH2 q11EdgeS002G004082F01LogH3_exact hBridge32
theorem q11EdgeS002G004082F01LogH1_exact : hsum (q11EdgeS002G004082F01LogY ^ 2) 1 5 = q11EdgeS002G004082F01LogH1 := by
  have hBridge1 : q11EdgeS002G004082F01LogY = N3.frac (-55099443287) (2143923812265) := rfl
  have hInt2 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55099443287 : Int) * (-55099443287 : Int) * (4596409312796890964430225 : Int) = (3035948650537329364369 : Int) * 2143923812265 * 2143923812265 := rfl
  have hBridge6 : (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogY) = N3.frac (3035948650537329364369) (4596409312796890964430225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F01LogY ^ 2) = (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogY) := pow_two q11EdgeS002G004082F01LogY
  have hBridge8 : (q11EdgeS002G004082F01LogY ^ 2) = N3.frac (3035948650537329364369) (4596409312796890964430225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F01LogH1 = N3.frac (181918080017655199341119235744935554928649151682116316190394732047885743942017051639406117337669169) (545537939869517522300304237743743497699277749871690884608950379464612253781642653733025823757421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F01LogH2 = N3.frac (23748774913105878856862372137717388863640750730098647619188930401191308576) (118687850177024497096525144116335827815592815022243721903859348814832671875) := rfl
  have hInt19 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (118687850177024497096525144116335827815592815022243721903859348814832671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (545537939869517522300304237743743497699277749871690884608950379464612253781642653733025823757421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3035948650537329364369 : Int) * (23748774913105878856862372137717388863640750730098647619188930401191308576 : Int) * (545537939869517522300304237743743497699277749871690884608950379464612253781642653733025823757421875 : Int) = (72100061149358574351156497021055695556568391552687987411272226348326014802833728397509418528544 : Int) * 4596409312796890964430225 * 118687850177024497096525144116335827815592815022243721903859348814832671875 := rfl
  have hBridge23 : ((q11EdgeS002G004082F01LogY ^ 2) * q11EdgeS002G004082F01LogH2) = N3.frac (72100061149358574351156497021055695556568391552687987411272226348326014802833728397509418528544) (545537939869517522300304237743743497699277749871690884608950379464612253781642653733025823757421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (545537939869517522300304237743743497699277749871690884608950379464612253781642653733025823757421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (545537939869517522300304237743743497699277749871690884608950379464612253781642653733025823757421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 545537939869517522300304237743743497699277749871690884608950379464612253781642653733025823757421875 + (72100061149358574351156497021055695556568391552687987411272226348326014802833728397509418528544 : Int) * 3) * (545537939869517522300304237743743497699277749871690884608950379464612253781642653733025823757421875 : Int) = (181918080017655199341119235744935554928649151682116316190394732047885743942017051639406117337669169 : Int) * 3 * 545537939869517522300304237743743497699277749871690884608950379464612253781642653733025823757421875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082F01LogY ^ 2) * q11EdgeS002G004082F01LogH2)) = N3.frac (181918080017655199341119235744935554928649151682116316190394732047885743942017051639406117337669169) (545537939869517522300304237743743497699277749871690884608950379464612253781642653733025823757421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (545537939869517522300304237743743497699277749871690884608950379464612253781642653733025823757421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (545537939869517522300304237743743497699277749871690884608950379464612253781642653733025823757421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (181918080017655199341119235744935554928649151682116316190394732047885743942017051639406117337669169 : Int) * 545537939869517522300304237743743497699277749871690884608950379464612253781642653733025823757421875 = (181918080017655199341119235744935554928649151682116316190394732047885743942017051639406117337669169 : Int) * 545537939869517522300304237743743497699277749871690884608950379464612253781642653733025823757421875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082F01LogY ^ 2) * q11EdgeS002G004082F01LogH2)) = q11EdgeS002G004082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F01LogY ^ 2) 1 4 q11EdgeS002G004082F01LogH2 q11EdgeS002G004082F01LogH1 q11EdgeS002G004082F01LogH2_exact hBridge32
theorem q11EdgeS002G004082F01LogH0_exact : hsum (q11EdgeS002G004082F01LogY ^ 2) 0 6 = q11EdgeS002G004082F01LogH0 := by
  have hBridge1 : q11EdgeS002G004082F01LogY = N3.frac (-55099443287) (2143923812265) := rfl
  have hInt2 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-55099443287 : Int) * (-55099443287 : Int) * (4596409312796890964430225 : Int) = (3035948650537329364369 : Int) * 2143923812265 * 2143923812265 := rfl
  have hBridge6 : (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogY) = N3.frac (3035948650537329364369) (4596409312796890964430225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F01LogY ^ 2) = (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogY) := pow_two q11EdgeS002G004082F01LogY
  have hBridge8 : (q11EdgeS002G004082F01LogY ^ 2) = N3.frac (3035948650537329364369) (4596409312796890964430225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082F01LogH0 = N3.frac (2508067961249818601689092238921357240533826655242571707291873762658715978586485356948964460978603293241930927004593104611236) (2507515667300280659484183971539548600104956156718258061698771398001664779501855848082300124975121093395737055149474326171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082F01LogH1 = N3.frac (181918080017655199341119235744935554928649151682116316190394732047885743942017051639406117337669169) (545537939869517522300304237743743497699277749871690884608950379464612253781642653733025823757421875) := rfl
  have hInt19 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (545537939869517522300304237743743497699277749871690884608950379464612253781642653733025823757421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2507515667300280659484183971539548600104956156718258061698771398001664779501855848082300124975121093395737055149474326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3035948650537329364369 : Int) * (181918080017655199341119235744935554928649151682116316190394732047885743942017051639406117337669169 : Int) * (2507515667300280659484183971539548600104956156718258061698771398001664779501855848082300124975121093395737055149474326171875 : Int) = (552293949537942204908267381808640428870498524313645593102364657051199084629508866664336003482199846193871855118778439361 : Int) * 4596409312796890964430225 * 545537939869517522300304237743743497699277749871690884608950379464612253781642653733025823757421875 := rfl
  have hBridge23 : ((q11EdgeS002G004082F01LogY ^ 2) * q11EdgeS002G004082F01LogH1) = N3.frac (552293949537942204908267381808640428870498524313645593102364657051199084629508866664336003482199846193871855118778439361) (2507515667300280659484183971539548600104956156718258061698771398001664779501855848082300124975121093395737055149474326171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2507515667300280659484183971539548600104956156718258061698771398001664779501855848082300124975121093395737055149474326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2507515667300280659484183971539548600104956156718258061698771398001664779501855848082300124975121093395737055149474326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2507515667300280659484183971539548600104956156718258061698771398001664779501855848082300124975121093395737055149474326171875 + (552293949537942204908267381808640428870498524313645593102364657051199084629508866664336003482199846193871855118778439361 : Int) * 1) * (2507515667300280659484183971539548600104956156718258061698771398001664779501855848082300124975121093395737055149474326171875 : Int) = (2508067961249818601689092238921357240533826655242571707291873762658715978586485356948964460978603293241930927004593104611236 : Int) * 1 * 2507515667300280659484183971539548600104956156718258061698771398001664779501855848082300124975121093395737055149474326171875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082F01LogY ^ 2) * q11EdgeS002G004082F01LogH1)) = N3.frac (2508067961249818601689092238921357240533826655242571707291873762658715978586485356948964460978603293241930927004593104611236) (2507515667300280659484183971539548600104956156718258061698771398001664779501855848082300124975121093395737055149474326171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2507515667300280659484183971539548600104956156718258061698771398001664779501855848082300124975121093395737055149474326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2507515667300280659484183971539548600104956156718258061698771398001664779501855848082300124975121093395737055149474326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2508067961249818601689092238921357240533826655242571707291873762658715978586485356948964460978603293241930927004593104611236 : Int) * 2507515667300280659484183971539548600104956156718258061698771398001664779501855848082300124975121093395737055149474326171875 = (2508067961249818601689092238921357240533826655242571707291873762658715978586485356948964460978603293241930927004593104611236 : Int) * 2507515667300280659484183971539548600104956156718258061698771398001664779501855848082300124975121093395737055149474326171875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082F01LogY ^ 2) * q11EdgeS002G004082F01LogH1)) = q11EdgeS002G004082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082F01LogY ^ 2) 0 5 q11EdgeS002G004082F01LogH1 q11EdgeS002G004082F01LogH0 q11EdgeS002G004082F01LogH1_exact hBridge32
theorem q11EdgeS002G004082F01LogP0_exact : (q11EdgeS002G004082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G004082F01LogP0 := by
  have hBridge1 : q11EdgeS002G004082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G004082F01LogP1_exact : (q11EdgeS002G004082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G004082F01LogP1 := by
  have hBridge1 : q11EdgeS002G004082F01LogP1 = N3.frac (3035948650537329364369) (4596409312796890964430225) := rfl
  have hBridge2 : q11EdgeS002G004082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082F01LogY = N3.frac (-55099443287) (2143923812265) := rfl
  have hInt4 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55099443287 : Int) * (-55099443287 : Int) * (4596409312796890964430225 : Int) = (3035948650537329364369 : Int) * 2143923812265 * 2143923812265 := rfl
  have hBridge8 : (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogY) = N3.frac (3035948650537329364369) (4596409312796890964430225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F01LogY ^ 2) = (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogY) := pow_two q11EdgeS002G004082F01LogY
  have hBridge10 : (q11EdgeS002G004082F01LogY ^ 2) = N3.frac (3035948650537329364369) (4596409312796890964430225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3035948650537329364369 : Int) * (4596409312796890964430225 : Int) = (3035948650537329364369 : Int) * 1 * 4596409312796890964430225 := rfl
  have hBridge15 : (q11EdgeS002G004082F01LogP0 * (q11EdgeS002G004082F01LogY ^ 2)) = N3.frac (3035948650537329364369) (4596409312796890964430225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3035948650537329364369 : Int) * 4596409312796890964430225 = (3035948650537329364369 : Int) * 4596409312796890964430225 := rfl
  have hBridge19 : (q11EdgeS002G004082F01LogP0 * (q11EdgeS002G004082F01LogY ^ 2)) = q11EdgeS002G004082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F01LogY ^ 2) 0 q11EdgeS002G004082F01LogP0 q11EdgeS002G004082F01LogP1 q11EdgeS002G004082F01LogP0_exact hBridge19
theorem q11EdgeS002G004082F01LogP2_exact : (q11EdgeS002G004082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G004082F01LogP2 := by
  have hBridge1 : q11EdgeS002G004082F01LogP2 = N3.frac (9216984208699431217011570149513193566768161) (21126978570765987443746529137700934126158893550625) := rfl
  have hBridge2 : q11EdgeS002G004082F01LogP1 = N3.frac (3035948650537329364369) (4596409312796890964430225) := rfl
  have hBridge3 : q11EdgeS002G004082F01LogY = N3.frac (-55099443287) (2143923812265) := rfl
  have hInt4 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55099443287 : Int) * (-55099443287 : Int) * (4596409312796890964430225 : Int) = (3035948650537329364369 : Int) * 2143923812265 * 2143923812265 := rfl
  have hBridge8 : (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogY) = N3.frac (3035948650537329364369) (4596409312796890964430225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F01LogY ^ 2) = (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogY) := pow_two q11EdgeS002G004082F01LogY
  have hBridge10 : (q11EdgeS002G004082F01LogY ^ 2) = N3.frac (3035948650537329364369) (4596409312796890964430225) := hBridge9.trans hBridge8
  have hInt11 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21126978570765987443746529137700934126158893550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3035948650537329364369 : Int) * (3035948650537329364369 : Int) * (21126978570765987443746529137700934126158893550625 : Int) = (9216984208699431217011570149513193566768161 : Int) * 4596409312796890964430225 * 4596409312796890964430225 := rfl
  have hBridge15 : (q11EdgeS002G004082F01LogP1 * (q11EdgeS002G004082F01LogY ^ 2)) = N3.frac (9216984208699431217011570149513193566768161) (21126978570765987443746529137700934126158893550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21126978570765987443746529137700934126158893550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21126978570765987443746529137700934126158893550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9216984208699431217011570149513193566768161 : Int) * 21126978570765987443746529137700934126158893550625 = (9216984208699431217011570149513193566768161 : Int) * 21126978570765987443746529137700934126158893550625 := rfl
  have hBridge19 : (q11EdgeS002G004082F01LogP1 * (q11EdgeS002G004082F01LogY ^ 2)) = q11EdgeS002G004082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F01LogY ^ 2) 1 q11EdgeS002G004082F01LogP1 q11EdgeS002G004082F01LogP2 q11EdgeS002G004082F01LogP1_exact hBridge19
theorem q11EdgeS002G004082F01LogP3_exact : (q11EdgeS002G004082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G004082F01LogP3 := by
  have hBridge1 : q11EdgeS002G004082F01LogP3 = N3.frac (27982290770424912725313709245803541254375061844943445911717055409) (97108241053929133988066027004274768212757757745472136103157649030317640625) := rfl
  have hBridge2 : q11EdgeS002G004082F01LogP2 = N3.frac (9216984208699431217011570149513193566768161) (21126978570765987443746529137700934126158893550625) := rfl
  have hBridge3 : q11EdgeS002G004082F01LogY = N3.frac (-55099443287) (2143923812265) := rfl
  have hInt4 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55099443287 : Int) * (-55099443287 : Int) * (4596409312796890964430225 : Int) = (3035948650537329364369 : Int) * 2143923812265 * 2143923812265 := rfl
  have hBridge8 : (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogY) = N3.frac (3035948650537329364369) (4596409312796890964430225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F01LogY ^ 2) = (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogY) := pow_two q11EdgeS002G004082F01LogY
  have hBridge10 : (q11EdgeS002G004082F01LogY ^ 2) = N3.frac (3035948650537329364369) (4596409312796890964430225) := hBridge9.trans hBridge8
  have hInt11 : (21126978570765987443746529137700934126158893550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97108241053929133988066027004274768212757757745472136103157649030317640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9216984208699431217011570149513193566768161 : Int) * (3035948650537329364369 : Int) * (97108241053929133988066027004274768212757757745472136103157649030317640625 : Int) = (27982290770424912725313709245803541254375061844943445911717055409 : Int) * 21126978570765987443746529137700934126158893550625 * 4596409312796890964430225 := rfl
  have hBridge15 : (q11EdgeS002G004082F01LogP2 * (q11EdgeS002G004082F01LogY ^ 2)) = N3.frac (27982290770424912725313709245803541254375061844943445911717055409) (97108241053929133988066027004274768212757757745472136103157649030317640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97108241053929133988066027004274768212757757745472136103157649030317640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97108241053929133988066027004274768212757757745472136103157649030317640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27982290770424912725313709245803541254375061844943445911717055409 : Int) * 97108241053929133988066027004274768212757757745472136103157649030317640625 = (27982290770424912725313709245803541254375061844943445911717055409 : Int) * 97108241053929133988066027004274768212757757745472136103157649030317640625 := rfl
  have hBridge19 : (q11EdgeS002G004082F01LogP2 * (q11EdgeS002G004082F01LogY ^ 2)) = q11EdgeS002G004082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F01LogY ^ 2) 2 q11EdgeS002G004082F01LogP2 q11EdgeS002G004082F01LogP3 q11EdgeS002G004082F01LogP2_exact hBridge19
theorem q11EdgeS002G004082F01LogP4_exact : (q11EdgeS002G004082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G004082F01LogP4 := by
  have hBridge1 : q11EdgeS002G004082F01LogP4 = N3.frac (84952797903414680228044930070024894121608570804685184863493939779424204922294323321921) (446349223529605245518430739972153770844863613531383451043686674107410025821343989417930219437890625) := rfl
  have hBridge2 : q11EdgeS002G004082F01LogP3 = N3.frac (27982290770424912725313709245803541254375061844943445911717055409) (97108241053929133988066027004274768212757757745472136103157649030317640625) := rfl
  have hBridge3 : q11EdgeS002G004082F01LogY = N3.frac (-55099443287) (2143923812265) := rfl
  have hInt4 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55099443287 : Int) * (-55099443287 : Int) * (4596409312796890964430225 : Int) = (3035948650537329364369 : Int) * 2143923812265 * 2143923812265 := rfl
  have hBridge8 : (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogY) = N3.frac (3035948650537329364369) (4596409312796890964430225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F01LogY ^ 2) = (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogY) := pow_two q11EdgeS002G004082F01LogY
  have hBridge10 : (q11EdgeS002G004082F01LogY ^ 2) = N3.frac (3035948650537329364369) (4596409312796890964430225) := hBridge9.trans hBridge8
  have hInt11 : (97108241053929133988066027004274768212757757745472136103157649030317640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (446349223529605245518430739972153770844863613531383451043686674107410025821343989417930219437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27982290770424912725313709245803541254375061844943445911717055409 : Int) * (3035948650537329364369 : Int) * (446349223529605245518430739972153770844863613531383451043686674107410025821343989417930219437890625 : Int) = (84952797903414680228044930070024894121608570804685184863493939779424204922294323321921 : Int) * 97108241053929133988066027004274768212757757745472136103157649030317640625 * 4596409312796890964430225 := rfl
  have hBridge15 : (q11EdgeS002G004082F01LogP3 * (q11EdgeS002G004082F01LogY ^ 2)) = N3.frac (84952797903414680228044930070024894121608570804685184863493939779424204922294323321921) (446349223529605245518430739972153770844863613531383451043686674107410025821343989417930219437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (446349223529605245518430739972153770844863613531383451043686674107410025821343989417930219437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (446349223529605245518430739972153770844863613531383451043686674107410025821343989417930219437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84952797903414680228044930070024894121608570804685184863493939779424204922294323321921 : Int) * 446349223529605245518430739972153770844863613531383451043686674107410025821343989417930219437890625 = (84952797903414680228044930070024894121608570804685184863493939779424204922294323321921 : Int) * 446349223529605245518430739972153770844863613531383451043686674107410025821343989417930219437890625 := rfl
  have hBridge19 : (q11EdgeS002G004082F01LogP3 * (q11EdgeS002G004082F01LogY ^ 2)) = q11EdgeS002G004082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F01LogY ^ 2) 3 q11EdgeS002G004082F01LogP3 q11EdgeS002G004082F01LogP4 q11EdgeS002G004082F01LogP3_exact hBridge19
theorem q11EdgeS002G004082F01LogP5_exact : (q11EdgeS002G004082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G004082F01LogP5 := by
  have hBridge1 : q11EdgeS002G004082F01LogP5 = N3.frac (257912332154242261727324623566995257016990007381283858599628881986376671405324377887559185144354783494032849) (2051603727791138721396150522168721581904055037314938414117176598364998455956063875703700102252371803687421226940478994140625) := rfl
  have hBridge2 : q11EdgeS002G004082F01LogP4 = N3.frac (84952797903414680228044930070024894121608570804685184863493939779424204922294323321921) (446349223529605245518430739972153770844863613531383451043686674107410025821343989417930219437890625) := rfl
  have hBridge3 : q11EdgeS002G004082F01LogY = N3.frac (-55099443287) (2143923812265) := rfl
  have hInt4 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55099443287 : Int) * (-55099443287 : Int) * (4596409312796890964430225 : Int) = (3035948650537329364369 : Int) * 2143923812265 * 2143923812265 := rfl
  have hBridge8 : (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogY) = N3.frac (3035948650537329364369) (4596409312796890964430225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F01LogY ^ 2) = (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogY) := pow_two q11EdgeS002G004082F01LogY
  have hBridge10 : (q11EdgeS002G004082F01LogY ^ 2) = N3.frac (3035948650537329364369) (4596409312796890964430225) := hBridge9.trans hBridge8
  have hInt11 : (446349223529605245518430739972153770844863613531383451043686674107410025821343989417930219437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2051603727791138721396150522168721581904055037314938414117176598364998455956063875703700102252371803687421226940478994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84952797903414680228044930070024894121608570804685184863493939779424204922294323321921 : Int) * (3035948650537329364369 : Int) * (2051603727791138721396150522168721581904055037314938414117176598364998455956063875703700102252371803687421226940478994140625 : Int) = (257912332154242261727324623566995257016990007381283858599628881986376671405324377887559185144354783494032849 : Int) * 446349223529605245518430739972153770844863613531383451043686674107410025821343989417930219437890625 * 4596409312796890964430225 := rfl
  have hBridge15 : (q11EdgeS002G004082F01LogP4 * (q11EdgeS002G004082F01LogY ^ 2)) = N3.frac (257912332154242261727324623566995257016990007381283858599628881986376671405324377887559185144354783494032849) (2051603727791138721396150522168721581904055037314938414117176598364998455956063875703700102252371803687421226940478994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2051603727791138721396150522168721581904055037314938414117176598364998455956063875703700102252371803687421226940478994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2051603727791138721396150522168721581904055037314938414117176598364998455956063875703700102252371803687421226940478994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (257912332154242261727324623566995257016990007381283858599628881986376671405324377887559185144354783494032849 : Int) * 2051603727791138721396150522168721581904055037314938414117176598364998455956063875703700102252371803687421226940478994140625 = (257912332154242261727324623566995257016990007381283858599628881986376671405324377887559185144354783494032849 : Int) * 2051603727791138721396150522168721581904055037314938414117176598364998455956063875703700102252371803687421226940478994140625 := rfl
  have hBridge19 : (q11EdgeS002G004082F01LogP4 * (q11EdgeS002G004082F01LogY ^ 2)) = q11EdgeS002G004082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F01LogY ^ 2) 4 q11EdgeS002G004082F01LogP4 q11EdgeS002G004082F01LogP5 q11EdgeS002G004082F01LogP4_exact hBridge19
theorem q11EdgeS002G004082F01LogP6_exact : (q11EdgeS002G004082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G004082F01LogP6 := by
  have hBridge1 : q11EdgeS002G004082F01LogP6 = N3.frac (783008596760607255763383253990757711077309598912875793482144068736047835561522038823458085866686495976235054300677133657576157281) (9430010480588007683377165241190022786111964034526056020124332098728650325464960606608218447116949266330514379194097433860444061122940583066650390625) := rfl
  have hBridge2 : q11EdgeS002G004082F01LogP5 = N3.frac (257912332154242261727324623566995257016990007381283858599628881986376671405324377887559185144354783494032849) (2051603727791138721396150522168721581904055037314938414117176598364998455956063875703700102252371803687421226940478994140625) := rfl
  have hBridge3 : q11EdgeS002G004082F01LogY = N3.frac (-55099443287) (2143923812265) := rfl
  have hInt4 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-55099443287 : Int) * (-55099443287 : Int) * (4596409312796890964430225 : Int) = (3035948650537329364369 : Int) * 2143923812265 * 2143923812265 := rfl
  have hBridge8 : (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogY) = N3.frac (3035948650537329364369) (4596409312796890964430225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F01LogY ^ 2) = (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogY) := pow_two q11EdgeS002G004082F01LogY
  have hBridge10 : (q11EdgeS002G004082F01LogY ^ 2) = N3.frac (3035948650537329364369) (4596409312796890964430225) := hBridge9.trans hBridge8
  have hInt11 : (2051603727791138721396150522168721581904055037314938414117176598364998455956063875703700102252371803687421226940478994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9430010480588007683377165241190022786111964034526056020124332098728650325464960606608218447116949266330514379194097433860444061122940583066650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (257912332154242261727324623566995257016990007381283858599628881986376671405324377887559185144354783494032849 : Int) * (3035948650537329364369 : Int) * (9430010480588007683377165241190022786111964034526056020124332098728650325464960606608218447116949266330514379194097433860444061122940583066650390625 : Int) = (783008596760607255763383253990757711077309598912875793482144068736047835561522038823458085866686495976235054300677133657576157281 : Int) * 2051603727791138721396150522168721581904055037314938414117176598364998455956063875703700102252371803687421226940478994140625 * 4596409312796890964430225 := rfl
  have hBridge15 : (q11EdgeS002G004082F01LogP5 * (q11EdgeS002G004082F01LogY ^ 2)) = N3.frac (783008596760607255763383253990757711077309598912875793482144068736047835561522038823458085866686495976235054300677133657576157281) (9430010480588007683377165241190022786111964034526056020124332098728650325464960606608218447116949266330514379194097433860444061122940583066650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9430010480588007683377165241190022786111964034526056020124332098728650325464960606608218447116949266330514379194097433860444061122940583066650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9430010480588007683377165241190022786111964034526056020124332098728650325464960606608218447116949266330514379194097433860444061122940583066650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (783008596760607255763383253990757711077309598912875793482144068736047835561522038823458085866686495976235054300677133657576157281 : Int) * 9430010480588007683377165241190022786111964034526056020124332098728650325464960606608218447116949266330514379194097433860444061122940583066650390625 = (783008596760607255763383253990757711077309598912875793482144068736047835561522038823458085866686495976235054300677133657576157281 : Int) * 9430010480588007683377165241190022786111964034526056020124332098728650325464960606608218447116949266330514379194097433860444061122940583066650390625 := rfl
  have hBridge19 : (q11EdgeS002G004082F01LogP5 * (q11EdgeS002G004082F01LogY ^ 2)) = q11EdgeS002G004082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F01LogY ^ 2) 5 q11EdgeS002G004082F01LogP5 q11EdgeS002G004082F01LogP6 q11EdgeS002G004082F01LogP5_exact hBridge19
def q11EdgeS002G004082F01LogPositive : QI := ⟨((747991394215 : Rat) / 274877906944), ((1495982788431 : Rat) / 549755813888)⟩
theorem q11EdgeS002G004082F01LogPositive_exact : logPos q11EdgeS002G004082F01LogArgument q11EdgeS002G004082F01LogK = q11EdgeS002G004082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G004082F01LogArgument q11EdgeS002G004082F01LogK q11EdgeS002G004082F01LogDown q11EdgeS002G004082F01LogUp q11EdgeS002G004082F01LogY q11EdgeS002G004082F01LogH0 q11EdgeS002G004082F01LogP6 q11EdgeS002G004082F01LogPositive
    q11EdgeS002G004082F01LogDown_exact q11EdgeS002G004082F01LogUp_exact q11EdgeS002G004082F01LogY_exact q11EdgeS002G004082F01LogH0_exact q11EdgeS002G004082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F01LogDown = N3.frac (1044412184489) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G004082F01LogUp = N3.frac (522206092245) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G004082F01LogY = N3.frac (-55099443287) (2143923812265) := rfl
  have hBridge7 : q11EdgeS002G004082F01LogH0 = N3.frac (2508067961249818601689092238921357240533826655242571707291873762658715978586485356948964460978603293241930927004593104611236) (2507515667300280659484183971539548600104956156718258061698771398001664779501855848082300124975121093395737055149474326171875) := rfl
  have hBridge8 : q11EdgeS002G004082F01LogP6 = N3.frac (783008596760607255763383253990757711077309598912875793482144068736047835561522038823458085866686495976235054300677133657576157281) (9430010480588007683377165241190022786111964034526056020124332098728650325464960606608218447116949266330514379194097433860444061122940583066650390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1044412184489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1044412184488 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G004082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2143923812265 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2143923812264 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-55099443287 : Int) * 1 < (0 : Int) * 2143923812265 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55099443286 rfl
  have hBridge16 : q11EdgeS002G004082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G004082F01LogY) = N3.frac (55099443287) (2143923812265) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-55099443287) (2143923812265))
  have hInt18 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2507515667300280659484183971539548600104956156718258061698771398001664779501855848082300124975121093395737055149474326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5375922548752633111985780028735677295954261582632090615167299557670472756886199417463089573406547552833003701575585546777148313623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-55099443287 : Int) * (2508067961249818601689092238921357240533826655242571707291873762658715978586485356948964460978603293241930927004593104611236 : Int) * (5375922548752633111985780028735677295954261582632090615167299557670472756886199417463089573406547552833003701575585546777148313623046875 : Int) = (-138193148390826093682805780224959177327860399395626981013959362741577219398366756349865418671069076676455203482860914556038056164972732 : Int) * 2143923812265 * 2507515667300280659484183971539548600104956156718258061698771398001664779501855848082300124975121093395737055149474326171875 := rfl
  have hBridge22 : (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogH0) = N3.frac (-138193148390826093682805780224959177327860399395626981013959362741577219398366756349865418671069076676455203482860914556038056164972732) (5375922548752633111985780028735677295954261582632090615167299557670472756886199417463089573406547552833003701575585546777148313623046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5375922548752633111985780028735677295954261582632090615167299557670472756886199417463089573406547552833003701575585546777148313623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5375922548752633111985780028735677295954261582632090615167299557670472756886199417463089573406547552833003701575585546777148313623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-138193148390826093682805780224959177327860399395626981013959362741577219398366756349865418671069076676455203482860914556038056164972732 : Int) * (5375922548752633111985780028735677295954261582632090615167299557670472756886199417463089573406547552833003701575585546777148313623046875 : Int) = (-276386296781652187365611560449918354655720798791253962027918725483154438796733512699730837342138153352910406965721829112076112329945464 : Int) * 1 * 5375922548752633111985780028735677295954261582632090615167299557670472756886199417463089573406547552833003701575585546777148313623046875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogH0)) = N3.frac (-276386296781652187365611560449918354655720798791253962027918725483154438796733512699730837342138153352910406965721829112076112329945464) (5375922548752633111985780028735677295954261582632090615167299557670472756886199417463089573406547552833003701575585546777148313623046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9430010480588007683377165241190022786111964034526056020124332098728650325464960606608218447116949266330514379194097433860444061122940583066650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20217224019241146211387083173740961856883378630027672105139911632393236365548971352397538644422868169367911195340209168787936927508473451695335010052701416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55099443287 : Int) * (783008596760607255763383253990757711077309598912875793482144068736047835561522038823458085866686495976235054300677133657576157281 : Int) * (20217224019241146211387083173740961856883378630027672105139911632393236365548971352397538644422868169367911195340209168787936927508473451695335010052701416015625 : Int) = (43143337770444531404615239494509270923662151917840716637044521362485297488041185377553741007433068827651317074221525171663336355987851622647 : Int) * 2143923812265 * 9430010480588007683377165241190022786111964034526056020124332098728650325464960606608218447116949266330514379194097433860444061122940583066650390625 := rfl
  have hBridge32 : ((-q11EdgeS002G004082F01LogY) * q11EdgeS002G004082F01LogP6) = N3.frac (43143337770444531404615239494509270923662151917840716637044521362485297488041185377553741007433068827651317074221525171663336355987851622647) (20217224019241146211387083173740961856883378630027672105139911632393236365548971352397538644422868169367911195340209168787936927508473451695335010052701416015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2143923812265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-55099443287 : Int) * (-55099443287 : Int) * (4596409312796890964430225 : Int) = (3035948650537329364369 : Int) * 2143923812265 * 2143923812265 := rfl
  have hBridge37 : (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogY) = N3.frac (3035948650537329364369) (4596409312796890964430225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G004082F01LogY ^ 2) = (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogY) := pow_two q11EdgeS002G004082F01LogY
  have hBridge39 : (q11EdgeS002G004082F01LogY ^ 2) = N3.frac (3035948650537329364369) (4596409312796890964430225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4596409312796890964430225 - (3035948650537329364369 : Int) * 1) * (4596409312796890964430225 : Int) = (4593373364146353635065856 : Int) * 1 * 4596409312796890964430225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G004082F01LogY ^ 2)) = N3.frac (4593373364146353635065856) (4596409312796890964430225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20217224019241146211387083173740961856883378630027672105139911632393236365548971352397538644422868169367911195340209168787936927508473451695335010052701416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4596409312796890964430225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20203870453489736319520113101908976511388355295250655823031585667981567045771023213507624352391704829778035330300893769766043103929085112813510616678400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4593373364146353635065856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (43143337770444531404615239494509270923662151917840716637044521362485297488041185377553741007433068827651317074221525171663336355987851622647 : Int) * 4596409312796890964430225 * (20203870453489736319520113101908976511388355295250655823031585667981567045771023213507624352391704829778035330300893769766043103929085112813510616678400000000000 : Int) = (43143337770444531404615239494509270923662151917840716637044521362485297488041185377553741007433068827651317074221525171663336355987851622647 : Int) * 20217224019241146211387083173740961856883378630027672105139911632393236365548971352397538644422868169367911195340209168787936927508473451695335010052701416015625 * (4593373364146353635065856 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G004082F01LogY) * q11EdgeS002G004082F01LogP6) / ((1 : Rat) - (q11EdgeS002G004082F01LogY ^ 2))) = N3.frac (43143337770444531404615239494509270923662151917840716637044521362485297488041185377553741007433068827651317074221525171663336355987851622647) (20203870453489736319520113101908976511388355295250655823031585667981567045771023213507624352391704829778035330300893769766043103929085112813510616678400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20203870453489736319520113101908976511388355295250655823031585667981567045771023213507624352391704829778035330300893769766043103929085112813510616678400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10101935226744868159760056550954488255694177647625327911515792833990783522885511606753812176195852414889017665150446884883021551964542556406755308339200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (43143337770444531404615239494509270923662151917840716637044521362485297488041185377553741007433068827651317074221525171663336355987851622647 : Int) * (10101935226744868159760056550954488255694177647625327911515792833990783522885511606753812176195852414889017665150446884883021551964542556406755308339200000000000 : Int) = (43143337770444531404615239494509270923662151917840716637044521362485297488041185377553741007433068827651317074221525171663336355987851622647 : Int) * 1 * 20203870453489736319520113101908976511388355295250655823031585667981567045771023213507624352391704829778035330300893769766043103929085112813510616678400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G004082F01LogY) * q11EdgeS002G004082F01LogP6) / ((1 : Rat) - (q11EdgeS002G004082F01LogY ^ 2)))) = N3.frac (43143337770444531404615239494509270923662151917840716637044521362485297488041185377553741007433068827651317074221525171663336355987851622647) (10101935226744868159760056550954488255694177647625327911515792833990783522885511606753812176195852414889017665150446884883021551964542556406755308339200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G004082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G004082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G004082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G004082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((522206092245 : Int) * 1099511627776 - (1044412184489 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G004082F01LogUp - q11EdgeS002G004082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1044412184489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1044412184489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1044412184489 : Int) = (1 : Int) * 1099511627776 * (1044412184489 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G004082F01LogUp - q11EdgeS002G004082F01LogDown) / q11EdgeS002G004082F01LogDown) = N3.frac (1) (1044412184489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5375922548752633111985780028735677295954261582632090615167299557670472756886199417463089573406547552833003701575585546777148313623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10101935226744868159760056550954488255694177647625327911515792833990783522885511606753812176195852414889017665150446884883021551964542556406755308339200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (22224257498838709951472124412099874162527190824775721405334744234779723750348125534858386787630875312755838863330983146742647414321993624094861678346240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-276386296781652187365611560449918354655720798791253962027918725483154438796733512699730837342138153352910406965721829112076112329945464 : Int) * 10101935226744868159760056550954488255694177647625327911515792833990783522885511606753812176195852414889017665150446884883021551964542556406755308339200000000000 - (43143337770444531404615239494509270923662151917840716637044521362485297488041185377553741007433068827651317074221525171663336355987851622647 : Int) * 5375922548752633111985780028735677295954261582632090615167299557670472756886199417463089573406547552833003701575585546777148313623046875) * (22224257498838709951472124412099874162527190824775721405334744234779723750348125534858386787630875312755838863330983146742647414321993624094861678346240000000000 : Int) = (-1142590908466701198611445832700755443804333254961481168887884797639805471576157140767192111856994919809155808223075544714300844234108646289602796598759549199289 : Int) * 5375922548752633111985780028735677295954261582632090615167299557670472756886199417463089573406547552833003701575585546777148313623046875 * 10101935226744868159760056550954488255694177647625327911515792833990783522885511606753812176195852414889017665150446884883021551964542556406755308339200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082F01LogY) * q11EdgeS002G004082F01LogP6) / ((1 : Rat) - (q11EdgeS002G004082F01LogY ^ 2))))) = N3.frac (-1142590908466701198611445832700755443804333254961481168887884797639805471576157140767192111856994919809155808223075544714300844234108646289602796598759549199289) (22224257498838709951472124412099874162527190824775721405334744234779723750348125534858386787630875312755838863330983146742647414321993624094861678346240000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G004082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (22224257498838709951472124412099874162527190824775721405334744234779723750348125534858386787630875312755838863330983146742647414321993624094861678346240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1085168823185483884349224824809564168092147989491002021744860558338853698747467067131757167364788833630656194498583161462043330777441094926506917888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1142590908466701198611445832700755443804333254961481168887884797639805471576157140767192111856994919809155808223075544714300844234108646289602796598759549199289 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 22224257498838709951472124412099874162527190824775721405334744234779723750348125534858386787630875312755838863330983146742647414321993624094861678346240000000000) * (1085168823185483884349224824809564168092147989491002021744860558338853698747467067131757167364788833630656194498583161462043330777441094926506917888000000000000000000000 : Int) = (2952936269187812210898105935280307139012321081331610692462165717751645606609976026524951032678435426385444126949242642170874602206773115826014930234017957293902155402059 : Int) * 22224257498838709951472124412099874162527190824775721405334744234779723750348125534858386787630875312755838863330983146742647414321993624094861678346240000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082F01LogY) * q11EdgeS002G004082F01LogP6) / ((1 : Rat) - (q11EdgeS002G004082F01LogY ^ 2))))) + ((q11EdgeS002G004082F01LogK : Rat) * L2.lo)) = N3.frac (2952936269187812210898105935280307139012321081331610692462165717751645606609976026524951032678435426385444126949242642170874602206773115826014930234017957293902155402059) (1085168823185483884349224824809564168092147989491002021744860558338853698747467067131757167364788833630656194498583161462043330777441094926506917888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5375922548752633111985780028735677295954261582632090615167299557670472756886199417463089573406547552833003701575585546777148313623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10101935226744868159760056550954488255694177647625327911515792833990783522885511606753812176195852414889017665150446884883021551964542556406755308339200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (111121287494193549757360622060499370812635954123878607026673721173898618751740627674291933938154376563779194316654915733713237071609968120474308391731200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-276386296781652187365611560449918354655720798791253962027918725483154438796733512699730837342138153352910406965721829112076112329945464 : Int) * 10101935226744868159760056550954488255694177647625327911515792833990783522885511606753812176195852414889017665150446884883021551964542556406755308339200000000000 + (43143337770444531404615239494509270923662151917840716637044521362485297488041185377553741007433068827651317074221525171663336355987851622647 : Int) * 5375922548752633111985780028735677295954261582632090615167299557670472756886199417463089573406547552833003701575585546777148313623046875) * (111121287494193549757360622060499370812635954123878607026673721173898618751740627674291933938154376563779194316654915733713237071609968120474308391731200000000000 : Int) = (-5712954542333505992108075732553997528120131005928201884118856646006531591865806233861284014548068520739596738951850209363175245537669677671420583162065010298211 : Int) * 5375922548752633111985780028735677295954261582632090615167299557670472756886199417463089573406547552833003701575585546777148313623046875 * 10101935226744868159760056550954488255694177647625327911515792833990783522885511606753812176195852414889017665150446884883021551964542556406755308339200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082F01LogY) * q11EdgeS002G004082F01LogP6) / ((1 : Rat) - (q11EdgeS002G004082F01LogY ^ 2))))) = N3.frac (-5712954542333505992108075732553997528120131005928201884118856646006531591865806233861284014548068520739596738951850209363175245537669677671420583162065010298211) (111121287494193549757360622060499370812635954123878607026673721173898618751740627674291933938154376563779194316654915733713237071609968120474308391731200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (111121287494193549757360622060499370812635954123878607026673721173898618751740627674291933938154376563779194316654915733713237071609968120474308391731200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1044412184489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (111121287494193549757360622060499370812635954123878607026673721173898618751740627674291933938154376563779194316654915733713237071609968120474308391731200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5712954542333505992108075732553997528120131005928201884118856646006531591865806233861284014548068520739596738951850209363175245537669677671420583162065010298211 : Int) * 1044412184489 + (1 : Int) * 111121287494193549757360622060499370812635954123878607026673721173898618751740627674291933938154376563779194316654915733713237071609968120474308391731200000000000) * (111121287494193549757360622060499370812635954123878607026673721173898618751740627674291933938154376563779194316654915733713237071609968120474308391731200000000000 : Int) = (-5712954542227109983765294946230136701207246747147632591583506232115834038703837840685646680723738798349018861209678434679308748329798613676861689901265010298211 : Int) * 111121287494193549757360622060499370812635954123878607026673721173898618751740627674291933938154376563779194316654915733713237071609968120474308391731200000000000 * 1044412184489 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082F01LogY) * q11EdgeS002G004082F01LogP6) / ((1 : Rat) - (q11EdgeS002G004082F01LogY ^ 2))))) + ((q11EdgeS002G004082F01LogUp - q11EdgeS002G004082F01LogDown) / q11EdgeS002G004082F01LogDown)) = N3.frac (-5712954542227109983765294946230136701207246747147632591583506232115834038703837840685646680723738798349018861209678434679308748329798613676861689901265010298211) (111121287494193549757360622060499370812635954123878607026673721173898618751740627674291933938154376563779194316654915733713237071609968120474308391731200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G004082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (111121287494193549757360622060499370812635954123878607026673721173898618751740627674291933938154376563779194316654915733713237071609968120474308391731200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1085168823185483884349224824809564168092147989491002021744860558338853698747467067131757167364788833630656194498583161462043330777441094926506917888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5712954542227109983765294946230136701207246747147632591583506232115834038703837840685646680723738798349018861209678434679308748329798613676861689901265010298211 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 111121287494193549757360622060499370812635954123878607026673721173898618751740627674291933938154376563779194316654915733713237071609968120474308391731200000000000) * (1085168823185483884349224824809564168092147989491002021744860558338853698747467067131757167364788833630656194498583161462043330777441094926506917888000000000000000000000 : Int) = (2952936269188851234430688155663611970231499421330651422306955381546359549454542850234383731443749863020150454250593392123485073399227845129784512669359486670661249479861 : Int) * 111121287494193549757360622060499370812635954123878607026673721173898618751740627674291933938154376563779194316654915733713237071609968120474308391731200000000000 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082F01LogY) * q11EdgeS002G004082F01LogP6) / ((1 : Rat) - (q11EdgeS002G004082F01LogY ^ 2))))) + ((q11EdgeS002G004082F01LogUp - q11EdgeS002G004082F01LogDown) / q11EdgeS002G004082F01LogDown)) + ((q11EdgeS002G004082F01LogK : Rat) * L2.hi)) = N3.frac (2952936269188851234430688155663611970231499421330651422306955381546359549454542850234383731443749863020150454250593392123485073399227845129784512669359486670661249479861) (1085168823185483884349224824809564168092147989491002021744860558338853698747467067131757167364788833630656194498583161462043330777441094926506917888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1085168823185483884349224824809564168092147989491002021744860558338853698747467067131757167364788833630656194498583161462043330777441094926506917888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2991965576860 : Int) * 1085168823185483884349224824809564168092147989491002021744860558338853698747467067131757167364788833630656194498583161462043330777441094926506917888000000000000000000000 ≤ (2952936269187812210898105935280307139012321081331610692462165717751645606609976026524951032678435426385444126949242642170874602206773115826014930234017957293902155402059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 836284649623885120157313421661100040944676343714377448805149702303723110065283738928716172131462861375239287224441046103252457720772865333587961352810924992802831990784 rfl
  have hInt115 : (2952936269187812210898105935280307139012321081331610692462165717751645606609976026524951032678435426385444126949242642170874602206773115826014930234017957293902155402059 : Int) * 1099511627776 < ((2991965576860 : Int)+1) * 1085168823185483884349224824809564168092147989491002021744860558338853698747467067131757167364788833630656194498583161462043330777441094926506917888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 248884173561598764191911403148464127147471645776624572939710856035130588682183328203040995233325972255416907274142115358790873056668229592918956535189075007197168009215 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082F01LogY) * q11EdgeS002G004082F01LogP6) / ((1 : Rat) - (q11EdgeS002G004082F01LogY ^ 2))))) + ((q11EdgeS002G004082F01LogK : Rat) * L2.lo))) = N3.frac (2991965576860) 1099511627776 := root129_rdn_cert (2991965576860 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1085168823185483884349224824809564168092147989491002021744860558338853698747467067131757167364788833630656194498583161462043330777441094926506917888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2991965576862 : Int)-1) * 1085168823185483884349224824809564168092147989491002021744860558338853698747467067131757167364788833630656194498583161462043330777441094926506917888000000000000000000000 < (2952936269188851234430688155663611970231499421330651422306955381546359549454542850234383731443749863020150454250593392123485073399227845129784512669359486670661249479861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893534282045448142011950225055255114439371504391122498325989545277565505682193736768500637465035454579375456638951925919464312920472526725264278998525237888001440219135 rfl
  have hInt119 : (2952936269188851234430688155663611970231499421330651422306955381546359549454542850234383731443749863020150454250593392123485073399227845129784512669359486670661249479861 : Int) * 1099511627776 ≤ (2991965576862 : Int) * 1085168823185483884349224824809564168092147989491002021744860558338853698747467067131757167364788833630656194498583161462043330777441094926506917888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 191634541140035742337274599754309053652776485099879523418871013061288193065273330363256529899753379051280737859631235542579017856968568201242638889474762111998559780864 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082F01LogY) * q11EdgeS002G004082F01LogP6) / ((1 : Rat) - (q11EdgeS002G004082F01LogY ^ 2))))) + ((q11EdgeS002G004082F01LogUp - q11EdgeS002G004082F01LogDown) / q11EdgeS002G004082F01LogDown)) + ((q11EdgeS002G004082F01LogK : Rat) * L2.hi))) = N3.frac (2991965576862) 1099511627776 := root129_rup_cert (2991965576862 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G004082F01LogPositive.lo = N3.frac (747991394215) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G004082F01LogPositive.hi = N3.frac (1495982788431) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2991965576860 : Int) * 274877906944 = (747991394215 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082F01LogY) * q11EdgeS002G004082F01LogP6) / ((1 : Rat) - (q11EdgeS002G004082F01LogY ^ 2))))) + ((q11EdgeS002G004082F01LogK : Rat) * L2.lo))) = q11EdgeS002G004082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2991965576862 : Int) * 549755813888 = (1495982788431 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G004082F01LogY * q11EdgeS002G004082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082F01LogY) * q11EdgeS002G004082F01LogP6) / ((1 : Rat) - (q11EdgeS002G004082F01LogY ^ 2))))) + ((q11EdgeS002G004082F01LogUp - q11EdgeS002G004082F01LogDown) / q11EdgeS002G004082F01LogDown)) + ((q11EdgeS002G004082F01LogK : Rat) * L2.hi))) = q11EdgeS002G004082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G004082F01LogValue : QI := ⟨((747991394215 : Rat) / 274877906944), ((1495982788431 : Rat) / 549755813888)⟩
theorem q11EdgeS002G004082F01LogValue_exact : logI q11EdgeS002G004082F01LogArgument = q11EdgeS002G004082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G004082F01LogArgument q11EdgeS002G004082F01LogK q11EdgeS002G004082F01LogPositive q11EdgeS002G004082F01LogValue q11EdgeS002G004082F01LogK_exact q11EdgeS002G004082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F01LogArgument = N3.frac (613060136163356318446170281025552935428121) (40337686969297077871785399324978025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40337686969297077871785399324978025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40337686969297077871785399324978024999999 rfl
  have hInt7 : (0 : Int) * 40337686969297077871785399324978025000000 < (613060136163356318446170281025552935428121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 613060136163356318446170281025552935428120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G004082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082F01LogPositive.lo = N3.frac (747991394215) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G004082F01LogPositive.hi = N3.frac (1495982788431) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G004082F01LogValue.lo = N3.frac (747991394215) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G004082F01LogValue.hi = N3.frac (1495982788431) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (747991394215 : Int) * 274877906944 = (747991394215 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G004082F01LogPositive.lo = q11EdgeS002G004082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1495982788431 : Int) * 549755813888 = (1495982788431 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G004082F01LogPositive.hi = q11EdgeS002G004082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G004082F01AtanMagnitude : Rat := ((782417129759958880261 : Rat) / 29724925930000000000)
def q11EdgeS002G004082F01AtanReduced : Rat := ((29724925930000000000 : Rat) / 782417129759958880261)
def q11EdgeS002G004082F01AtanRatio : Rat := ((29724925930000000000 : Rat) / 782417129759958880261)
def q11EdgeS002G004082F01AtanDown : Rat := ((41771710321 : Rat) / 1099511627776)
def q11EdgeS002G004082F01AtanUp : Rat := ((20885855161 : Rat) / 549755813888)
def q11EdgeS002G004082F01AtanIndex : Nat := 0
theorem q11EdgeS002G004082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G004082F01AtanArgument = q11EdgeS002G004082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G004082F01AtanArgument = N3.frac (782417129759958880261) (29724925930000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt5 : (0 : Int) * 29724925930000000000 ≤ (782417129759958880261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 782417129759958880261 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G004082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G004082F01AtanMagnitude = N3.frac (782417129759958880261) (29724925930000000000) := rfl
  have hInt8 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (782417129759958880261 : Int) * 29724925930000000000 = (782417129759958880261 : Int) * 29724925930000000000 := rfl
  have hBridge11 : q11EdgeS002G004082F01AtanArgument = q11EdgeS002G004082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G004082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G004082F01AtanMagnitude = q11EdgeS002G004082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G004082F01AtanMagnitude = N3.frac (782417129759958880261) (29724925930000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt5 : (1 : Int) * 29724925930000000000 < (782417129759958880261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 752692203829958880260 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G004082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (782417129759958880261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (782417129759958880261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 29724925930000000000 * (782417129759958880261 : Int) = (29724925930000000000 : Int) * 1 * (782417129759958880261 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G004082F01AtanMagnitude) = N3.frac (29724925930000000000) (782417129759958880261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G004082F01AtanReduced = N3.frac (29724925930000000000) (782417129759958880261) := rfl
  have hInt14 : (782417129759958880261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (782417129759958880261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29724925930000000000 : Int) * 782417129759958880261 = (29724925930000000000 : Int) * 782417129759958880261 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G004082F01AtanMagnitude) = q11EdgeS002G004082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G004082F01AtanIndex_exact : atIdx q11EdgeS002G004082F01AtanReduced = q11EdgeS002G004082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G004082F01AtanReduced = N3.frac (29724925930000000000) (782417129759958880261) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (782417129759958880261 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782417129759958880260 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (29724925930000000000 : Int) * 8 < (1 : Int) * 782417129759958880261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544617722319958880260 rfl
  have hBridge13 : q11EdgeS002G004082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G004082F01AtanIndex]
theorem q11EdgeS002G004082F01AtanRatio_exact : (q11EdgeS002G004082F01AtanReduced - (q11EdgeS002G004082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G004082F01AtanReduced * ((q11EdgeS002G004082F01AtanIndex : Rat) / 4)) = q11EdgeS002G004082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G004082F01AtanReduced = N3.frac (29724925930000000000) (782417129759958880261) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G004082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G004082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G004082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G004082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (782417129759958880261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (782417129759958880261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((29724925930000000000 : Int) * 1 - (0 : Int) * 782417129759958880261) * (782417129759958880261 : Int) = (29724925930000000000 : Int) * 782417129759958880261 * 1 := rfl
  have hBridge16 : (q11EdgeS002G004082F01AtanReduced - ((q11EdgeS002G004082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (29724925930000000000) (782417129759958880261) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (782417129759958880261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29724925930000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 782417129759958880261 * 1 := rfl
  have hBridge22 : (q11EdgeS002G004082F01AtanReduced * ((q11EdgeS002G004082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G004082F01AtanReduced * ((q11EdgeS002G004082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (782417129759958880261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (782417129759958880261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (29724925930000000000 : Int) * 1 * (782417129759958880261 : Int) = (29724925930000000000 : Int) * 782417129759958880261 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082F01AtanReduced - ((q11EdgeS002G004082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082F01AtanReduced * ((q11EdgeS002G004082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (29724925930000000000) (782417129759958880261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G004082F01AtanRatio = N3.frac (29724925930000000000) (782417129759958880261) := rfl
  have hInt35 : (782417129759958880261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (782417129759958880261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (29724925930000000000 : Int) * 782417129759958880261 = (29724925930000000000 : Int) * 782417129759958880261 := rfl
  have hBridge38 : ((q11EdgeS002G004082F01AtanReduced - ((q11EdgeS002G004082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082F01AtanReduced * ((q11EdgeS002G004082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G004082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G004082F01AtanDown_exact : rdn q11EdgeS002G004082F01AtanRatio = q11EdgeS002G004082F01AtanDown := by
  have hBridge1 : q11EdgeS002G004082F01AtanRatio = N3.frac (29724925930000000000) (782417129759958880261) := rfl
  have hInt2 : 0 < (782417129759958880261 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (41771710321 : Int) * 782417129759958880261 ≤ (29724925930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 294060020545983126219 rfl
  have hInt4 : (29724925930000000000 : Int) * 1099511627776 < ((41771710321 : Int)+1) * 782417129759958880261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 488357109213975754041 rfl
  have hBridge5 : (rdn q11EdgeS002G004082F01AtanRatio) = N3.frac (41771710321) 1099511627776 := root129_rdn_cert (41771710321 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082F01AtanDown = N3.frac (41771710321) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41771710321 : Int) * 1099511627776 = (41771710321 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G004082F01AtanRatio) = q11EdgeS002G004082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G004082F01AtanUp_exact : rup q11EdgeS002G004082F01AtanRatio = q11EdgeS002G004082F01AtanUp := by
  have hBridge1 : q11EdgeS002G004082F01AtanRatio = N3.frac (29724925930000000000) (782417129759958880261) := rfl
  have hInt2 : 0 < (782417129759958880261 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((41771710322 : Int)-1) * 782417129759958880261 < (29724925930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 294060020545983126218 rfl
  have hInt4 : (29724925930000000000 : Int) * 1099511627776 ≤ (41771710322 : Int) * 782417129759958880261 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 488357109213975754042 rfl
  have hBridge5 : (rup q11EdgeS002G004082F01AtanRatio) = N3.frac (41771710322) 1099511627776 := root129_rup_cert (41771710322 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082F01AtanUp = N3.frac (20885855161) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41771710322 : Int) * 549755813888 = (20885855161 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G004082F01AtanRatio) = q11EdgeS002G004082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G004082F01AtanH0 : Rat := ((813017711780549208299810490142858317308102186942404573454779211150687130736213465844375018407320399105640720494490079445263 : Rat) / (315 * 2 ^ 400))
def q11EdgeS002G004082F01AtanH1 : Rat := ((224084614277256532314313478659303093204720328069410847583681327856081850671170476929689209149825297 : Rat) / (315 * 2 ^ 320))
def q11EdgeS002G004082F01AtanH2 : Rat := ((111196737506263952709250606239793547990857916818503333400792611541183379663 : Rat) / (315 * 2 ^ 240))
def q11EdgeS002G004082F01AtanH3 : Rat := ((13138766195480161134655221467615836170133559380445 : Rat) / (63 * 2 ^ 160))
def q11EdgeS002G004082F01AtanH4 : Rat := ((1207498193973877007314597 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G004082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082F01AtanP1 : Rat := ((1744875783141537923041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G004082F01AtanP2 : Rat := ((3044591498593795277600750215864760038687681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G004082F01AtanP3 : Rat := ((5312433975454917091164562850015606409789208220948932176012757921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G004082F01AtanP4 : Rat := ((9269537393309612111824180722987978274232680085155996295843149281713949539856661157761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G004082F01AtanP5 : Rat := ((16174191318510879465245428524726087068131884596321600781074397478317244016622184763962300870981390377871201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G004082F01AtanP6 : Rat := ((28221954743567734647028541560725100730242543559326608088323060964269660235487210204997278426630214404918929019471694956548242241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G004082F01AtanH6_exact : hsum (-q11EdgeS002G004082F01AtanDown ^ 2) 6 0 = q11EdgeS002G004082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G004082F01AtanDown = N3.frac (41771710321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41771710321 : Int) * (41771710321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1744875783141537923041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanDown) = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F01AtanDown ^ 2) = (q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanDown) := pow_two q11EdgeS002G004082F01AtanDown
  have hBridge8 : (q11EdgeS002G004082F01AtanDown ^ 2) = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F01AtanDown ^ 2)) = N3.frac (-1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G004082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G004082F01AtanH5_exact : hsum (-q11EdgeS002G004082F01AtanDown ^ 2) 5 1 = q11EdgeS002G004082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G004082F01AtanDown = N3.frac (41771710321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41771710321 : Int) * (41771710321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1744875783141537923041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanDown) = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F01AtanDown ^ 2) = (q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanDown) := pow_two q11EdgeS002G004082F01AtanDown
  have hBridge8 : (q11EdgeS002G004082F01AtanDown ^ 2) = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F01AtanDown ^ 2)) = N3.frac (-1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1744875783141537923041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F01AtanDown ^ 2)) * q11EdgeS002G004082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082F01AtanDown ^ 2)) * q11EdgeS002G004082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082F01AtanDown ^ 2)) * q11EdgeS002G004082F01AtanH6)) = q11EdgeS002G004082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F01AtanDown ^ 2) 5 0 q11EdgeS002G004082F01AtanH6 q11EdgeS002G004082F01AtanH5 q11EdgeS002G004082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_df16c70c93743b33 : q11EdgeS002G004082F01AtanH4 = N3.frac (1207498193973877007314597) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G004082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F01AtanH4_exact : hsum (-q11EdgeS002G004082F01AtanDown ^ 2) 4 2 = q11EdgeS002G004082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G004082F01AtanDown = N3.frac (41771710321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41771710321 : Int) * (41771710321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1744875783141537923041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanDown) = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F01AtanDown ^ 2) = (q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanDown) := pow_two q11EdgeS002G004082F01AtanDown
  have hBridge8 : (q11EdgeS002G004082F01AtanDown ^ 2) = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F01AtanDown ^ 2)) = N3.frac (-1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F01AtanH4 = N3.frac (1207498193973877007314597) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_df16c70c93743b33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1744875783141537923041 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-158625071194685265731 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F01AtanDown ^ 2)) * q11EdgeS002G004082F01AtanH5) = N3.frac (-158625071194685265731) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-158625071194685265731 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1207498193973877007314597 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082F01AtanDown ^ 2)) * q11EdgeS002G004082F01AtanH5)) = N3.frac (1207498193973877007314597) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1207498193973877007314597 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1207498193973877007314597 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082F01AtanDown ^ 2)) * q11EdgeS002G004082F01AtanH5)) = q11EdgeS002G004082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F01AtanDown ^ 2) 4 1 q11EdgeS002G004082F01AtanH5 q11EdgeS002G004082F01AtanH4 q11EdgeS002G004082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_494ca8c43d14af56 : q11EdgeS002G004082F01AtanH3 = N3.frac (13138766195480161134655221467615836170133559380445) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G004082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F01AtanH3_exact : hsum (-q11EdgeS002G004082F01AtanDown ^ 2) 3 3 = q11EdgeS002G004082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G004082F01AtanDown = N3.frac (41771710321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41771710321 : Int) * (41771710321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1744875783141537923041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanDown) = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F01AtanDown ^ 2) = (q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanDown) := pow_two q11EdgeS002G004082F01AtanDown
  have hBridge8 : (q11EdgeS002G004082F01AtanDown ^ 2) = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F01AtanDown ^ 2)) = N3.frac (-1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F01AtanH3 = N3.frac (13138766195480161134655221467615836170133559380445) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_494ca8c43d14af56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F01AtanH4 = N3.frac (1207498193973877007314597) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_df16c70c93743b33
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1744875783141537923041 : Int) * (1207498193973877007314597 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-2106934356852161311134575261530143824261929477 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F01AtanDown ^ 2)) * q11EdgeS002G004082F01AtanH4) = N3.frac (-2106934356852161311134575261530143824261929477) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-2106934356852161311134575261530143824261929477 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13138766195480161134655221467615836170133559380445 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082F01AtanDown ^ 2)) * q11EdgeS002G004082F01AtanH4)) = N3.frac (13138766195480161134655221467615836170133559380445) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13138766195480161134655221467615836170133559380445 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13138766195480161134655221467615836170133559380445 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082F01AtanDown ^ 2)) * q11EdgeS002G004082F01AtanH4)) = q11EdgeS002G004082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F01AtanDown ^ 2) 3 2 q11EdgeS002G004082F01AtanH4 q11EdgeS002G004082F01AtanH3 q11EdgeS002G004082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f1ae30de8f012072 : q11EdgeS002G004082F01AtanH2 = N3.frac (111196737506263952709250606239793547990857916818503333400792611541183379663) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G004082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F01AtanH2_exact : hsum (-q11EdgeS002G004082F01AtanDown ^ 2) 2 4 = q11EdgeS002G004082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G004082F01AtanDown = N3.frac (41771710321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41771710321 : Int) * (41771710321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1744875783141537923041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanDown) = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F01AtanDown ^ 2) = (q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanDown) := pow_two q11EdgeS002G004082F01AtanDown
  have hBridge8 : (q11EdgeS002G004082F01AtanDown ^ 2) = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F01AtanDown ^ 2)) = N3.frac (-1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F01AtanH2 = N3.frac (111196737506263952709250606239793547990857916818503333400792611541183379663) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f1ae30de8f012072
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F01AtanH3 = N3.frac (13138766195480161134655221467615836170133559380445) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_494ca8c43d14af56
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-1744875783141537923041 : Int) * (13138766195480161134655221467615836170133559380445 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-22925514954852010899427261402063701254713736932132192173715828050333245 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F01AtanDown ^ 2)) * q11EdgeS002G004082F01AtanH3) = N3.frac (-22925514954852010899427261402063701254713736932132192173715828050333245) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-22925514954852010899427261402063701254713736932132192173715828050333245 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111196737506263952709250606239793547990857916818503333400792611541183379663 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082F01AtanDown ^ 2)) * q11EdgeS002G004082F01AtanH3)) = N3.frac (111196737506263952709250606239793547990857916818503333400792611541183379663) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111196737506263952709250606239793547990857916818503333400792611541183379663 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111196737506263952709250606239793547990857916818503333400792611541183379663 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082F01AtanDown ^ 2)) * q11EdgeS002G004082F01AtanH3)) = q11EdgeS002G004082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F01AtanDown ^ 2) 2 3 q11EdgeS002G004082F01AtanH3 q11EdgeS002G004082F01AtanH2 q11EdgeS002G004082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_15f09e8a3a7f220f : q11EdgeS002G004082F01AtanH1 = N3.frac (224084614277256532314313478659303093204720328069410847583681327856081850671170476929689209149825297) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G004082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F01AtanH1_exact : hsum (-q11EdgeS002G004082F01AtanDown ^ 2) 1 5 = q11EdgeS002G004082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G004082F01AtanDown = N3.frac (41771710321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41771710321 : Int) * (41771710321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1744875783141537923041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanDown) = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F01AtanDown ^ 2) = (q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanDown) := pow_two q11EdgeS002G004082F01AtanDown
  have hBridge8 : (q11EdgeS002G004082F01AtanDown ^ 2) = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F01AtanDown ^ 2)) = N3.frac (-1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F01AtanH1 = N3.frac (224084614277256532314313478659303093204720328069410847583681327856081850671170476929689209149825297) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_15f09e8a3a7f220f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F01AtanH2 = N3.frac (111196737506263952709250606239793547990857916818503333400792611541183379663) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f1ae30de8f012072
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1744875783141537923041 : Int) * (111196737506263952709250606239793547990857916818503333400792611541183379663 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-194024494439026337163800488499878828563646778037693260758040965251220535796780822721809978515183 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F01AtanDown ^ 2)) * q11EdgeS002G004082F01AtanH2) = N3.frac (-194024494439026337163800488499878828563646778037693260758040965251220535796780822721809978515183) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-194024494439026337163800488499878828563646778037693260758040965251220535796780822721809978515183 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224084614277256532314313478659303093204720328069410847583681327856081850671170476929689209149825297 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082F01AtanDown ^ 2)) * q11EdgeS002G004082F01AtanH2)) = N3.frac (224084614277256532314313478659303093204720328069410847583681327856081850671170476929689209149825297) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224084614277256532314313478659303093204720328069410847583681327856081850671170476929689209149825297 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224084614277256532314313478659303093204720328069410847583681327856081850671170476929689209149825297 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082F01AtanDown ^ 2)) * q11EdgeS002G004082F01AtanH2)) = q11EdgeS002G004082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F01AtanDown ^ 2) 1 4 q11EdgeS002G004082F01AtanH2 q11EdgeS002G004082F01AtanH1 q11EdgeS002G004082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0df2e9179e2063a6 : q11EdgeS002G004082F01AtanH0 = N3.frac (813017711780549208299810490142858317308102186942404573454779211150687130736213465844375018407320399105640720494490079445263) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G004082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F01AtanH0_exact : hsum (-q11EdgeS002G004082F01AtanDown ^ 2) 0 6 = q11EdgeS002G004082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G004082F01AtanDown = N3.frac (41771710321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41771710321 : Int) * (41771710321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1744875783141537923041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanDown) = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082F01AtanDown ^ 2) = (q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanDown) := pow_two q11EdgeS002G004082F01AtanDown
  have hBridge8 : (q11EdgeS002G004082F01AtanDown ^ 2) = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082F01AtanDown ^ 2)) = N3.frac (-1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082F01AtanH0 = N3.frac (813017711780549208299810490142858317308102186942404573454779211150687130736213465844375018407320399105640720494490079445263) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0df2e9179e2063a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082F01AtanH1 = N3.frac (224084614277256532314313478659303093204720328069410847583681327856081850671170476929689209149825297) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_15f09e8a3a7f220f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1744875783141537923041 : Int) * (224084614277256532314313478659303093204720328069410847583681327856081850671170476929689209149825297 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-390999816826997441804049038090423105755137798800833086878486159616870199091510463963267875923017796668778676925380968177 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082F01AtanDown ^ 2)) * q11EdgeS002G004082F01AtanH1) = N3.frac (-390999816826997441804049038090423105755137798800833086878486159616870199091510463963267875923017796668778676925380968177) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-390999816826997441804049038090423105755137798800833086878486159616870199091510463963267875923017796668778676925380968177 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (813017711780549208299810490142858317308102186942404573454779211150687130736213465844375018407320399105640720494490079445263 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082F01AtanDown ^ 2)) * q11EdgeS002G004082F01AtanH1)) = N3.frac (813017711780549208299810490142858317308102186942404573454779211150687130736213465844375018407320399105640720494490079445263) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (813017711780549208299810490142858317308102186942404573454779211150687130736213465844375018407320399105640720494490079445263 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (813017711780549208299810490142858317308102186942404573454779211150687130736213465844375018407320399105640720494490079445263 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082F01AtanDown ^ 2)) * q11EdgeS002G004082F01AtanH1)) = q11EdgeS002G004082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082F01AtanDown ^ 2) 0 5 q11EdgeS002G004082F01AtanH1 q11EdgeS002G004082F01AtanH0 q11EdgeS002G004082F01AtanH1_exact hBridge33
theorem q11EdgeS002G004082F01AtanP0_exact : (q11EdgeS002G004082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G004082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G004082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_42e1d3881b3effcc : q11EdgeS002G004082F01AtanP1 = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G004082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F01AtanP1_exact : (q11EdgeS002G004082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G004082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G004082F01AtanP1 = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_42e1d3881b3effcc
  have hBridge2 : q11EdgeS002G004082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082F01AtanDown = N3.frac (41771710321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41771710321 : Int) * (41771710321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1744875783141537923041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanDown) = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F01AtanDown ^ 2) = (q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanDown) := pow_two q11EdgeS002G004082F01AtanDown
  have hBridge10 : (q11EdgeS002G004082F01AtanDown ^ 2) = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1744875783141537923041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1744875783141537923041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F01AtanP0 * (q11EdgeS002G004082F01AtanDown ^ 2)) = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1744875783141537923041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1744875783141537923041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F01AtanP0 * (q11EdgeS002G004082F01AtanDown ^ 2)) = q11EdgeS002G004082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F01AtanDown ^ 2) 0 q11EdgeS002G004082F01AtanP0 q11EdgeS002G004082F01AtanP1 q11EdgeS002G004082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_885f1384d31d2571 : q11EdgeS002G004082F01AtanP2 = N3.frac (3044591498593795277600750215864760038687681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G004082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F01AtanP2_exact : (q11EdgeS002G004082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G004082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G004082F01AtanP2 = N3.frac (3044591498593795277600750215864760038687681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_885f1384d31d2571
  have hBridge2 : q11EdgeS002G004082F01AtanP1 = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_42e1d3881b3effcc
  have hBridge3 : q11EdgeS002G004082F01AtanDown = N3.frac (41771710321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41771710321 : Int) * (41771710321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1744875783141537923041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanDown) = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F01AtanDown ^ 2) = (q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanDown) := pow_two q11EdgeS002G004082F01AtanDown
  have hBridge10 : (q11EdgeS002G004082F01AtanDown ^ 2) = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1744875783141537923041 : Int) * (1744875783141537923041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3044591498593795277600750215864760038687681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F01AtanP1 * (q11EdgeS002G004082F01AtanDown ^ 2)) = N3.frac (3044591498593795277600750215864760038687681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3044591498593795277600750215864760038687681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3044591498593795277600750215864760038687681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F01AtanP1 * (q11EdgeS002G004082F01AtanDown ^ 2)) = q11EdgeS002G004082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F01AtanDown ^ 2) 1 q11EdgeS002G004082F01AtanP1 q11EdgeS002G004082F01AtanP2 q11EdgeS002G004082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_53e4bb78baafe8f4 : q11EdgeS002G004082F01AtanP3 = N3.frac (5312433975454917091164562850015606409789208220948932176012757921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G004082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F01AtanP3_exact : (q11EdgeS002G004082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G004082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G004082F01AtanP3 = N3.frac (5312433975454917091164562850015606409789208220948932176012757921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_53e4bb78baafe8f4
  have hBridge2 : q11EdgeS002G004082F01AtanP2 = N3.frac (3044591498593795277600750215864760038687681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_885f1384d31d2571
  have hBridge3 : q11EdgeS002G004082F01AtanDown = N3.frac (41771710321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41771710321 : Int) * (41771710321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1744875783141537923041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanDown) = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F01AtanDown ^ 2) = (q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanDown) := pow_two q11EdgeS002G004082F01AtanDown
  have hBridge10 : (q11EdgeS002G004082F01AtanDown ^ 2) = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3044591498593795277600750215864760038687681 : Int) * (1744875783141537923041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5312433975454917091164562850015606409789208220948932176012757921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F01AtanP2 * (q11EdgeS002G004082F01AtanDown ^ 2)) = N3.frac (5312433975454917091164562850015606409789208220948932176012757921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5312433975454917091164562850015606409789208220948932176012757921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5312433975454917091164562850015606409789208220948932176012757921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F01AtanP2 * (q11EdgeS002G004082F01AtanDown ^ 2)) = q11EdgeS002G004082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F01AtanDown ^ 2) 2 q11EdgeS002G004082F01AtanP2 q11EdgeS002G004082F01AtanP3 q11EdgeS002G004082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1becac3a462d3db6 : q11EdgeS002G004082F01AtanP4 = N3.frac (9269537393309612111824180722987978274232680085155996295843149281713949539856661157761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G004082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F01AtanP4_exact : (q11EdgeS002G004082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G004082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G004082F01AtanP4 = N3.frac (9269537393309612111824180722987978274232680085155996295843149281713949539856661157761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1becac3a462d3db6
  have hBridge2 : q11EdgeS002G004082F01AtanP3 = N3.frac (5312433975454917091164562850015606409789208220948932176012757921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_53e4bb78baafe8f4
  have hBridge3 : q11EdgeS002G004082F01AtanDown = N3.frac (41771710321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41771710321 : Int) * (41771710321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1744875783141537923041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanDown) = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F01AtanDown ^ 2) = (q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanDown) := pow_two q11EdgeS002G004082F01AtanDown
  have hBridge10 : (q11EdgeS002G004082F01AtanDown ^ 2) = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5312433975454917091164562850015606409789208220948932176012757921 : Int) * (1744875783141537923041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9269537393309612111824180722987978274232680085155996295843149281713949539856661157761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F01AtanP3 * (q11EdgeS002G004082F01AtanDown ^ 2)) = N3.frac (9269537393309612111824180722987978274232680085155996295843149281713949539856661157761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9269537393309612111824180722987978274232680085155996295843149281713949539856661157761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9269537393309612111824180722987978274232680085155996295843149281713949539856661157761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F01AtanP3 * (q11EdgeS002G004082F01AtanDown ^ 2)) = q11EdgeS002G004082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F01AtanDown ^ 2) 3 q11EdgeS002G004082F01AtanP3 q11EdgeS002G004082F01AtanP4 q11EdgeS002G004082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1a502f944b0e9ee3 : q11EdgeS002G004082F01AtanP5 = N3.frac (16174191318510879465245428524726087068131884596321600781074397478317244016622184763962300870981390377871201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G004082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F01AtanP5_exact : (q11EdgeS002G004082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G004082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G004082F01AtanP5 = N3.frac (16174191318510879465245428524726087068131884596321600781074397478317244016622184763962300870981390377871201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1a502f944b0e9ee3
  have hBridge2 : q11EdgeS002G004082F01AtanP4 = N3.frac (9269537393309612111824180722987978274232680085155996295843149281713949539856661157761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1becac3a462d3db6
  have hBridge3 : q11EdgeS002G004082F01AtanDown = N3.frac (41771710321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41771710321 : Int) * (41771710321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1744875783141537923041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanDown) = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F01AtanDown ^ 2) = (q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanDown) := pow_two q11EdgeS002G004082F01AtanDown
  have hBridge10 : (q11EdgeS002G004082F01AtanDown ^ 2) = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9269537393309612111824180722987978274232680085155996295843149281713949539856661157761 : Int) * (1744875783141537923041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (16174191318510879465245428524726087068131884596321600781074397478317244016622184763962300870981390377871201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F01AtanP4 * (q11EdgeS002G004082F01AtanDown ^ 2)) = N3.frac (16174191318510879465245428524726087068131884596321600781074397478317244016622184763962300870981390377871201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16174191318510879465245428524726087068131884596321600781074397478317244016622184763962300870981390377871201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (16174191318510879465245428524726087068131884596321600781074397478317244016622184763962300870981390377871201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F01AtanP4 * (q11EdgeS002G004082F01AtanDown ^ 2)) = q11EdgeS002G004082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F01AtanDown ^ 2) 4 q11EdgeS002G004082F01AtanP4 q11EdgeS002G004082F01AtanP5 q11EdgeS002G004082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_79f2b7a5664c0a1f : q11EdgeS002G004082F01AtanP6 = N3.frac (28221954743567734647028541560725100730242543559326608088323060964269660235487210204997278426630214404918929019471694956548242241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G004082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F01AtanP6_exact : (q11EdgeS002G004082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G004082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G004082F01AtanP6 = N3.frac (28221954743567734647028541560725100730242543559326608088323060964269660235487210204997278426630214404918929019471694956548242241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_79f2b7a5664c0a1f
  have hBridge2 : q11EdgeS002G004082F01AtanP5 = N3.frac (16174191318510879465245428524726087068131884596321600781074397478317244016622184763962300870981390377871201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1a502f944b0e9ee3
  have hBridge3 : q11EdgeS002G004082F01AtanDown = N3.frac (41771710321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41771710321 : Int) * (41771710321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1744875783141537923041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanDown) = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082F01AtanDown ^ 2) = (q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanDown) := pow_two q11EdgeS002G004082F01AtanDown
  have hBridge10 : (q11EdgeS002G004082F01AtanDown ^ 2) = N3.frac (1744875783141537923041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16174191318510879465245428524726087068131884596321600781074397478317244016622184763962300870981390377871201 : Int) * (1744875783141537923041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (28221954743567734647028541560725100730242543559326608088323060964269660235487210204997278426630214404918929019471694956548242241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082F01AtanP5 * (q11EdgeS002G004082F01AtanDown ^ 2)) = N3.frac (28221954743567734647028541560725100730242543559326608088323060964269660235487210204997278426630214404918929019471694956548242241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28221954743567734647028541560725100730242543559326608088323060964269660235487210204997278426630214404918929019471694956548242241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (28221954743567734647028541560725100730242543559326608088323060964269660235487210204997278426630214404918929019471694956548242241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082F01AtanP5 * (q11EdgeS002G004082F01AtanDown ^ 2)) = q11EdgeS002G004082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082F01AtanDown ^ 2) 5 q11EdgeS002G004082F01AtanP5 q11EdgeS002G004082F01AtanP6 q11EdgeS002G004082F01AtanP5_exact hBridge19
def q11EdgeS002G004082F01AtanSeries : QI := ⟨((533734492504330931746378954556115561070484092360313221002075097626119444641370820474507973025337146197741085038846476085130364446061519424372607251485708205109 : Rat) / (4095 * 2 ^ 520)), ((533734492517114492802616913235253649048746103923396157599147523476049363453580403460976875811824364749442329510011347402361311876105671300579502660071324173259 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS002G004082F01AtanShifted : QI := ⟨((533734492504330931746378954556115561070484092360313221002075097626119444641370820474507973025337146197741085038846476085130364446061519424372607251485708205109 : Rat) / (4095 * 2 ^ 520)), ((533734492517114492802616913235253649048746103923396157599147523476049363453580403460976875811824364749442329510011347402361311876105671300579502660071324173259 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS002G004082F01AtanPositive : QI := ⟨((410935694789771480330735240370556381198182820892086862200037816917235840975456918825299471539971616541222781736833612687920710247493879201073417522780152877107341821723499937 : Rat) / (78105926513671875 * 2 ^ 520)), ((410935694790015307409106599713603050298665555972685287105030268961439542146204397360949360553767864450488413389521381859135977780184202785827635276395202527474720564220568159 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS002G004082F01AtanValue : QI := ⟨((842678597611 : Rat) / 549755813888), ((210669649403 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_b05893d17a7bae38 : q11EdgeS002G004082F01AtanSeries.lo = N3.frac (533734492504330931746378954556115561070484092360313221002075097626119444641370820474507973025337146197741085038846476085130364446061519424372607251485708205109) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b0d873eadd3c47e : q11EdgeS002G004082F01AtanSeries.hi = N3.frac (533734492517114492802616913235253649048746103923396157599147523476049363453580403460976875811824364749442329510011347402361311876105671300579502660071324173259) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F01AtanSeries_exact : atser q11EdgeS002G004082F01AtanRatio = q11EdgeS002G004082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G004082F01AtanRatio q11EdgeS002G004082F01AtanDown q11EdgeS002G004082F01AtanUp q11EdgeS002G004082F01AtanH0 q11EdgeS002G004082F01AtanP6 q11EdgeS002G004082F01AtanSeries
    q11EdgeS002G004082F01AtanDown_exact q11EdgeS002G004082F01AtanUp_exact q11EdgeS002G004082F01AtanH0_exact q11EdgeS002G004082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F01AtanDown = N3.frac (41771710321) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G004082F01AtanUp = N3.frac (20885855161) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G004082F01AtanH0 = N3.frac (813017711780549208299810490142858317308102186942404573454779211150687130736213465844375018407320399105640720494490079445263) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0df2e9179e2063a6
  have hBridge7 : q11EdgeS002G004082F01AtanP6 = N3.frac (28221954743567734647028541560725100730242543559326608088323060964269660235487210204997278426630214404918929019471694956548242241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_79f2b7a5664c0a1f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (41771710321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41771710321 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G004082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (41771710321 : Int) * (813017711780549208299810490142858317308102186942404573454779211150687130736213465844375018407320399105640720494490079445263 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (33961140342339370651385572713444503537539545059224712553538603401199395905215764359670660936199630497274931653597567475195802411659423 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanH0) = N3.frac (33961140342339370651385572713444503537539545059224712553538603401199395905215764359670660936199630497274931653597567475195802411659423) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (41771710321 : Int) * (28221954743567734647028541560725100730242543559326608088323060964269660235487210204997278426630214404918929019471694956548242241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1178879318240683249717871421493718138417237093630415350892926485263495178685864388983581341030579968308394900490932210183809856952787869361 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanP6) = N3.frac (1178879318240683249717871421493718138417237093630415350892926485263495178685864388983581341030579968308394900490932210183809856952787869361) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1178879318240683249717871421493718138417237093630415350892926485263495178685864388983581341030579968308394900490932210183809856952787869361 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1178879318240683249717871421493718138417237093630415350892926485263495178685864388983581341030579968308394900490932210183809856952787869361 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanP6) / (13 : Rat)) = N3.frac (1178879318240683249717871421493718138417237093630415350892926485263495178685864388983581341030579968308394900490932210183809856952787869361) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((33961140342339370651385572713444503537539545059224712553538603401199395905215764359670660936199630497274931653597567475195802411659423 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1178879318240683249717871421493718138417237093630415350892926485263495178685864388983581341030579968308394900490932210183809856952787869361 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (533734492504330931746378954556115561070484092360313221002075097626119444641370820474507973025337146197741085038846476085130364446061519424372607251485708205109 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanH0) - ((q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanP6) / (13 : Rat))) = N3.frac (533734492504330931746378954556115561070484092360313221002075097626119444641370820474507973025337146197741085038846476085130364446061519424372607251485708205109) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((33961140342339370651385572713444503537539545059224712553538603401199395905215764359670660936199630497274931653597567475195802411659423 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1178879318240683249717871421493718138417237093630415350892926485263495178685864388983581341030579968308394900490932210183809856952787869361 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (533734492504330932489072925047746008392743087901355648204934466613281115703914506190509935597431711257397329888111856119419151755348811840172817131742065902539 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanH0) + ((q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanP6) / (13 : Rat))) = N3.frac (533734492504330932489072925047746008392743087901355648204934466613281115703914506190509935597431711257397329888111856119419151755348811840172817131742065902539) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20885855161 : Int) * 1099511627776 - (41771710321 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G004082F01AtanUp - q11EdgeS002G004082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((533734492504330932489072925047746008392743087901355648204934466613281115703914506190509935597431711257397329888111856119419151755348811840172817131742065902539 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (533734492517114492802616913235253649048746103923396157599147523476049363453580403460976875811824364749442329510011347402361311876105671300579502660071324173259 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanH0) + ((q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G004082F01AtanUp - q11EdgeS002G004082F01AtanDown)) = N3.frac (533734492517114492802616913235253649048746103923396157599147523476049363453580403460976875811824364749442329510011347402361311876105671300579502660071324173259) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G004082F01AtanSeries.lo = N3.frac (533734492504330931746378954556115561070484092360313221002075097626119444641370820474507973025337146197741085038846476085130364446061519424372607251485708205109) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b05893d17a7bae38
  have hBridge52 : q11EdgeS002G004082F01AtanSeries.hi = N3.frac (533734492517114492802616913235253649048746103923396157599147523476049363453580403460976875811824364749442329510011347402361311876105671300579502660071324173259) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b0d873eadd3c47e
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (533734492504330931746378954556115561070484092360313221002075097626119444641370820474507973025337146197741085038846476085130364446061519424372607251485708205109 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (533734492504330931746378954556115561070484092360313221002075097626119444641370820474507973025337146197741085038846476085130364446061519424372607251485708205109 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanH0) - ((q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanP6) / (13 : Rat))) = q11EdgeS002G004082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (533734492517114492802616913235253649048746103923396157599147523476049363453580403460976875811824364749442329510011347402361311876105671300579502660071324173259 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (533734492517114492802616913235253649048746103923396157599147523476049363453580403460976875811824364749442329510011347402361311876105671300579502660071324173259 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanH0) + ((q11EdgeS002G004082F01AtanDown * q11EdgeS002G004082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G004082F01AtanUp - q11EdgeS002G004082F01AtanDown)) = q11EdgeS002G004082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b3f352a01f260887 : q11EdgeS002G004082F01AtanShifted.lo = N3.frac (533734492504330931746378954556115561070484092360313221002075097626119444641370820474507973025337146197741085038846476085130364446061519424372607251485708205109) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d3edf58e6e5e460a : q11EdgeS002G004082F01AtanShifted.hi = N3.frac (533734492517114492802616913235253649048746103923396157599147523476049363453580403460976875811824364749442329510011347402361311876105671300579502660071324173259) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F01AtanShifted_exact : atanS q11EdgeS002G004082F01AtanReduced = q11EdgeS002G004082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G004082F01AtanReduced q11EdgeS002G004082F01AtanRatio q11EdgeS002G004082F01AtanIndex q11EdgeS002G004082F01AtanSeries q11EdgeS002G004082F01AtanShifted
    q11EdgeS002G004082F01AtanIndex_exact q11EdgeS002G004082F01AtanRatio_exact q11EdgeS002G004082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F01AtanSeries.lo = N3.frac (533734492504330931746378954556115561070484092360313221002075097626119444641370820474507973025337146197741085038846476085130364446061519424372607251485708205109) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b05893d17a7bae38
  have hBridge5 : q11EdgeS002G004082F01AtanSeries.hi = N3.frac (533734492517114492802616913235253649048746103923396157599147523476049363453580403460976875811824364749442329510011347402361311876105671300579502660071324173259) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b0d873eadd3c47e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (533734492504330931746378954556115561070484092360313221002075097626119444641370820474507973025337146197741085038846476085130364446061519424372607251485708205109 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (533734492504330931746378954556115561070484092360313221002075097626119444641370820474507973025337146197741085038846476085130364446061519424372607251485708205109 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G004082F01AtanSeries.lo) = N3.frac (533734492504330931746378954556115561070484092360313221002075097626119444641370820474507973025337146197741085038846476085130364446061519424372607251485708205109) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (533734492517114492802616913235253649048746103923396157599147523476049363453580403460976875811824364749442329510011347402361311876105671300579502660071324173259 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (533734492517114492802616913235253649048746103923396157599147523476049363453580403460976875811824364749442329510011347402361311876105671300579502660071324173259 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G004082F01AtanSeries.hi) = N3.frac (533734492517114492802616913235253649048746103923396157599147523476049363453580403460976875811824364749442329510011347402361311876105671300579502660071324173259) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G004082F01AtanShifted.lo = N3.frac (533734492504330931746378954556115561070484092360313221002075097626119444641370820474507973025337146197741085038846476085130364446061519424372607251485708205109) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3f352a01f260887
  have hBridge17 : q11EdgeS002G004082F01AtanShifted.hi = N3.frac (533734492517114492802616913235253649048746103923396157599147523476049363453580403460976875811824364749442329510011347402361311876105671300579502660071324173259) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3edf58e6e5e460a
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (533734492504330931746378954556115561070484092360313221002075097626119444641370820474507973025337146197741085038846476085130364446061519424372607251485708205109 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (533734492504330931746378954556115561070484092360313221002075097626119444641370820474507973025337146197741085038846476085130364446061519424372607251485708205109 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G004082F01AtanSeries.lo) = q11EdgeS002G004082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (533734492517114492802616913235253649048746103923396157599147523476049363453580403460976875811824364749442329510011347402361311876105671300579502660071324173259 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (533734492517114492802616913235253649048746103923396157599147523476049363453580403460976875811824364749442329510011347402361311876105671300579502660071324173259 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G004082F01AtanSeries.hi) = q11EdgeS002G004082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G004082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9d892bb2426049c3 : q11EdgeS002G004082F01AtanPositive.lo = N3.frac (410935694789771480330735240370556381198182820892086862200037816917235840975456918825299471539971616541222781736833612687920710247493879201073417522780152877107341821723499937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c26429cfe31d56b : q11EdgeS002G004082F01AtanPositive.hi = N3.frac (410935694790015307409106599713603050298665555972685287105030268961439542146204397360949360553767864450488413389521381859135977780184202785827635276395202527474720564220568159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082F01AtanPositive_exact : atanP q11EdgeS002G004082F01AtanMagnitude = q11EdgeS002G004082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G004082F01AtanMagnitude q11EdgeS002G004082F01AtanReduced q11EdgeS002G004082F01AtanShifted q11EdgeS002G004082F01AtanPositive
    q11EdgeS002G004082F01AtanReduced_exact q11EdgeS002G004082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F01AtanMagnitude = N3.frac (782417129759958880261) (29724925930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt7 : (1 : Int) * 29724925930000000000 < (782417129759958880261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 752692203829958880260 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G004082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G004082F01AtanShifted.lo = N3.frac (533734492504330931746378954556115561070484092360313221002075097626119444641370820474507973025337146197741085038846476085130364446061519424372607251485708205109) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3f352a01f260887
  have hBridge24 : q11EdgeS002G004082F01AtanShifted.hi = N3.frac (533734492517114492802616913235253649048746103923396157599147523476049363453580403460976875811824364749442329510011347402361311876105671300579502660071324173259) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3edf58e6e5e460a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (533734492517114492802616913235253649048746103923396157599147523476049363453580403460976875811824364749442329510011347402361311876105671300579502660071324173259 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (410935694789771480330735240370556381198182820892086862200037816917235840975456918825299471539971616541222781736833612687920710247493879201073417522780152877107341821723499937 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082F01AtanShifted.hi) = N3.frac (410935694789771480330735240370556381198182820892086862200037816917235840975456918825299471539971616541222781736833612687920710247493879201073417522780152877107341821723499937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (533734492504330931746378954556115561070484092360313221002075097626119444641370820474507973025337146197741085038846476085130364446061519424372607251485708205109 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (410935694790015307409106599713603050298665555972685287105030268961439542146204397360949360553767864450488413389521381859135977780184202785827635276395202527474720564220568159 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082F01AtanShifted.lo) = N3.frac (410935694790015307409106599713603050298665555972685287105030268961439542146204397360949360553767864450488413389521381859135977780184202785827635276395202527474720564220568159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G004082F01AtanPositive.lo = N3.frac (410935694789771480330735240370556381198182820892086862200037816917235840975456918825299471539971616541222781736833612687920710247493879201073417522780152877107341821723499937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d892bb2426049c3
  have hBridge46 : q11EdgeS002G004082F01AtanPositive.hi = N3.frac (410935694790015307409106599713603050298665555972685287105030268961439542146204397360949360553767864450488413389521381859135977780184202785827635276395202527474720564220568159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c26429cfe31d56b
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (410935694789771480330735240370556381198182820892086862200037816917235840975456918825299471539971616541222781736833612687920710247493879201073417522780152877107341821723499937 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (410935694789771480330735240370556381198182820892086862200037816917235840975456918825299471539971616541222781736833612687920710247493879201073417522780152877107341821723499937 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082F01AtanShifted.hi) = q11EdgeS002G004082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (410935694790015307409106599713603050298665555972685287105030268961439542146204397360949360553767864450488413389521381859135977780184202785827635276395202527474720564220568159 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (410935694790015307409106599713603050298665555972685287105030268961439542146204397360949360553767864450488413389521381859135977780184202785827635276395202527474720564220568159 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082F01AtanShifted.lo) = q11EdgeS002G004082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G004082F01AtanValue_exact : atanI q11EdgeS002G004082F01AtanArgument = q11EdgeS002G004082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G004082F01AtanArgument q11EdgeS002G004082F01AtanMagnitude q11EdgeS002G004082F01AtanPositive q11EdgeS002G004082F01AtanValue
    q11EdgeS002G004082F01AtanMagnitude_exact q11EdgeS002G004082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F01AtanArgument = N3.frac (782417129759958880261) (29724925930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt7 : (0 : Int) * 29724925930000000000 ≤ (782417129759958880261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 782417129759958880261 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G004082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082F01AtanPositive.lo = N3.frac (410935694789771480330735240370556381198182820892086862200037816917235840975456918825299471539971616541222781736833612687920710247493879201073417522780152877107341821723499937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d892bb2426049c3
  have hBridge10 : q11EdgeS002G004082F01AtanPositive.hi = N3.frac (410935694790015307409106599713603050298665555972685287105030268961439542146204397360949360553767864450488413389521381859135977780184202785827635276395202527474720564220568159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c26429cfe31d56b
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1685357195222 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (410935694789771480330735240370556381198182820892086862200037816917235840975456918825299471539971616541222781736833612687920710247493879201073417522780152877107341821723499937 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 172053654064859093798531702128468748496721124522985722768935312338721160879387976291412869998368260432901590895157039135388333503666973741540445539698535883646613522703450112 rfl
  have hInt13 : (410935694789771480330735240370556381198182820892086862200037816917235840975456918825299471539971616541222781736833612687920710247493879201073417522780152877107341821723499937 : Int) * 1099511627776 < ((1685357195222 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 96037036721834925355548534041711622069821859047941283489746250708352197046154869753526950563123290037756028534890130680266559807441039949527160869871358516353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS002G004082F01AtanPositive.lo) = N3.frac (1685357195222) 1099511627776 := root129_rdn_cert (1685357195222 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1685357195224 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (410935694790015307409106599713603050298665555972685287105030268961439542146204397360949360553767864450488413389521381859135977780184202785827635276395202527474720564220568159 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 172053671114124708935520595764902133783530864422007812626283929264084842333875445839324909354768121181802138394159118291394417389832419209314188696624919056898041201645584383 rfl
  have hInt17 : (410935694790015307409106599713603050298665555972685287105030268961439542146204397360949360553767864450488413389521381859135977780184202785827635276395202527474720564220568159 : Int) * 1099511627776 ≤ (1685357195224 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 96037019672569310218559640405278236783012119148919193632397633782988515591667400205614911206723429288855481035888051524260475921275594481753417712944975343101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS002G004082F01AtanPositive.hi) = N3.frac (1685357195224) 1099511627776 := root129_rup_cert (1685357195224 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G004082F01AtanValue.lo = N3.frac (842678597611) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G004082F01AtanValue.hi = N3.frac (210669649403) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1685357195222 : Int) * 549755813888 = (842678597611 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G004082F01AtanPositive.lo) = q11EdgeS002G004082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1685357195224 : Int) * 137438953472 = (210669649403 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G004082F01AtanPositive.hi) = q11EdgeS002G004082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G004082F01 : EV := ⟨⟨((1793958187817 : Rat) / 1099511627776), ((896979093911 : Rat) / 549755813888)⟩, ⟨((747991394215 : Rat) / 549755813888), ((1495982788431 : Rat) / 1099511627776)⟩, ⟨((842678597611 : Rat) / 549755813888), ((210669649403 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G004082F01AtU_exact : edge q11EdgeS002G004082F01U q11EdgeS002G004082Y = q11EdgeS002G004082F01 := by
  refine q11Edge082_exact q11EdgeS002G004082F01U q11EdgeS002G004082Y q11EdgeS002G004082F01LogArgument q11EdgeS002G004082F01AtanArgument q11EdgeS002G004082F01LogValue q11EdgeS002G004082F01AtanValue q11EdgeS002G004082F01
    q11EdgeS002G004082F01LogArgument_exact q11EdgeS002G004082F01AtanArgument_exact q11EdgeS002G004082F01LogValue_exact q11EdgeS002G004082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082F01U = N3.frac (782417129759958880261) (200842443147102445000) := rfl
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
  have hInt18 : (0 : Int) * 200842443147102445000 ≤ (782417129759958880261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 782417129759958880261 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G004082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40168488629420489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40168488629420488 rfl
  have hInt22 : (0 : Int) * 40168488629420489 ≤ (5944985186000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5944985186000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G004082F01LogValue.lo = N3.frac (747991394215) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G004082F01LogValue.hi = N3.frac (1495982788431) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (747991394215 : Int) * (549755813888 : Int) = (747991394215 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F01LogValue.lo) = N3.frac (747991394215) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1495982788431 : Int) * (1099511627776 : Int) = (1495982788431 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F01LogValue.hi) = N3.frac (1495982788431) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G004082F01AtanValue.lo = N3.frac (842678597611) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G004082F01AtanValue.hi = N3.frac (210669649403) (137438953472) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((747991394215 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (198235580327 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F01LogValue.lo) - (1 : Rat)) = N3.frac (198235580327) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110414300795589672759889756160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (782417129759958880261 : Int) * (198235580327 : Int) * (110414300795589672759889756160000 : Int) = (155102913775751110836196440225347 : Int) * 200842443147102445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F01LogValue.lo) - (1 : Rat))) = N3.frac (155102913775751110836196440225347) (110414300795589672759889756160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (172522344993108863687327744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5944985186000000 : Int) * (842678597611 : Int) * (172522344993108863687327744 : Int) = (39138373276223828051921875 : Int) * 40168488629420489 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G004082Y * q11EdgeS002G004082F01AtanValue.lo) = N3.frac (39138373276223828051921875) (172522344993108863687327744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110414300795589672759889756160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (172522344993108863687327744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110414300795589672759889756160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((155102913775751110836196440225347 : Int) * 172522344993108863687327744 + (39138373276223828051921875 : Int) * 110414300795589672759889756160000) * (110414300795589672759889756160000 : Int) = (180151472672534360789426440225347 : Int) * 110414300795589672759889756160000 * 172522344993108863687327744 := rfl
  have hBridge57 : ((q11EdgeS002G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F01AtanValue.lo)) = N3.frac (180151472672534360789426440225347) (110414300795589672759889756160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1495982788431 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (396471160655 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F01LogValue.hi) - (1 : Rat)) = N3.frac (396471160655) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (44165720318235869103955902464000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (782417129759958880261 : Int) * (396471160655 : Int) * (44165720318235869103955902464000 : Int) = (62041165510456927760430567866191 : Int) * 200842443147102445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F01LogValue.hi) - (1 : Rat))) = N3.frac (62041165510456927760430567866191) (44165720318235869103955902464000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (43130586248277215921831936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5944985186000000 : Int) * (210669649403 : Int) * (43130586248277215921831936 : Int) = (9784593319067568312171875 : Int) * 40168488629420489 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G004082Y * q11EdgeS002G004082F01AtanValue.hi) = N3.frac (9784593319067568312171875) (43130586248277215921831936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (44165720318235869103955902464000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (43130586248277215921831936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (44165720318235869103955902464000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((62041165510456927760430567866191 : Int) * 43130586248277215921831936 + (9784593319067568312171875 : Int) * 44165720318235869103955902464000) * (44165720318235869103955902464000 : Int) = (72060589069182117712094567866191 : Int) * 44165720318235869103955902464000 * 43130586248277215921831936 := rfl
  have hBridge77 : ((q11EdgeS002G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F01AtanValue.hi)) = N3.frac (72060589069182117712094567866191) (44165720318235869103955902464000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110414300795589672759889756160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1793958187817 : Int) * 110414300795589672759889756160000 ≤ (180151472672534360789426440225347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84645348622057736088831521718272 rfl
  have hInt80 : (180151472672534360789426440225347 : Int) * 1099511627776 < ((1793958187817 : Int)+1) * 110414300795589672759889756160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25768952173531936671058234441727 rfl
  have hBridge81 : (rdn ((q11EdgeS002G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F01AtanValue.lo))) = N3.frac (1793958187817) 1099511627776 := root129_rdn_cert (1793958187817 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (44165720318235869103955902464000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1793958187822 : Int)-1) * 44165720318235869103955902464000 < (72060589069182117712094567866191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42323765242245390388900675977215 rfl
  have hInt84 : (72060589069182117712094567866191 : Int) * 1099511627776 ≤ (1793958187822 : Int) * 44165720318235869103955902464000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1841955075990478715055226486784 rfl
  have hBridge85 : (rup ((q11EdgeS002G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F01AtanValue.hi))) = N3.frac (1793958187822) 1099511627776 := root129_rup_cert (1793958187822 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G004082F01.g.lo = N3.frac (1793958187817) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1793958187817 : Int) * 1099511627776 = (1793958187817 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F01AtanValue.lo))) = q11EdgeS002G004082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G004082F01.g.hi = N3.frac (896979093911) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1793958187822 : Int) * 549755813888 = (896979093911 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G004082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082F01AtanValue.hi))) = q11EdgeS002G004082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G004082F01.l.lo = N3.frac (747991394215) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (747991394215 : Int) * 549755813888 = (747991394215 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F01LogValue.lo) = q11EdgeS002G004082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G004082F01.l.hi = N3.frac (1495982788431) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1495982788431 : Int) * 1099511627776 = (1495982788431 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082F01LogValue.hi) = q11EdgeS002G004082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G004082F01.a.lo = N3.frac (842678597611) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (842678597611 : Int) * 549755813888 = (842678597611 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G004082F01AtanValue.lo = q11EdgeS002G004082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G004082F01.a.hi = N3.frac (210669649403) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (210669649403 : Int) * 137438953472 = (210669649403 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G004082F01AtanValue.hi = q11EdgeS002G004082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G004082F01_exact : edge (q11EdgeS002G004082X + frequencyEdge 1) q11EdgeS002G004082Y = q11EdgeS002G004082F01 := by
  rw [q11EdgeS002G004082F01U_exact]
  exact q11EdgeS002G004082F01AtU_exact

end Li2Lean.P0.Q11Data
end
