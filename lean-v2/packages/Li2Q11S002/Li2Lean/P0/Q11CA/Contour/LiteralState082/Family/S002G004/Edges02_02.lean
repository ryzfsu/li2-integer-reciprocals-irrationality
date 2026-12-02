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
def q11EdgeS002G004082P02U : Rat := ((380732243465753990261 : Rat) / 200842443147102445000)
def q11EdgeS002G004082P02LogArgument : Rat := ((145840612436010158378368150290043682848121 : Rat) / 40337686969297077871785399324978025000000)
def q11EdgeS002G004082P02AtanArgument : Rat := ((380732243465753990261 : Rat) / 29724925930000000000)
theorem q11EdgeS002G004082P02U_exact : q11EdgeS002G004082X - pinnedEdge 2 = q11EdgeS002G004082P02U := by
  have hBridge1 : q11EdgeS002G004082X = N3.frac (481153465039305212761) (200842443147102445000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481153465039305212761 : Int) * 32 - (16 : Int) * 200842443147102445000) * (200842443147102445000 : Int) = (380732243465753990261 : Int) * 200842443147102445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G004082X - pinnedEdge 2) = N3.frac (380732243465753990261) (200842443147102445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G004082P02U = N3.frac (380732243465753990261) (200842443147102445000) := rfl
  have hInt9 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (380732243465753990261 : Int) * 200842443147102445000 = (380732243465753990261 : Int) * 200842443147102445000 := rfl
  have hBridge12 : (q11EdgeS002G004082X - pinnedEdge 2) = q11EdgeS002G004082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G004082P02LogArgument_exact : q11EdgeS002G004082P02U ^ 2 + q11EdgeS002G004082Y ^ 2 = q11EdgeS002G004082P02LogArgument := by
  have hBridge1 : q11EdgeS002G004082P02U = N3.frac (380732243465753990261) (200842443147102445000) := rfl
  have hInt2 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (380732243465753990261 : Int) * (380732243465753990261 : Int) * (40337686969297077871785399324978025000000 : Int) = (144957041214466172013468150290043682848121 : Int) * 200842443147102445000 * 200842443147102445000 := rfl
  have hBridge6 : (q11EdgeS002G004082P02U * q11EdgeS002G004082P02U) = N3.frac (144957041214466172013468150290043682848121) (40337686969297077871785399324978025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P02U ^ 2) = (q11EdgeS002G004082P02U * q11EdgeS002G004082P02U) := pow_two q11EdgeS002G004082P02U
  have hBridge8 : (q11EdgeS002G004082P02U ^ 2) = N3.frac (144957041214466172013468150290043682848121) (40337686969297077871785399324978025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((144957041214466172013468150290043682848121 : Int) * 1613507478771883114871415972999121 + (35342848861759454596000000000000 : Int) * 40337686969297077871785399324978025000000) * (40337686969297077871785399324978025000000 : Int) = (145840612436010158378368150290043682848121 : Int) * 40337686969297077871785399324978025000000 * 1613507478771883114871415972999121 := rfl
  have hBridge21 : ((q11EdgeS002G004082P02U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = N3.frac (145840612436010158378368150290043682848121) (40337686969297077871785399324978025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G004082P02LogArgument = N3.frac (145840612436010158378368150290043682848121) (40337686969297077871785399324978025000000) := rfl
  have hInt23 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145840612436010158378368150290043682848121 : Int) * 40337686969297077871785399324978025000000 = (145840612436010158378368150290043682848121 : Int) * 40337686969297077871785399324978025000000 := rfl
  have hBridge26 : ((q11EdgeS002G004082P02U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = q11EdgeS002G004082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G004082P02AtanArgument_exact : q11EdgeS002G004082P02U / q11EdgeS002G004082Y = q11EdgeS002G004082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G004082P02U = N3.frac (380732243465753990261) (200842443147102445000) := rfl
  have hBridge2 : q11EdgeS002G004082Y = N3.frac (5944985186000000) (40168488629420489) := rfl
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5944985186000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (380732243465753990261 : Int) * 40168488629420489 * (29724925930000000000 : Int) = (380732243465753990261 : Int) * 200842443147102445000 * (5944985186000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G004082P02U / q11EdgeS002G004082Y) = N3.frac (380732243465753990261) (29724925930000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G004082P02AtanArgument = N3.frac (380732243465753990261) (29724925930000000000) := rfl
  have hInt10 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (380732243465753990261 : Int) * 29724925930000000000 = (380732243465753990261 : Int) * 29724925930000000000 := rfl
  have hBridge13 : (q11EdgeS002G004082P02U / q11EdgeS002G004082Y) = q11EdgeS002G004082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G004082P02LogK : Int := 2
def q11EdgeS002G004082P02LogDown : Rat := ((993819063655 : Rat) / 1099511627776)
def q11EdgeS002G004082P02LogUp : Rat := ((124227382957 : Rat) / 137438953472)
def q11EdgeS002G004082P02LogY : Rat := ((-105692564121 : Rat) / 2093330691431)
theorem q11EdgeS002G004082P02LogK_exact : logRed q11EdgeS002G004082P02LogArgument = q11EdgeS002G004082P02LogK := by
  have hBridge1 : q11EdgeS002G004082P02LogArgument = N3.frac (145840612436010158378368150290043682848121) (40337686969297077871785399324978025000000) := rfl
  have hInt2 : (40337686969297077871785399324978025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5923479157732224652345300056443508518281 : Int) * 145840612436010158378368150290043682848121 + (-21416295603988203818860271777180433959707 : Int) * 40337686969297077871785399324978025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G004082P02LogArgument.num = (145840612436010158378368150290043682848121 : Int) ∧ q11EdgeS002G004082P02LogArgument.den = (40337686969297077871785399324978025000000 : Nat) := N3.canonical hInt2 (5923479157732224652345300056443508518281) (-21416295603988203818860271777180433959707) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 145840612436010158378368150290043682848121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145840612436010158378368150290043682848121 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145840612436010158378368150290043682848121 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40337686969297077871785399324978025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40337686969297077871785399324978025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40337686969297077871785399324978025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (161350747877188311487141597299912100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145840612436010158378368150290043682848121 : Int) * 1 * (161350747877188311487141597299912100000000 : Int) = (145840612436010158378368150290043682848121 : Int) * 40337686969297077871785399324978025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G004082P02LogArgument / pow2z (2 : Int)) = N3.frac (145840612436010158378368150290043682848121) (161350747877188311487141597299912100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (161350747877188311487141597299912100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161350747877188311487141597299912099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (145840612436010158378368150290043682848121 : Int) * 3 ≤ (4 : Int) * 161350747877188311487141597299912100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207881154200722770813461938329517351455637 rfl
  have hBridge42 : (q11EdgeS002G004082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (161350747877188311487141597299912100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161350747877188311487141597299912099999999 rfl
  have hInt45 : (2 : Int) * 161350747877188311487141597299912100000000 ≤ (145840612436010158378368150290043682848121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114820341553653852160821256270306848544363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G004082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G004082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G004082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145840612436010158378368150290043682848121 : Int) - (Nat.log2 40337686969297077871785399324978025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G004082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G004082P02LogDown_exact : rdn (q11EdgeS002G004082P02LogArgument / pow2z q11EdgeS002G004082P02LogK) = q11EdgeS002G004082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G004082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G004082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P02LogArgument = N3.frac (145840612436010158378368150290043682848121) (40337686969297077871785399324978025000000) := rfl
  have hInt10 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (161350747877188311487141597299912100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145840612436010158378368150290043682848121 : Int) * 1 * (161350747877188311487141597299912100000000 : Int) = (145840612436010158378368150290043682848121 : Int) * 40337686969297077871785399324978025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P02LogArgument / pow2z q11EdgeS002G004082P02LogK) = N3.frac (145840612436010158378368150290043682848121) (161350747877188311487141597299912100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (161350747877188311487141597299912100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (993819063655 : Int) * 161350747877188311487141597299912100000000 ≤ (145840612436010158378368150290043682848121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25011221209586631000416818678686993008896 rfl
  have hInt18 : (145840612436010158378368150290043682848121 : Int) * 1099511627776 < ((993819063655 : Int)+1) * 161350747877188311487141597299912100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136339526667601680486724778621225106991103 rfl
  have hBridge19 : (rdn (q11EdgeS002G004082P02LogArgument / pow2z q11EdgeS002G004082P02LogK)) = N3.frac (993819063655) 1099511627776 := root129_rdn_cert (993819063655 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082P02LogDown = N3.frac (993819063655) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (993819063655 : Int) * 1099511627776 = (993819063655 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G004082P02LogArgument / pow2z q11EdgeS002G004082P02LogK)) = q11EdgeS002G004082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082P02LogUp_exact : rup (q11EdgeS002G004082P02LogArgument / pow2z q11EdgeS002G004082P02LogK) = q11EdgeS002G004082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G004082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G004082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P02LogArgument = N3.frac (145840612436010158378368150290043682848121) (40337686969297077871785399324978025000000) := rfl
  have hInt10 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (161350747877188311487141597299912100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145840612436010158378368150290043682848121 : Int) * 1 * (161350747877188311487141597299912100000000 : Int) = (145840612436010158378368150290043682848121 : Int) * 40337686969297077871785399324978025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P02LogArgument / pow2z q11EdgeS002G004082P02LogK) = N3.frac (145840612436010158378368150290043682848121) (161350747877188311487141597299912100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (161350747877188311487141597299912100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((993819063656 : Int)-1) * 161350747877188311487141597299912100000000 < (145840612436010158378368150290043682848121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25011221209586631000416818678686993008895 rfl
  have hInt18 : (145840612436010158378368150290043682848121 : Int) * 1099511627776 ≤ (993819063656 : Int) * 161350747877188311487141597299912100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136339526667601680486724778621225106991104 rfl
  have hBridge19 : (rup (q11EdgeS002G004082P02LogArgument / pow2z q11EdgeS002G004082P02LogK)) = N3.frac (993819063656) 1099511627776 := root129_rup_cert (993819063656 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082P02LogUp = N3.frac (124227382957) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (993819063656 : Int) * 137438953472 = (124227382957 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G004082P02LogArgument / pow2z q11EdgeS002G004082P02LogK)) = q11EdgeS002G004082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082P02LogY_exact : logCoordinate q11EdgeS002G004082P02LogDown = q11EdgeS002G004082P02LogY := by
  have hBridge1 : q11EdgeS002G004082P02LogDown = N3.frac (993819063655) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((993819063655 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-105692564121 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G004082P02LogDown - (1 : Rat)) = N3.frac (-105692564121) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((993819063655 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2093330691431 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G004082P02LogDown + (1 : Rat)) = N3.frac (2093330691431) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-105692564121 : Int) * 1099511627776 * (2093330691431 : Int) = (-105692564121 : Int) * 1099511627776 * (2093330691431 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G004082P02LogDown - (1 : Rat)) / (q11EdgeS002G004082P02LogDown + (1 : Rat))) = N3.frac (-105692564121) (2093330691431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G004082P02LogDown = ((q11EdgeS002G004082P02LogDown - (1 : Rat)) / (q11EdgeS002G004082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G004082P02LogDown = N3.frac (-105692564121) (2093330691431) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G004082P02LogY = N3.frac (-105692564121) (2093330691431) := rfl
  have hInt23 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-105692564121 : Int) * 2093330691431 = (-105692564121 : Int) * 2093330691431 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G004082P02LogDown = q11EdgeS002G004082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G004082P02LogH0 : Rat := ((88942749211810372155332916715765542153345699757135333061178856703807229489963816915795305941731601630168567037990631506920276 : Rat) / 88867118531114707401714670553920125080139813396515941352255550222182205775684601912341176905814006021339368618300788536114055)
def q11EdgeS002G004082P02LogH1 : Rat := ((20310957420259314144619747768872395942060881322502041739539443546323569233538399332297926569113901143 : Rat) / 60839645034613827697006913339012407892345418677823967984044354124287799741233333624710515039588305765)
def q11EdgeS002G004082P02LogH2 : Rat := ((927281050891549521829396708626448620044204512681058478459227551010337911456 : Rat) / 4627961474164162649124289393818938859389340954488792130644532757399320164455)
def q11EdgeS002G004082P02LogH3 : Rat := ((30234865962072361872827033523405764966506857126193 : Rat) / 211224382333219619030778105456260413249590783004331)
def q11EdgeS002G004082P02LogH4 : Rat := ((48302905483551119173629140 : Rat) / 433821304985011865145948339)
def q11EdgeS002G004082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082P02LogP1 : Rat := ((11170918110471696502641 : Rat) / 4382033383686988536827761)
def q11EdgeS002G004082P02LogP2 : Rat := ((124789411430864538107774517047623750919974881 : Rat) / 19202216575747238093707100496023673931780980273121)
def q11EdgeS002G004082P02LogP3 : Rat := ((1394012296148148410643491114472270999241263515056593167635270160721 : Rat) / 84144754075712048165896170796707979261624380990705311466264231952714912081)
def q11EdgeS002G004082P02LogP4 : Rat := ((15572397205261585048156723205190732657239156470342828655865174555502762324401281670964161 : Rat) / 368725121421901986042466141448560047832396476835296775660874873480532119643838385604306151755080641)
def q11EdgeS002G004082P02LogP5 : Rat := ((173957973963715473001217533641886105344460472027440517258212914475623725594539607055219351734307441262152849201 : Rat) / 1615765791474812861849357646434911365093451152663926206404646367676040105012447307497112307378436473115261247605468882474801)
def q11EdgeS002G004082P02LogP6 : Rat := ((1943270281812233028161715723458371119303526710788318194445949895124985263881604367375460637365736281081320578625168963916485171239841 : Rat) / 7080339638462059341243283199936935569887615378419074193350932173596305921678566727954486377952257243510468045075732093544657977025853123507559750561)
theorem q11EdgeS002G004082P02LogH6_exact : hsum (q11EdgeS002G004082P02LogY ^ 2) 6 0 = q11EdgeS002G004082P02LogH6 := by
  have hBridge1 : q11EdgeS002G004082P02LogY = N3.frac (-105692564121) (2093330691431) := rfl
  have hInt2 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105692564121 : Int) * (-105692564121 : Int) * (4382033383686988536827761 : Int) = (11170918110471696502641 : Int) * 2093330691431 * 2093330691431 := rfl
  have hBridge6 : (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogY) = N3.frac (11170918110471696502641) (4382033383686988536827761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P02LogY ^ 2) = (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogY) := pow_two q11EdgeS002G004082P02LogY
  have hBridge8 : (q11EdgeS002G004082P02LogY ^ 2) = N3.frac (11170918110471696502641) (4382033383686988536827761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G004082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G004082P02LogH5_exact : hsum (q11EdgeS002G004082P02LogY ^ 2) 5 1 = q11EdgeS002G004082P02LogH5 := by
  have hBridge1 : q11EdgeS002G004082P02LogY = N3.frac (-105692564121) (2093330691431) := rfl
  have hInt2 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105692564121 : Int) * (-105692564121 : Int) * (4382033383686988536827761 : Int) = (11170918110471696502641 : Int) * 2093330691431 * 2093330691431 := rfl
  have hBridge6 : (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogY) = N3.frac (11170918110471696502641) (4382033383686988536827761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P02LogY ^ 2) = (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogY) := pow_two q11EdgeS002G004082P02LogY
  have hBridge8 : (q11EdgeS002G004082P02LogY ^ 2) = N3.frac (11170918110471696502641) (4382033383686988536827761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11170918110471696502641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4382033383686988536827761 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G004082P02LogY ^ 2) * q11EdgeS002G004082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082P02LogY ^ 2) * q11EdgeS002G004082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082P02LogY ^ 2) * q11EdgeS002G004082P02LogH6)) = q11EdgeS002G004082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P02LogY ^ 2) 5 0 q11EdgeS002G004082P02LogH6 q11EdgeS002G004082P02LogH5 q11EdgeS002G004082P02LogH6_exact hBridge32
theorem q11EdgeS002G004082P02LogH4_exact : hsum (q11EdgeS002G004082P02LogY ^ 2) 4 2 = q11EdgeS002G004082P02LogH4 := by
  have hBridge1 : q11EdgeS002G004082P02LogY = N3.frac (-105692564121) (2093330691431) := rfl
  have hInt2 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105692564121 : Int) * (-105692564121 : Int) * (4382033383686988536827761 : Int) = (11170918110471696502641 : Int) * 2093330691431 * 2093330691431 := rfl
  have hBridge6 : (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogY) = N3.frac (11170918110471696502641) (4382033383686988536827761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P02LogY ^ 2) = (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogY) := pow_two q11EdgeS002G004082P02LogY
  have hBridge8 : (q11EdgeS002G004082P02LogY ^ 2) = N3.frac (11170918110471696502641) (4382033383686988536827761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P02LogH4 = N3.frac (48302905483551119173629140) (433821304985011865145948339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48202367220556873905105371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11170918110471696502641 : Int) * (1 : Int) * (48202367220556873905105371 : Int) = (11170918110471696502641 : Int) * 4382033383686988536827761 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G004082P02LogY ^ 2) * q11EdgeS002G004082P02LogH5) = N3.frac (11170918110471696502641) (48202367220556873905105371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48202367220556873905105371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (433821304985011865145948339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48202367220556873905105371 + (11170918110471696502641 : Int) * 9) * (433821304985011865145948339 : Int) = (48302905483551119173629140 : Int) * 9 * 48202367220556873905105371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082P02LogY ^ 2) * q11EdgeS002G004082P02LogH5)) = N3.frac (48302905483551119173629140) (433821304985011865145948339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (433821304985011865145948339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (433821304985011865145948339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48302905483551119173629140 : Int) * 433821304985011865145948339 = (48302905483551119173629140 : Int) * 433821304985011865145948339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082P02LogY ^ 2) * q11EdgeS002G004082P02LogH5)) = q11EdgeS002G004082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P02LogY ^ 2) 4 1 q11EdgeS002G004082P02LogH5 q11EdgeS002G004082P02LogH4 q11EdgeS002G004082P02LogH5_exact hBridge32
theorem q11EdgeS002G004082P02LogH3_exact : hsum (q11EdgeS002G004082P02LogY ^ 2) 3 3 = q11EdgeS002G004082P02LogH3 := by
  have hBridge1 : q11EdgeS002G004082P02LogY = N3.frac (-105692564121) (2093330691431) := rfl
  have hInt2 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105692564121 : Int) * (-105692564121 : Int) * (4382033383686988536827761 : Int) = (11170918110471696502641 : Int) * 2093330691431 * 2093330691431 := rfl
  have hBridge6 : (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogY) = N3.frac (11170918110471696502641) (4382033383686988536827761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P02LogY ^ 2) = (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogY) := pow_two q11EdgeS002G004082P02LogY
  have hBridge8 : (q11EdgeS002G004082P02LogY ^ 2) = N3.frac (11170918110471696502641) (4382033383686988536827761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P02LogH3 = N3.frac (30234865962072361872827033523405764966506857126193) (211224382333219619030778105456260413249590783004331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P02LogH4 = N3.frac (48302905483551119173629140) (433821304985011865145948339) := rfl
  have hInt19 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (433821304985011865145948339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211224382333219619030778105456260413249590783004331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11170918110471696502641 : Int) * (48302905483551119173629140 : Int) * (211224382333219619030778105456260413249590783004331 : Int) = (59954200183844868430161315368563073708173839860 : Int) * 4382033383686988536827761 * 433821304985011865145948339 := rfl
  have hBridge23 : ((q11EdgeS002G004082P02LogY ^ 2) * q11EdgeS002G004082P02LogH4) = N3.frac (59954200183844868430161315368563073708173839860) (211224382333219619030778105456260413249590783004331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211224382333219619030778105456260413249590783004331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (211224382333219619030778105456260413249590783004331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 211224382333219619030778105456260413249590783004331 + (59954200183844868430161315368563073708173839860 : Int) * 7) * (211224382333219619030778105456260413249590783004331 : Int) = (30234865962072361872827033523405764966506857126193 : Int) * 7 * 211224382333219619030778105456260413249590783004331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082P02LogY ^ 2) * q11EdgeS002G004082P02LogH4)) = N3.frac (30234865962072361872827033523405764966506857126193) (211224382333219619030778105456260413249590783004331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (211224382333219619030778105456260413249590783004331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (211224382333219619030778105456260413249590783004331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30234865962072361872827033523405764966506857126193 : Int) * 211224382333219619030778105456260413249590783004331 = (30234865962072361872827033523405764966506857126193 : Int) * 211224382333219619030778105456260413249590783004331 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082P02LogY ^ 2) * q11EdgeS002G004082P02LogH4)) = q11EdgeS002G004082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P02LogY ^ 2) 3 2 q11EdgeS002G004082P02LogH4 q11EdgeS002G004082P02LogH3 q11EdgeS002G004082P02LogH4_exact hBridge32
theorem q11EdgeS002G004082P02LogH2_exact : hsum (q11EdgeS002G004082P02LogY ^ 2) 2 4 = q11EdgeS002G004082P02LogH2 := by
  have hBridge1 : q11EdgeS002G004082P02LogY = N3.frac (-105692564121) (2093330691431) := rfl
  have hInt2 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105692564121 : Int) * (-105692564121 : Int) * (4382033383686988536827761 : Int) = (11170918110471696502641 : Int) * 2093330691431 * 2093330691431 := rfl
  have hBridge6 : (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogY) = N3.frac (11170918110471696502641) (4382033383686988536827761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P02LogY ^ 2) = (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogY) := pow_two q11EdgeS002G004082P02LogY
  have hBridge8 : (q11EdgeS002G004082P02LogY ^ 2) = N3.frac (11170918110471696502641) (4382033383686988536827761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P02LogH2 = N3.frac (927281050891549521829396708626448620044204512681058478459227551010337911456) (4627961474164162649124289393818938859389340954488792130644532757399320164455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P02LogH3 = N3.frac (30234865962072361872827033523405764966506857126193) (211224382333219619030778105456260413249590783004331) := rfl
  have hInt19 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (211224382333219619030778105456260413249590783004331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (925592294832832529824857878763787771877868190897758426128906551479864032891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11170918110471696502641 : Int) * (30234865962072361872827033523405764966506857126193 : Int) * (925592294832832529824857878763787771877868190897758426128906551479864032891 : Int) = (337751211743398400907765972532169633267264356660010466064199906094775713 : Int) * 4382033383686988536827761 * 211224382333219619030778105456260413249590783004331 := rfl
  have hBridge23 : ((q11EdgeS002G004082P02LogY ^ 2) * q11EdgeS002G004082P02LogH3) = N3.frac (337751211743398400907765972532169633267264356660010466064199906094775713) (925592294832832529824857878763787771877868190897758426128906551479864032891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (925592294832832529824857878763787771877868190897758426128906551479864032891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4627961474164162649124289393818938859389340954488792130644532757399320164455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 925592294832832529824857878763787771877868190897758426128906551479864032891 + (337751211743398400907765972532169633267264356660010466064199906094775713 : Int) * 5) * (4627961474164162649124289393818938859389340954488792130644532757399320164455 : Int) = (927281050891549521829396708626448620044204512681058478459227551010337911456 : Int) * 5 * 925592294832832529824857878763787771877868190897758426128906551479864032891 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082P02LogY ^ 2) * q11EdgeS002G004082P02LogH3)) = N3.frac (927281050891549521829396708626448620044204512681058478459227551010337911456) (4627961474164162649124289393818938859389340954488792130644532757399320164455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4627961474164162649124289393818938859389340954488792130644532757399320164455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4627961474164162649124289393818938859389340954488792130644532757399320164455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (927281050891549521829396708626448620044204512681058478459227551010337911456 : Int) * 4627961474164162649124289393818938859389340954488792130644532757399320164455 = (927281050891549521829396708626448620044204512681058478459227551010337911456 : Int) * 4627961474164162649124289393818938859389340954488792130644532757399320164455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082P02LogY ^ 2) * q11EdgeS002G004082P02LogH3)) = q11EdgeS002G004082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P02LogY ^ 2) 2 3 q11EdgeS002G004082P02LogH3 q11EdgeS002G004082P02LogH2 q11EdgeS002G004082P02LogH3_exact hBridge32
theorem q11EdgeS002G004082P02LogH1_exact : hsum (q11EdgeS002G004082P02LogY ^ 2) 1 5 = q11EdgeS002G004082P02LogH1 := by
  have hBridge1 : q11EdgeS002G004082P02LogY = N3.frac (-105692564121) (2093330691431) := rfl
  have hInt2 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105692564121 : Int) * (-105692564121 : Int) * (4382033383686988536827761 : Int) = (11170918110471696502641 : Int) * 2093330691431 * 2093330691431 := rfl
  have hBridge6 : (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogY) = N3.frac (11170918110471696502641) (4382033383686988536827761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P02LogY ^ 2) = (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogY) := pow_two q11EdgeS002G004082P02LogY
  have hBridge8 : (q11EdgeS002G004082P02LogY ^ 2) = N3.frac (11170918110471696502641) (4382033383686988536827761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P02LogH1 = N3.frac (20310957420259314144619747768872395942060881322502041739539443546323569233538399332297926569113901143) (60839645034613827697006913339012407892345418677823967984044354124287799741233333624710515039588305765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P02LogH2 = N3.frac (927281050891549521829396708626448620044204512681058478459227551010337911456) (4627961474164162649124289393818938859389340954488792130644532757399320164455) := rfl
  have hInt19 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4627961474164162649124289393818938859389340954488792130644532757399320164455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20279881678204609232335637779670802630781806225941322661348118041429266580411111208236838346529435255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11170918110471696502641 : Int) * (927281050891549521829396708626448620044204512681058478459227551010337911456 : Int) * (20279881678204609232335637779670802630781806225941322661348118041429266580411111208236838346529435255 : Int) = (10358580684901637428036663067197770426358365520239692730441834964767551042429374687029407528155296 : Int) * 4382033383686988536827761 * 4627961474164162649124289393818938859389340954488792130644532757399320164455 := rfl
  have hBridge23 : ((q11EdgeS002G004082P02LogY ^ 2) * q11EdgeS002G004082P02LogH2) = N3.frac (10358580684901637428036663067197770426358365520239692730441834964767551042429374687029407528155296) (20279881678204609232335637779670802630781806225941322661348118041429266580411111208236838346529435255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20279881678204609232335637779670802630781806225941322661348118041429266580411111208236838346529435255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (60839645034613827697006913339012407892345418677823967984044354124287799741233333624710515039588305765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20279881678204609232335637779670802630781806225941322661348118041429266580411111208236838346529435255 + (10358580684901637428036663067197770426358365520239692730441834964767551042429374687029407528155296 : Int) * 3) * (60839645034613827697006913339012407892345418677823967984044354124287799741233333624710515039588305765 : Int) = (20310957420259314144619747768872395942060881322502041739539443546323569233538399332297926569113901143 : Int) * 3 * 20279881678204609232335637779670802630781806225941322661348118041429266580411111208236838346529435255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082P02LogY ^ 2) * q11EdgeS002G004082P02LogH2)) = N3.frac (20310957420259314144619747768872395942060881322502041739539443546323569233538399332297926569113901143) (60839645034613827697006913339012407892345418677823967984044354124287799741233333624710515039588305765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (60839645034613827697006913339012407892345418677823967984044354124287799741233333624710515039588305765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60839645034613827697006913339012407892345418677823967984044354124287799741233333624710515039588305765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20310957420259314144619747768872395942060881322502041739539443546323569233538399332297926569113901143 : Int) * 60839645034613827697006913339012407892345418677823967984044354124287799741233333624710515039588305765 = (20310957420259314144619747768872395942060881322502041739539443546323569233538399332297926569113901143 : Int) * 60839645034613827697006913339012407892345418677823967984044354124287799741233333624710515039588305765 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082P02LogY ^ 2) * q11EdgeS002G004082P02LogH2)) = q11EdgeS002G004082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P02LogY ^ 2) 1 4 q11EdgeS002G004082P02LogH2 q11EdgeS002G004082P02LogH1 q11EdgeS002G004082P02LogH2_exact hBridge32
theorem q11EdgeS002G004082P02LogH0_exact : hsum (q11EdgeS002G004082P02LogY ^ 2) 0 6 = q11EdgeS002G004082P02LogH0 := by
  have hBridge1 : q11EdgeS002G004082P02LogY = N3.frac (-105692564121) (2093330691431) := rfl
  have hInt2 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105692564121 : Int) * (-105692564121 : Int) * (4382033383686988536827761 : Int) = (11170918110471696502641 : Int) * 2093330691431 * 2093330691431 := rfl
  have hBridge6 : (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogY) = N3.frac (11170918110471696502641) (4382033383686988536827761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P02LogY ^ 2) = (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogY) := pow_two q11EdgeS002G004082P02LogY
  have hBridge8 : (q11EdgeS002G004082P02LogY ^ 2) = N3.frac (11170918110471696502641) (4382033383686988536827761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P02LogH0 = N3.frac (88942749211810372155332916715765542153345699757135333061178856703807229489963816915795305941731601630168567037990631506920276) (88867118531114707401714670553920125080139813396515941352255550222182205775684601912341176905814006021339368618300788536114055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P02LogH1 = N3.frac (20310957420259314144619747768872395942060881322502041739539443546323569233538399332297926569113901143) (60839645034613827697006913339012407892345418677823967984044354124287799741233333624710515039588305765) := rfl
  have hInt19 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60839645034613827697006913339012407892345418677823967984044354124287799741233333624710515039588305765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88867118531114707401714670553920125080139813396515941352255550222182205775684601912341176905814006021339368618300788536114055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11170918110471696502641 : Int) * (20310957420259314144619747768872395942060881322502041739539443546323569233538399332297926569113901143 : Int) * (88867118531114707401714670553920125080139813396515941352255550222182205775684601912341176905814006021339368618300788536114055 : Int) = (75630680695664753618246161845417073205886360619391708923306481625023714279215003454129035917595608829198419689842970806221 : Int) * 4382033383686988536827761 * 60839645034613827697006913339012407892345418677823967984044354124287799741233333624710515039588305765 := rfl
  have hBridge23 : ((q11EdgeS002G004082P02LogY ^ 2) * q11EdgeS002G004082P02LogH1) = N3.frac (75630680695664753618246161845417073205886360619391708923306481625023714279215003454129035917595608829198419689842970806221) (88867118531114707401714670553920125080139813396515941352255550222182205775684601912341176905814006021339368618300788536114055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88867118531114707401714670553920125080139813396515941352255550222182205775684601912341176905814006021339368618300788536114055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88867118531114707401714670553920125080139813396515941352255550222182205775684601912341176905814006021339368618300788536114055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 88867118531114707401714670553920125080139813396515941352255550222182205775684601912341176905814006021339368618300788536114055 + (75630680695664753618246161845417073205886360619391708923306481625023714279215003454129035917595608829198419689842970806221 : Int) * 1) * (88867118531114707401714670553920125080139813396515941352255550222182205775684601912341176905814006021339368618300788536114055 : Int) = (88942749211810372155332916715765542153345699757135333061178856703807229489963816915795305941731601630168567037990631506920276 : Int) * 1 * 88867118531114707401714670553920125080139813396515941352255550222182205775684601912341176905814006021339368618300788536114055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082P02LogY ^ 2) * q11EdgeS002G004082P02LogH1)) = N3.frac (88942749211810372155332916715765542153345699757135333061178856703807229489963816915795305941731601630168567037990631506920276) (88867118531114707401714670553920125080139813396515941352255550222182205775684601912341176905814006021339368618300788536114055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88867118531114707401714670553920125080139813396515941352255550222182205775684601912341176905814006021339368618300788536114055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88867118531114707401714670553920125080139813396515941352255550222182205775684601912341176905814006021339368618300788536114055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88942749211810372155332916715765542153345699757135333061178856703807229489963816915795305941731601630168567037990631506920276 : Int) * 88867118531114707401714670553920125080139813396515941352255550222182205775684601912341176905814006021339368618300788536114055 = (88942749211810372155332916715765542153345699757135333061178856703807229489963816915795305941731601630168567037990631506920276 : Int) * 88867118531114707401714670553920125080139813396515941352255550222182205775684601912341176905814006021339368618300788536114055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082P02LogY ^ 2) * q11EdgeS002G004082P02LogH1)) = q11EdgeS002G004082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P02LogY ^ 2) 0 5 q11EdgeS002G004082P02LogH1 q11EdgeS002G004082P02LogH0 q11EdgeS002G004082P02LogH1_exact hBridge32
theorem q11EdgeS002G004082P02LogP0_exact : (q11EdgeS002G004082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G004082P02LogP0 := by
  have hBridge1 : q11EdgeS002G004082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G004082P02LogP1_exact : (q11EdgeS002G004082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G004082P02LogP1 := by
  have hBridge1 : q11EdgeS002G004082P02LogP1 = N3.frac (11170918110471696502641) (4382033383686988536827761) := rfl
  have hBridge2 : q11EdgeS002G004082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082P02LogY = N3.frac (-105692564121) (2093330691431) := rfl
  have hInt4 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105692564121 : Int) * (-105692564121 : Int) * (4382033383686988536827761 : Int) = (11170918110471696502641 : Int) * 2093330691431 * 2093330691431 := rfl
  have hBridge8 : (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogY) = N3.frac (11170918110471696502641) (4382033383686988536827761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P02LogY ^ 2) = (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogY) := pow_two q11EdgeS002G004082P02LogY
  have hBridge10 : (q11EdgeS002G004082P02LogY ^ 2) = N3.frac (11170918110471696502641) (4382033383686988536827761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11170918110471696502641 : Int) * (4382033383686988536827761 : Int) = (11170918110471696502641 : Int) * 1 * 4382033383686988536827761 := rfl
  have hBridge15 : (q11EdgeS002G004082P02LogP0 * (q11EdgeS002G004082P02LogY ^ 2)) = N3.frac (11170918110471696502641) (4382033383686988536827761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11170918110471696502641 : Int) * 4382033383686988536827761 = (11170918110471696502641 : Int) * 4382033383686988536827761 := rfl
  have hBridge19 : (q11EdgeS002G004082P02LogP0 * (q11EdgeS002G004082P02LogY ^ 2)) = q11EdgeS002G004082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P02LogY ^ 2) 0 q11EdgeS002G004082P02LogP0 q11EdgeS002G004082P02LogP1 q11EdgeS002G004082P02LogP0_exact hBridge19
theorem q11EdgeS002G004082P02LogP2_exact : (q11EdgeS002G004082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G004082P02LogP2 := by
  have hBridge1 : q11EdgeS002G004082P02LogP2 = N3.frac (124789411430864538107774517047623750919974881) (19202216575747238093707100496023673931780980273121) := rfl
  have hBridge2 : q11EdgeS002G004082P02LogP1 = N3.frac (11170918110471696502641) (4382033383686988536827761) := rfl
  have hBridge3 : q11EdgeS002G004082P02LogY = N3.frac (-105692564121) (2093330691431) := rfl
  have hInt4 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105692564121 : Int) * (-105692564121 : Int) * (4382033383686988536827761 : Int) = (11170918110471696502641 : Int) * 2093330691431 * 2093330691431 := rfl
  have hBridge8 : (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogY) = N3.frac (11170918110471696502641) (4382033383686988536827761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P02LogY ^ 2) = (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogY) := pow_two q11EdgeS002G004082P02LogY
  have hBridge10 : (q11EdgeS002G004082P02LogY ^ 2) = N3.frac (11170918110471696502641) (4382033383686988536827761) := hBridge9.trans hBridge8
  have hInt11 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19202216575747238093707100496023673931780980273121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11170918110471696502641 : Int) * (11170918110471696502641 : Int) * (19202216575747238093707100496023673931780980273121 : Int) = (124789411430864538107774517047623750919974881 : Int) * 4382033383686988536827761 * 4382033383686988536827761 := rfl
  have hBridge15 : (q11EdgeS002G004082P02LogP1 * (q11EdgeS002G004082P02LogY ^ 2)) = N3.frac (124789411430864538107774517047623750919974881) (19202216575747238093707100496023673931780980273121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19202216575747238093707100496023673931780980273121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19202216575747238093707100496023673931780980273121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124789411430864538107774517047623750919974881 : Int) * 19202216575747238093707100496023673931780980273121 = (124789411430864538107774517047623750919974881 : Int) * 19202216575747238093707100496023673931780980273121 := rfl
  have hBridge19 : (q11EdgeS002G004082P02LogP1 * (q11EdgeS002G004082P02LogY ^ 2)) = q11EdgeS002G004082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P02LogY ^ 2) 1 q11EdgeS002G004082P02LogP1 q11EdgeS002G004082P02LogP2 q11EdgeS002G004082P02LogP1_exact hBridge19
theorem q11EdgeS002G004082P02LogP3_exact : (q11EdgeS002G004082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G004082P02LogP3 := by
  have hBridge1 : q11EdgeS002G004082P02LogP3 = N3.frac (1394012296148148410643491114472270999241263515056593167635270160721) (84144754075712048165896170796707979261624380990705311466264231952714912081) := rfl
  have hBridge2 : q11EdgeS002G004082P02LogP2 = N3.frac (124789411430864538107774517047623750919974881) (19202216575747238093707100496023673931780980273121) := rfl
  have hBridge3 : q11EdgeS002G004082P02LogY = N3.frac (-105692564121) (2093330691431) := rfl
  have hInt4 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105692564121 : Int) * (-105692564121 : Int) * (4382033383686988536827761 : Int) = (11170918110471696502641 : Int) * 2093330691431 * 2093330691431 := rfl
  have hBridge8 : (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogY) = N3.frac (11170918110471696502641) (4382033383686988536827761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P02LogY ^ 2) = (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogY) := pow_two q11EdgeS002G004082P02LogY
  have hBridge10 : (q11EdgeS002G004082P02LogY ^ 2) = N3.frac (11170918110471696502641) (4382033383686988536827761) := hBridge9.trans hBridge8
  have hInt11 : (19202216575747238093707100496023673931780980273121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (84144754075712048165896170796707979261624380990705311466264231952714912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (124789411430864538107774517047623750919974881 : Int) * (11170918110471696502641 : Int) * (84144754075712048165896170796707979261624380990705311466264231952714912081 : Int) = (1394012296148148410643491114472270999241263515056593167635270160721 : Int) * 19202216575747238093707100496023673931780980273121 * 4382033383686988536827761 := rfl
  have hBridge15 : (q11EdgeS002G004082P02LogP2 * (q11EdgeS002G004082P02LogY ^ 2)) = N3.frac (1394012296148148410643491114472270999241263515056593167635270160721) (84144754075712048165896170796707979261624380990705311466264231952714912081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (84144754075712048165896170796707979261624380990705311466264231952714912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (84144754075712048165896170796707979261624380990705311466264231952714912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1394012296148148410643491114472270999241263515056593167635270160721 : Int) * 84144754075712048165896170796707979261624380990705311466264231952714912081 = (1394012296148148410643491114472270999241263515056593167635270160721 : Int) * 84144754075712048165896170796707979261624380990705311466264231952714912081 := rfl
  have hBridge19 : (q11EdgeS002G004082P02LogP2 * (q11EdgeS002G004082P02LogY ^ 2)) = q11EdgeS002G004082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P02LogY ^ 2) 2 q11EdgeS002G004082P02LogP2 q11EdgeS002G004082P02LogP3 q11EdgeS002G004082P02LogP2_exact hBridge19
theorem q11EdgeS002G004082P02LogP4_exact : (q11EdgeS002G004082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G004082P02LogP4 := by
  have hBridge1 : q11EdgeS002G004082P02LogP4 = N3.frac (15572397205261585048156723205190732657239156470342828655865174555502762324401281670964161) (368725121421901986042466141448560047832396476835296775660874873480532119643838385604306151755080641) := rfl
  have hBridge2 : q11EdgeS002G004082P02LogP3 = N3.frac (1394012296148148410643491114472270999241263515056593167635270160721) (84144754075712048165896170796707979261624380990705311466264231952714912081) := rfl
  have hBridge3 : q11EdgeS002G004082P02LogY = N3.frac (-105692564121) (2093330691431) := rfl
  have hInt4 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105692564121 : Int) * (-105692564121 : Int) * (4382033383686988536827761 : Int) = (11170918110471696502641 : Int) * 2093330691431 * 2093330691431 := rfl
  have hBridge8 : (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogY) = N3.frac (11170918110471696502641) (4382033383686988536827761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P02LogY ^ 2) = (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogY) := pow_two q11EdgeS002G004082P02LogY
  have hBridge10 : (q11EdgeS002G004082P02LogY ^ 2) = N3.frac (11170918110471696502641) (4382033383686988536827761) := hBridge9.trans hBridge8
  have hInt11 : (84144754075712048165896170796707979261624380990705311466264231952714912081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (368725121421901986042466141448560047832396476835296775660874873480532119643838385604306151755080641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1394012296148148410643491114472270999241263515056593167635270160721 : Int) * (11170918110471696502641 : Int) * (368725121421901986042466141448560047832396476835296775660874873480532119643838385604306151755080641 : Int) = (15572397205261585048156723205190732657239156470342828655865174555502762324401281670964161 : Int) * 84144754075712048165896170796707979261624380990705311466264231952714912081 * 4382033383686988536827761 := rfl
  have hBridge15 : (q11EdgeS002G004082P02LogP3 * (q11EdgeS002G004082P02LogY ^ 2)) = N3.frac (15572397205261585048156723205190732657239156470342828655865174555502762324401281670964161) (368725121421901986042466141448560047832396476835296775660874873480532119643838385604306151755080641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (368725121421901986042466141448560047832396476835296775660874873480532119643838385604306151755080641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (368725121421901986042466141448560047832396476835296775660874873480532119643838385604306151755080641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15572397205261585048156723205190732657239156470342828655865174555502762324401281670964161 : Int) * 368725121421901986042466141448560047832396476835296775660874873480532119643838385604306151755080641 = (15572397205261585048156723205190732657239156470342828655865174555502762324401281670964161 : Int) * 368725121421901986042466141448560047832396476835296775660874873480532119643838385604306151755080641 := rfl
  have hBridge19 : (q11EdgeS002G004082P02LogP3 * (q11EdgeS002G004082P02LogY ^ 2)) = q11EdgeS002G004082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P02LogY ^ 2) 3 q11EdgeS002G004082P02LogP3 q11EdgeS002G004082P02LogP4 q11EdgeS002G004082P02LogP3_exact hBridge19
theorem q11EdgeS002G004082P02LogP5_exact : (q11EdgeS002G004082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G004082P02LogP5 := by
  have hBridge1 : q11EdgeS002G004082P02LogP5 = N3.frac (173957973963715473001217533641886105344460472027440517258212914475623725594539607055219351734307441262152849201) (1615765791474812861849357646434911365093451152663926206404646367676040105012447307497112307378436473115261247605468882474801) := rfl
  have hBridge2 : q11EdgeS002G004082P02LogP4 = N3.frac (15572397205261585048156723205190732657239156470342828655865174555502762324401281670964161) (368725121421901986042466141448560047832396476835296775660874873480532119643838385604306151755080641) := rfl
  have hBridge3 : q11EdgeS002G004082P02LogY = N3.frac (-105692564121) (2093330691431) := rfl
  have hInt4 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105692564121 : Int) * (-105692564121 : Int) * (4382033383686988536827761 : Int) = (11170918110471696502641 : Int) * 2093330691431 * 2093330691431 := rfl
  have hBridge8 : (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogY) = N3.frac (11170918110471696502641) (4382033383686988536827761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P02LogY ^ 2) = (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogY) := pow_two q11EdgeS002G004082P02LogY
  have hBridge10 : (q11EdgeS002G004082P02LogY ^ 2) = N3.frac (11170918110471696502641) (4382033383686988536827761) := hBridge9.trans hBridge8
  have hInt11 : (368725121421901986042466141448560047832396476835296775660874873480532119643838385604306151755080641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1615765791474812861849357646434911365093451152663926206404646367676040105012447307497112307378436473115261247605468882474801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15572397205261585048156723205190732657239156470342828655865174555502762324401281670964161 : Int) * (11170918110471696502641 : Int) * (1615765791474812861849357646434911365093451152663926206404646367676040105012447307497112307378436473115261247605468882474801 : Int) = (173957973963715473001217533641886105344460472027440517258212914475623725594539607055219351734307441262152849201 : Int) * 368725121421901986042466141448560047832396476835296775660874873480532119643838385604306151755080641 * 4382033383686988536827761 := rfl
  have hBridge15 : (q11EdgeS002G004082P02LogP4 * (q11EdgeS002G004082P02LogY ^ 2)) = N3.frac (173957973963715473001217533641886105344460472027440517258212914475623725594539607055219351734307441262152849201) (1615765791474812861849357646434911365093451152663926206404646367676040105012447307497112307378436473115261247605468882474801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1615765791474812861849357646434911365093451152663926206404646367676040105012447307497112307378436473115261247605468882474801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1615765791474812861849357646434911365093451152663926206404646367676040105012447307497112307378436473115261247605468882474801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (173957973963715473001217533641886105344460472027440517258212914475623725594539607055219351734307441262152849201 : Int) * 1615765791474812861849357646434911365093451152663926206404646367676040105012447307497112307378436473115261247605468882474801 = (173957973963715473001217533641886105344460472027440517258212914475623725594539607055219351734307441262152849201 : Int) * 1615765791474812861849357646434911365093451152663926206404646367676040105012447307497112307378436473115261247605468882474801 := rfl
  have hBridge19 : (q11EdgeS002G004082P02LogP4 * (q11EdgeS002G004082P02LogY ^ 2)) = q11EdgeS002G004082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P02LogY ^ 2) 4 q11EdgeS002G004082P02LogP4 q11EdgeS002G004082P02LogP5 q11EdgeS002G004082P02LogP4_exact hBridge19
theorem q11EdgeS002G004082P02LogP6_exact : (q11EdgeS002G004082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G004082P02LogP6 := by
  have hBridge1 : q11EdgeS002G004082P02LogP6 = N3.frac (1943270281812233028161715723458371119303526710788318194445949895124985263881604367375460637365736281081320578625168963916485171239841) (7080339638462059341243283199936935569887615378419074193350932173596305921678566727954486377952257243510468045075732093544657977025853123507559750561) := rfl
  have hBridge2 : q11EdgeS002G004082P02LogP5 = N3.frac (173957973963715473001217533641886105344460472027440517258212914475623725594539607055219351734307441262152849201) (1615765791474812861849357646434911365093451152663926206404646367676040105012447307497112307378436473115261247605468882474801) := rfl
  have hBridge3 : q11EdgeS002G004082P02LogY = N3.frac (-105692564121) (2093330691431) := rfl
  have hInt4 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105692564121 : Int) * (-105692564121 : Int) * (4382033383686988536827761 : Int) = (11170918110471696502641 : Int) * 2093330691431 * 2093330691431 := rfl
  have hBridge8 : (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogY) = N3.frac (11170918110471696502641) (4382033383686988536827761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P02LogY ^ 2) = (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogY) := pow_two q11EdgeS002G004082P02LogY
  have hBridge10 : (q11EdgeS002G004082P02LogY ^ 2) = N3.frac (11170918110471696502641) (4382033383686988536827761) := hBridge9.trans hBridge8
  have hInt11 : (1615765791474812861849357646434911365093451152663926206404646367676040105012447307497112307378436473115261247605468882474801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7080339638462059341243283199936935569887615378419074193350932173596305921678566727954486377952257243510468045075732093544657977025853123507559750561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (173957973963715473001217533641886105344460472027440517258212914475623725594539607055219351734307441262152849201 : Int) * (11170918110471696502641 : Int) * (7080339638462059341243283199936935569887615378419074193350932173596305921678566727954486377952257243510468045075732093544657977025853123507559750561 : Int) = (1943270281812233028161715723458371119303526710788318194445949895124985263881604367375460637365736281081320578625168963916485171239841 : Int) * 1615765791474812861849357646434911365093451152663926206404646367676040105012447307497112307378436473115261247605468882474801 * 4382033383686988536827761 := rfl
  have hBridge15 : (q11EdgeS002G004082P02LogP5 * (q11EdgeS002G004082P02LogY ^ 2)) = N3.frac (1943270281812233028161715723458371119303526710788318194445949895124985263881604367375460637365736281081320578625168963916485171239841) (7080339638462059341243283199936935569887615378419074193350932173596305921678566727954486377952257243510468045075732093544657977025853123507559750561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7080339638462059341243283199936935569887615378419074193350932173596305921678566727954486377952257243510468045075732093544657977025853123507559750561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7080339638462059341243283199936935569887615378419074193350932173596305921678566727954486377952257243510468045075732093544657977025853123507559750561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1943270281812233028161715723458371119303526710788318194445949895124985263881604367375460637365736281081320578625168963916485171239841 : Int) * 7080339638462059341243283199936935569887615378419074193350932173596305921678566727954486377952257243510468045075732093544657977025853123507559750561 = (1943270281812233028161715723458371119303526710788318194445949895124985263881604367375460637365736281081320578625168963916485171239841 : Int) * 7080339638462059341243283199936935569887615378419074193350932173596305921678566727954486377952257243510468045075732093544657977025853123507559750561 := rfl
  have hBridge19 : (q11EdgeS002G004082P02LogP5 * (q11EdgeS002G004082P02LogY ^ 2)) = q11EdgeS002G004082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P02LogY ^ 2) 5 q11EdgeS002G004082P02LogP5 q11EdgeS002G004082P02LogP6 q11EdgeS002G004082P02LogP5_exact hBridge19
def q11EdgeS002G004082P02LogPositive : QI := ⟨((176640410155 : Rat) / 137438953472), ((706561640621 : Rat) / 549755813888)⟩
theorem q11EdgeS002G004082P02LogPositive_exact : logPos q11EdgeS002G004082P02LogArgument q11EdgeS002G004082P02LogK = q11EdgeS002G004082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G004082P02LogArgument q11EdgeS002G004082P02LogK q11EdgeS002G004082P02LogDown q11EdgeS002G004082P02LogUp q11EdgeS002G004082P02LogY q11EdgeS002G004082P02LogH0 q11EdgeS002G004082P02LogP6 q11EdgeS002G004082P02LogPositive
    q11EdgeS002G004082P02LogDown_exact q11EdgeS002G004082P02LogUp_exact q11EdgeS002G004082P02LogY_exact q11EdgeS002G004082P02LogH0_exact q11EdgeS002G004082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P02LogDown = N3.frac (993819063655) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G004082P02LogUp = N3.frac (124227382957) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G004082P02LogY = N3.frac (-105692564121) (2093330691431) := rfl
  have hBridge7 : q11EdgeS002G004082P02LogH0 = N3.frac (88942749211810372155332916715765542153345699757135333061178856703807229489963816915795305941731601630168567037990631506920276) (88867118531114707401714670553920125080139813396515941352255550222182205775684601912341176905814006021339368618300788536114055) := rfl
  have hBridge8 : q11EdgeS002G004082P02LogP6 = N3.frac (1943270281812233028161715723458371119303526710788318194445949895124985263881604367375460637365736281081320578625168963916485171239841) (7080339638462059341243283199936935569887615378419074193350932173596305921678566727954486377952257243510468045075732093544657977025853123507559750561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (993819063655 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 993819063654 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G004082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2093330691431 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2093330691430 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-105692564121 : Int) * 1 < (0 : Int) * 2093330691431 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105692564120 rfl
  have hBridge16 : q11EdgeS002G004082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G004082P02LogY) = N3.frac (105692564121) (2093330691431) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-105692564121) (2093330691431))
  have hInt18 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (88867118531114707401714670553920125080139813396515941352255550222182205775684601912341176905814006021339368618300788536114055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (186028266680218983532404624785613991201555079863480032077330956078008022490078569408541140704219922388534337850448572786636153067027162705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-105692564121 : Int) * (88942749211810372155332916715765542153345699757135333061178856703807229489963816915795305941731601630168567037990631506920276 : Int) * (186028266680218983532404624785613991201555079863480032077330956078008022490078569408541140704219922388534337850448572786636153067027162705 : Int) = (-9400587224167289969520397272083002295644818786260640316843337528016616307691362845342599830957279595068619399701511863542454126365017396 : Int) * 2093330691431 * 88867118531114707401714670553920125080139813396515941352255550222182205775684601912341176905814006021339368618300788536114055 := rfl
  have hBridge22 : (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogH0) = N3.frac (-9400587224167289969520397272083002295644818786260640316843337528016616307691362845342599830957279595068619399701511863542454126365017396) (186028266680218983532404624785613991201555079863480032077330956078008022490078569408541140704219922388534337850448572786636153067027162705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (186028266680218983532404624785613991201555079863480032077330956078008022490078569408541140704219922388534337850448572786636153067027162705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186028266680218983532404624785613991201555079863480032077330956078008022490078569408541140704219922388534337850448572786636153067027162705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9400587224167289969520397272083002295644818786260640316843337528016616307691362845342599830957279595068619399701511863542454126365017396 : Int) * (186028266680218983532404624785613991201555079863480032077330956078008022490078569408541140704219922388534337850448572786636153067027162705 : Int) = (-18801174448334579939040794544166004591289637572521280633686675056033232615382725690685199661914559190137238799403023727084908252730034792 : Int) * 1 * 186028266680218983532404624785613991201555079863480032077330956078008022490078569408541140704219922388534337850448572786636153067027162705 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogH0)) = N3.frac (-18801174448334579939040794544166004591289637572521280633686675056033232615382725690685199661914559190137238799403023727084908252730034792) (186028266680218983532404624785613991201555079863480032077330956078008022490078569408541140704219922388534337850448572786636153067027162705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7080339638462059341243283199936935569887615378419074193350932173596305921678566727954486377952257243510468045075732093544657977025853123507559750561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14821492270948099242264954396108531552108139923069789296846195429782738796894793820762036245857269449464946210484813138138356054723938831994731092597404020142791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (105692564121 : Int) * (1943270281812233028161715723458371119303526710788318194445949895124985263881604367375460637365736281081320578625168963916485171239841 : Int) * (14821492270948099242264954396108531552108139923069789296846195429782738796894793820762036245857269449464946210484813138138356054723938831994731092597404020142791 : Int) = (205389218864873179411176137858997793401202537741430543224229505359250730311986574951184513896689610416563554471697492743202244250212559962344761 : Int) * 2093330691431 * 7080339638462059341243283199936935569887615378419074193350932173596305921678566727954486377952257243510468045075732093544657977025853123507559750561 := rfl
  have hBridge32 : ((-q11EdgeS002G004082P02LogY) * q11EdgeS002G004082P02LogP6) = N3.frac (205389218864873179411176137858997793401202537741430543224229505359250730311986574951184513896689610416563554471697492743202244250212559962344761) (14821492270948099242264954396108531552108139923069789296846195429782738796894793820762036245857269449464946210484813138138356054723938831994731092597404020142791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2093330691431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-105692564121 : Int) * (-105692564121 : Int) * (4382033383686988536827761 : Int) = (11170918110471696502641 : Int) * 2093330691431 * 2093330691431 := rfl
  have hBridge37 : (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogY) = N3.frac (11170918110471696502641) (4382033383686988536827761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G004082P02LogY ^ 2) = (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogY) := pow_two q11EdgeS002G004082P02LogY
  have hBridge39 : (q11EdgeS002G004082P02LogY ^ 2) = N3.frac (11170918110471696502641) (4382033383686988536827761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4382033383686988536827761 - (11170918110471696502641 : Int) * 1) * (4382033383686988536827761 : Int) = (4370862465576516840325120 : Int) * 1 * 4382033383686988536827761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G004082P02LogY ^ 2)) = N3.frac (4370862465576516840325120) (4382033383686988536827761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14821492270948099242264954396108531552108139923069789296846195429782738796894793820762036245857269449464946210484813138138356054723938831994731092597404020142791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4382033383686988536827761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14783708515796868029452347902273374798737465372417624636947137824826636071491164963443649432208466869239182248370790910216758231637508432419678580854624060702720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4370862465576516840325120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (205389218864873179411176137858997793401202537741430543224229505359250730311986574951184513896689610416563554471697492743202244250212559962344761 : Int) * 4382033383686988536827761 * (14783708515796868029452347902273374798737465372417624636947137824826636071491164963443649432208466869239182248370790910216758231637508432419678580854624060702720 : Int) = (205389218864873179411176137858997793401202537741430543224229505359250730311986574951184513896689610416563554471697492743202244250212559962344761 : Int) * 14821492270948099242264954396108531552108139923069789296846195429782738796894793820762036245857269449464946210484813138138356054723938831994731092597404020142791 * (4370862465576516840325120 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G004082P02LogY) * q11EdgeS002G004082P02LogP6) / ((1 : Rat) - (q11EdgeS002G004082P02LogY ^ 2))) = N3.frac (205389218864873179411176137858997793401202537741430543224229505359250730311986574951184513896689610416563554471697492743202244250212559962344761) (14783708515796868029452347902273374798737465372417624636947137824826636071491164963443649432208466869239182248370790910216758231637508432419678580854624060702720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14783708515796868029452347902273374798737465372417624636947137824826636071491164963443649432208466869239182248370790910216758231637508432419678580854624060702720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7391854257898434014726173951136687399368732686208812318473568912413318035745582481721824716104233434619591124185395455108379115818754216209839290427312030351360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (205389218864873179411176137858997793401202537741430543224229505359250730311986574951184513896689610416563554471697492743202244250212559962344761 : Int) * (7391854257898434014726173951136687399368732686208812318473568912413318035745582481721824716104233434619591124185395455108379115818754216209839290427312030351360 : Int) = (205389218864873179411176137858997793401202537741430543224229505359250730311986574951184513896689610416563554471697492743202244250212559962344761 : Int) * 1 * 14783708515796868029452347902273374798737465372417624636947137824826636071491164963443649432208466869239182248370790910216758231637508432419678580854624060702720 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G004082P02LogY) * q11EdgeS002G004082P02LogP6) / ((1 : Rat) - (q11EdgeS002G004082P02LogY ^ 2)))) = N3.frac (205389218864873179411176137858997793401202537741430543224229505359250730311986574951184513896689610416563554471697492743202244250212559962344761) (7391854257898434014726173951136687399368732686208812318473568912413318035745582481721824716104233434619591124185395455108379115818754216209839290427312030351360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G004082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G004082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G004082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G004082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((124227382957 : Int) * 1099511627776 - (993819063655 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G004082P02LogUp - q11EdgeS002G004082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (993819063655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (993819063655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (993819063655 : Int) = (1 : Int) * 1099511627776 * (993819063655 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G004082P02LogUp - q11EdgeS002G004082P02LogDown) / q11EdgeS002G004082P02LogDown) = N3.frac (1) (993819063655) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (186028266680218983532404624785613991201555079863480032077330956078008022490078569408541140704219922388534337850448572786636153067027162705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7391854257898434014726173951136687399368732686208812318473568912413318035745582481721824716104233434619591124185395455108379115818754216209839290427312030351360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1478370851579686802945234790227337479873746537241762463694713782482663607149116496344364943220846686923918224837079091021675823163750843241967858085462406070272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-18801174448334579939040794544166004591289637572521280633686675056033232615382725690685199661914559190137238799403023727084908252730034792 : Int) * 7391854257898434014726173951136687399368732686208812318473568912413318035745582481721824716104233434619591124185395455108379115818754216209839290427312030351360 - (205389218864873179411176137858997793401202537741430543224229505359250730311986574951184513896689610416563554471697492743202244250212559962344761 : Int) * 186028266680218983532404624785613991201555079863480032077330956078008022490078569408541140704219922388534337850448572786636153067027162705) * (1478370851579686802945234790227337479873746537241762463694713782482663607149116496344364943220846686923918224837079091021675823163750843241967858085462406070272 : Int) = (-149413359463603479085935827706813526468969956042798727015576328439439165653583710627291604810018476276181465511421869456482664437448307989904429465241967362725 : Int) * 186028266680218983532404624785613991201555079863480032077330956078008022490078569408541140704219922388534337850448572786636153067027162705 * 7391854257898434014726173951136687399368732686208812318473568912413318035745582481721824716104233434619591124185395455108379115818754216209839290427312030351360 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082P02LogY) * q11EdgeS002G004082P02LogP6) / ((1 : Rat) - (q11EdgeS002G004082P02LogY ^ 2))))) = N3.frac (-149413359463603479085935827706813526468969956042798727015576328439439165653583710627291604810018476276181465511421869456482664437448307989904429465241967362725) (1478370851579686802945234790227337479873746537241762463694713782482663607149116496344364943220846686923918224837079091021675823163750843241967858085462406070272) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G004082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1478370851579686802945234790227337479873746537241762463694713782482663607149116496344364943220846686923918224837079091021675823163750843241967858085462406070272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (704942155637591744873635668862980594574807423230057937476498500100452235769804237529928657160209029638251411837138696204030906278491422291740349810343936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-149413359463603479085935827706813526468969956042798727015576328439439165653583710627291604810018476276181465511421869456482664437448307989904429465241967362725 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1478370851579686802945234790227337479873746537241762463694713782482663607149116496344364943220846686923918224837079091021675823163750843241967858085462406070272) * (704942155637591744873635668862980594574807423230057937476498500100452235769804237529928657160209029638251411837138696204030906278491422291740349810343936000000000000000000000 : Int) = (906011493551887070772742066896137973182553065531234055827070304377770264927630988657349049265961778289538091673897852892685136335412785221228127982498014238256846265315774999 : Int) * 1478370851579686802945234790227337479873746537241762463694713782482663607149116496344364943220846686923918224837079091021675823163750843241967858085462406070272 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082P02LogY) * q11EdgeS002G004082P02LogP6) / ((1 : Rat) - (q11EdgeS002G004082P02LogY ^ 2))))) + ((q11EdgeS002G004082P02LogK : Rat) * L2.lo)) = N3.frac (906011493551887070772742066896137973182553065531234055827070304377770264927630988657349049265961778289538091673897852892685136335412785221228127982498014238256846265315774999) (704942155637591744873635668862980594574807423230057937476498500100452235769804237529928657160209029638251411837138696204030906278491422291740349810343936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (186028266680218983532404624785613991201555079863480032077330956078008022490078569408541140704219922388534337850448572786636153067027162705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7391854257898434014726173951136687399368732686208812318473568912413318035745582481721824716104233434619591124185395455108379115818754216209839290427312030351360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7391854257898434014726173951136687399368732686208812318473568912413318035745582481721824716104233434619591124185395455108379115818754216209839290427312030351360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-18801174448334579939040794544166004591289637572521280633686675056033232615382725690685199661914559190137238799403023727084908252730034792 : Int) * 7391854257898434014726173951136687399368732686208812318473568912413318035745582481721824716104233434619591124185395455108379115818754216209839290427312030351360 + (205389218864873179411176137858997793401202537741430543224229505359250730311986574951184513896689610416563554471697492743202244250212559962344761 : Int) * 186028266680218983532404624785613991201555079863480032077330956078008022490078569408541140704219922388534337850448572786636153067027162705) * (7391854257898434014726173951136687399368732686208812318473568912413318035745582481721824716104233434619591124185395455108379115818754216209839290427312030351360 : Int) = (-747066797318016984651241408787708809992574062218406832672806159336109379808907834634997400076942479011879534177888514155304378792256053545033646901089912124103 : Int) * 186028266680218983532404624785613991201555079863480032077330956078008022490078569408541140704219922388534337850448572786636153067027162705 * 7391854257898434014726173951136687399368732686208812318473568912413318035745582481721824716104233434619591124185395455108379115818754216209839290427312030351360 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P02LogY) * q11EdgeS002G004082P02LogP6) / ((1 : Rat) - (q11EdgeS002G004082P02LogY ^ 2))))) = N3.frac (-747066797318016984651241408787708809992574062218406832672806159336109379808907834634997400076942479011879534177888514155304378792256053545033646901089912124103) (7391854257898434014726173951136687399368732686208812318473568912413318035745582481721824716104233434619591124185395455108379115818754216209839290427312030351360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7391854257898434014726173951136687399368732686208812318473568912413318035745582481721824716104233434619591124185395455108379115818754216209839290427312030351360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (993819063655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7391854257898434014726173951136687399368732686208812318473568912413318035745582481721824716104233434619591124185395455108379115818754216209839290427312030351360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-747066797318016984651241408787708809992574062218406832672806159336109379808907834634997400076942479011879534177888514155304378792256053545033646901089912124103 : Int) * 993819063655 + (1 : Int) * 7391854257898434014726173951136687399368732686208812318473568912413318035745582481721824716104233434619591124185395455108379115818754216209839290427312030351360) * (7391854257898434014726173951136687399368732686208812318473568912413318035745582481721824716104233434619591124185395455108379115818754216209839290427312030351360 : Int) = (-747066797310579157658153576124296070085610391145911488383234646247912330564296745120682741725650898387400963348153758674256486460750223254190820337490590331591 : Int) * 7391854257898434014726173951136687399368732686208812318473568912413318035745582481721824716104233434619591124185395455108379115818754216209839290427312030351360 * 993819063655 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P02LogY) * q11EdgeS002G004082P02LogP6) / ((1 : Rat) - (q11EdgeS002G004082P02LogY ^ 2))))) + ((q11EdgeS002G004082P02LogUp - q11EdgeS002G004082P02LogDown) / q11EdgeS002G004082P02LogDown)) = N3.frac (-747066797310579157658153576124296070085610391145911488383234646247912330564296745120682741725650898387400963348153758674256486460750223254190820337490590331591) (7391854257898434014726173951136687399368732686208812318473568912413318035745582481721824716104233434619591124185395455108379115818754216209839290427312030351360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G004082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7391854257898434014726173951136687399368732686208812318473568912413318035745582481721824716104233434619591124185395455108379115818754216209839290427312030351360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (704942155637591744873635668862980594574807423230057937476498500100452235769804237529928657160209029638251411837138696204030906278491422291740349810343936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-747066797310579157658153576124296070085610391145911488383234646247912330564296745120682741725650898387400963348153758674256486460750223254190820337490590331591 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 7391854257898434014726173951136687399368732686208812318473568912413318035745582481721824716104233434619591124185395455108379115818754216209839290427312030351360) * (704942155637591744873635668862980594574807423230057937476498500100452235769804237529928657160209029638251411837138696204030906278491422291740349810343936000000000000000000000 : Int) = (906011493552596436406354630117646803280580460490717729065193669906039186049282537599972370646189119746614165667691727201976596179512031017960847901736748952235964477143494121 : Int) * 7391854257898434014726173951136687399368732686208812318473568912413318035745582481721824716104233434619591124185395455108379115818754216209839290427312030351360 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P02LogY) * q11EdgeS002G004082P02LogP6) / ((1 : Rat) - (q11EdgeS002G004082P02LogY ^ 2))))) + ((q11EdgeS002G004082P02LogUp - q11EdgeS002G004082P02LogDown) / q11EdgeS002G004082P02LogDown)) + ((q11EdgeS002G004082P02LogK : Rat) * L2.hi)) = N3.frac (906011493552596436406354630117646803280580460490717729065193669906039186049282537599972370646189119746614165667691727201976596179512031017960847901736748952235964477143494121) (704942155637591744873635668862980594574807423230057937476498500100452235769804237529928657160209029638251411837138696204030906278491422291740349810343936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (704942155637591744873635668862980594574807423230057937476498500100452235769804237529928657160209029638251411837138696204030906278491422291740349810343936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1413123281240 : Int) * 704942155637591744873635668862980594574807423230057937476498500100452235769804237529928657160209029638251411837138696204030906278491422291740349810343936000000000000000000000 ≤ (906011493551887070772742066896137973182553065531234055827070304377770264927630988657349049265961778289538091673897852892685136335412785221228127982498014238256846265315774999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7870294497158592006109049836347729777082890372202483704429801030449727352909154082048470647398896164129931971937700957479085375811593775011940536849089953534139801454772224 rfl
  have hInt115 : (906011493551887070772742066896137973182553065531234055827070304377770264927630988657349049265961778289538091673897852892685136335412785221228127982498014238256846265315774999 : Int) * 1099511627776 < ((1413123281240 : Int)+1) * 704942155637591744873635668862980594574807423230057937476498500100452235769804237529928657160209029638251411837138696204030906278491422291740349810343936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 697071861140433152867526619026632864797724532857855453772068699070002508416895083447880186512810133474121479865200995246551820902679828516728409273494846046465860198545227775 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082P02LogY) * q11EdgeS002G004082P02LogP6) / ((1 : Rat) - (q11EdgeS002G004082P02LogY ^ 2))))) + ((q11EdgeS002G004082P02LogK : Rat) * L2.lo))) = N3.frac (1413123281240) 1099511627776 := root129_rdn_cert (1413123281240 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (704942155637591744873635668862980594574807423230057937476498500100452235769804237529928657160209029638251411837138696204030906278491422291740349810343936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1413123281242 : Int)-1) * 704942155637591744873635668862980594574807423230057937476498500100452235769804237529928657160209029638251411837138696204030906278491422291740349810343936000000000000000000000 < (906011493552596436406354630117646803280580460490717729065193669906039186049282537599972370646189119746614165667691727201976596179512031017960847901736748952235964477143494121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82883901361269854137357616812889813745026597686855037714338906868439786958604634945467039897871616905602583761399699154349113556839072285352054844323201113355967708996304895 rfl
  have hInt119 : (906011493552596436406354630117646803280580460490717729065193669906039186049282537599972370646189119746614165667691727201976596179512031017960847901736748952235964477143494121 : Int) * 1099511627776 ≤ (1413123281242 : Int) * 704942155637591744873635668862980594574807423230057937476498500100452235769804237529928657160209029638251411837138696204030906278491422291740349810343936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 622058254276321890736278052050090780829780825543202899762159593232012448811199602584461617262337412732648828075738997049681792721652350006388294966020734886644032291003695104 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P02LogY) * q11EdgeS002G004082P02LogP6) / ((1 : Rat) - (q11EdgeS002G004082P02LogY ^ 2))))) + ((q11EdgeS002G004082P02LogUp - q11EdgeS002G004082P02LogDown) / q11EdgeS002G004082P02LogDown)) + ((q11EdgeS002G004082P02LogK : Rat) * L2.hi))) = N3.frac (1413123281242) 1099511627776 := root129_rup_cert (1413123281242 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G004082P02LogPositive.lo = N3.frac (176640410155) (137438953472) := rfl
  have hBridge122 : q11EdgeS002G004082P02LogPositive.hi = N3.frac (706561640621) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1413123281240 : Int) * 137438953472 = (176640410155 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G004082P02LogY) * q11EdgeS002G004082P02LogP6) / ((1 : Rat) - (q11EdgeS002G004082P02LogY ^ 2))))) + ((q11EdgeS002G004082P02LogK : Rat) * L2.lo))) = q11EdgeS002G004082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1413123281242 : Int) * 549755813888 = (706561640621 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G004082P02LogY * q11EdgeS002G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G004082P02LogY) * q11EdgeS002G004082P02LogP6) / ((1 : Rat) - (q11EdgeS002G004082P02LogY ^ 2))))) + ((q11EdgeS002G004082P02LogUp - q11EdgeS002G004082P02LogDown) / q11EdgeS002G004082P02LogDown)) + ((q11EdgeS002G004082P02LogK : Rat) * L2.hi))) = q11EdgeS002G004082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G004082P02LogValue : QI := ⟨((176640410155 : Rat) / 137438953472), ((706561640621 : Rat) / 549755813888)⟩
theorem q11EdgeS002G004082P02LogValue_exact : logI q11EdgeS002G004082P02LogArgument = q11EdgeS002G004082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G004082P02LogArgument q11EdgeS002G004082P02LogK q11EdgeS002G004082P02LogPositive q11EdgeS002G004082P02LogValue q11EdgeS002G004082P02LogK_exact q11EdgeS002G004082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P02LogArgument = N3.frac (145840612436010158378368150290043682848121) (40337686969297077871785399324978025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40337686969297077871785399324978025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40337686969297077871785399324978024999999 rfl
  have hInt7 : (0 : Int) * 40337686969297077871785399324978025000000 < (145840612436010158378368150290043682848121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145840612436010158378368150290043682848120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G004082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082P02LogPositive.lo = N3.frac (176640410155) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G004082P02LogPositive.hi = N3.frac (706561640621) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G004082P02LogValue.lo = N3.frac (176640410155) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G004082P02LogValue.hi = N3.frac (706561640621) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (176640410155 : Int) * 137438953472 = (176640410155 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G004082P02LogPositive.lo = q11EdgeS002G004082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (706561640621 : Int) * 549755813888 = (706561640621 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G004082P02LogPositive.hi = q11EdgeS002G004082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G004082P02AtanMagnitude : Rat := ((380732243465753990261 : Rat) / 29724925930000000000)
def q11EdgeS002G004082P02AtanReduced : Rat := ((29724925930000000000 : Rat) / 380732243465753990261)
def q11EdgeS002G004082P02AtanRatio : Rat := ((29724925930000000000 : Rat) / 380732243465753990261)
def q11EdgeS002G004082P02AtanDown : Rat := ((21460555453 : Rat) / 274877906944)
def q11EdgeS002G004082P02AtanUp : Rat := ((85842221813 : Rat) / 1099511627776)
def q11EdgeS002G004082P02AtanIndex : Nat := 0
theorem q11EdgeS002G004082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G004082P02AtanArgument = q11EdgeS002G004082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G004082P02AtanArgument = N3.frac (380732243465753990261) (29724925930000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt5 : (0 : Int) * 29724925930000000000 ≤ (380732243465753990261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380732243465753990261 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G004082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G004082P02AtanMagnitude = N3.frac (380732243465753990261) (29724925930000000000) := rfl
  have hInt8 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (380732243465753990261 : Int) * 29724925930000000000 = (380732243465753990261 : Int) * 29724925930000000000 := rfl
  have hBridge11 : q11EdgeS002G004082P02AtanArgument = q11EdgeS002G004082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G004082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G004082P02AtanMagnitude = q11EdgeS002G004082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G004082P02AtanMagnitude = N3.frac (380732243465753990261) (29724925930000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt5 : (1 : Int) * 29724925930000000000 < (380732243465753990261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 351007317535753990260 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G004082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (380732243465753990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (380732243465753990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 29724925930000000000 * (380732243465753990261 : Int) = (29724925930000000000 : Int) * 1 * (380732243465753990261 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G004082P02AtanMagnitude) = N3.frac (29724925930000000000) (380732243465753990261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G004082P02AtanReduced = N3.frac (29724925930000000000) (380732243465753990261) := rfl
  have hInt14 : (380732243465753990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (380732243465753990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29724925930000000000 : Int) * 380732243465753990261 = (29724925930000000000 : Int) * 380732243465753990261 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G004082P02AtanMagnitude) = q11EdgeS002G004082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G004082P02AtanIndex_exact : atIdx q11EdgeS002G004082P02AtanReduced = q11EdgeS002G004082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G004082P02AtanReduced = N3.frac (29724925930000000000) (380732243465753990261) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (380732243465753990261 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 380732243465753990260 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (29724925930000000000 : Int) * 8 < (1 : Int) * 380732243465753990261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142932836025753990260 rfl
  have hBridge13 : q11EdgeS002G004082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G004082P02AtanIndex]
theorem q11EdgeS002G004082P02AtanRatio_exact : (q11EdgeS002G004082P02AtanReduced - (q11EdgeS002G004082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G004082P02AtanReduced * ((q11EdgeS002G004082P02AtanIndex : Rat) / 4)) = q11EdgeS002G004082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G004082P02AtanReduced = N3.frac (29724925930000000000) (380732243465753990261) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G004082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G004082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G004082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G004082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (380732243465753990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (380732243465753990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((29724925930000000000 : Int) * 1 - (0 : Int) * 380732243465753990261) * (380732243465753990261 : Int) = (29724925930000000000 : Int) * 380732243465753990261 * 1 := rfl
  have hBridge16 : (q11EdgeS002G004082P02AtanReduced - ((q11EdgeS002G004082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (29724925930000000000) (380732243465753990261) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (380732243465753990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29724925930000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 380732243465753990261 * 1 := rfl
  have hBridge22 : (q11EdgeS002G004082P02AtanReduced * ((q11EdgeS002G004082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G004082P02AtanReduced * ((q11EdgeS002G004082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (380732243465753990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (380732243465753990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (29724925930000000000 : Int) * 1 * (380732243465753990261 : Int) = (29724925930000000000 : Int) * 380732243465753990261 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082P02AtanReduced - ((q11EdgeS002G004082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082P02AtanReduced * ((q11EdgeS002G004082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (29724925930000000000) (380732243465753990261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G004082P02AtanRatio = N3.frac (29724925930000000000) (380732243465753990261) := rfl
  have hInt35 : (380732243465753990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (380732243465753990261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (29724925930000000000 : Int) * 380732243465753990261 = (29724925930000000000 : Int) * 380732243465753990261 := rfl
  have hBridge38 : ((q11EdgeS002G004082P02AtanReduced - ((q11EdgeS002G004082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082P02AtanReduced * ((q11EdgeS002G004082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G004082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G004082P02AtanDown_exact : rdn q11EdgeS002G004082P02AtanRatio = q11EdgeS002G004082P02AtanDown := by
  have hBridge1 : q11EdgeS002G004082P02AtanRatio = N3.frac (29724925930000000000) (380732243465753990261) := rfl
  have hInt2 : 0 < (380732243465753990261 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (85842221812 : Int) * 380732243465753990261 ≤ (29724925930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 247688973871150227068 rfl
  have hInt4 : (29724925930000000000 : Int) * 1099511627776 < ((85842221812 : Int)+1) * 380732243465753990261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133043269594603763192 rfl
  have hBridge5 : (rdn q11EdgeS002G004082P02AtanRatio) = N3.frac (85842221812) 1099511627776 := root129_rdn_cert (85842221812 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082P02AtanDown = N3.frac (21460555453) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (85842221812 : Int) * 274877906944 = (21460555453 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G004082P02AtanRatio) = q11EdgeS002G004082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G004082P02AtanUp_exact : rup q11EdgeS002G004082P02AtanRatio = q11EdgeS002G004082P02AtanUp := by
  have hBridge1 : q11EdgeS002G004082P02AtanRatio = N3.frac (29724925930000000000) (380732243465753990261) := rfl
  have hInt2 : 0 < (380732243465753990261 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((85842221813 : Int)-1) * 380732243465753990261 < (29724925930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247688973871150227067 rfl
  have hInt4 : (29724925930000000000 : Int) * 1099511627776 ≤ (85842221813 : Int) * 380732243465753990261 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133043269594603763193 rfl
  have hBridge5 : (rup q11EdgeS002G004082P02AtanRatio) = N3.frac (85842221813) 1099511627776 := root129_rup_cert (85842221813 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082P02AtanUp = N3.frac (85842221813) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (85842221813 : Int) * 1099511627776 = (85842221813 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G004082P02AtanRatio) = q11EdgeS002G004082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G004082P02AtanH0 : Rat := ((8515722754320015654198051630828622098896488035380364867170373868862281973999344225263374548490734250271007648833878413 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G004082P02AtanH1 : Rat := ((37507346723529892676365848879062351761385712372322471237557107785940593943401776712604658066203 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G004082P02AtanH2 : Rat := ((297636521298834401134243958179388639354486710100258817372660765381801853 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G004082P02AtanH3 : Rat := ((562523958263896841058412383711575884730567429359 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G004082P02AtanH4 : Rat := ((826991502021895965293615 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G004082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082P02AtanP1 : Rat := ((460555440351288035209 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G004082P02AtanP2 : Rat := ((212111313637168831368236257600999623673681 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G004082P02AtanP3 : Rat := ((97689019455656458098284857928144088225236919049315801054634329 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G004082P02AtanP4 : Rat := ((44991209372885404254368477855072413290346251613494249595032309359940183498372089761 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G004082P02AtanP5 : Rat := ((20720946244666234968226204940303923775609680383387307636312268062742113466700744518506905302145076395049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G004082P02AtanP6 : Rat := ((9543144522207625992894914513783561425548312135677535776817753738662720264329484516625980103951526104844974396449967905280241 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G004082P02AtanH6_exact : hsum (-q11EdgeS002G004082P02AtanDown ^ 2) 6 0 = q11EdgeS002G004082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G004082P02AtanDown = N3.frac (21460555453) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21460555453 : Int) * (21460555453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (460555440351288035209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanDown) = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P02AtanDown ^ 2) = (q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanDown) := pow_two q11EdgeS002G004082P02AtanDown
  have hBridge8 : (q11EdgeS002G004082P02AtanDown ^ 2) = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P02AtanDown ^ 2)) = N3.frac (-460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G004082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G004082P02AtanH5_exact : hsum (-q11EdgeS002G004082P02AtanDown ^ 2) 5 1 = q11EdgeS002G004082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G004082P02AtanDown = N3.frac (21460555453) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21460555453 : Int) * (21460555453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (460555440351288035209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanDown) = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P02AtanDown ^ 2) = (q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanDown) := pow_two q11EdgeS002G004082P02AtanDown
  have hBridge8 : (q11EdgeS002G004082P02AtanDown ^ 2) = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P02AtanDown ^ 2)) = N3.frac (-460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-460555440351288035209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P02AtanDown ^ 2)) * q11EdgeS002G004082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082P02AtanDown ^ 2)) * q11EdgeS002G004082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082P02AtanDown ^ 2)) * q11EdgeS002G004082P02AtanH6)) = q11EdgeS002G004082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P02AtanDown ^ 2) 5 0 q11EdgeS002G004082P02AtanH6 q11EdgeS002G004082P02AtanH5 q11EdgeS002G004082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0d871f65c8d91056 : q11EdgeS002G004082P02AtanH4 = N3.frac (826991502021895965293615) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G004082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P02AtanH4_exact : hsum (-q11EdgeS002G004082P02AtanDown ^ 2) 4 2 = q11EdgeS002G004082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G004082P02AtanDown = N3.frac (21460555453) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21460555453 : Int) * (21460555453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (460555440351288035209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanDown) = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P02AtanDown ^ 2) = (q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanDown) := pow_two q11EdgeS002G004082P02AtanDown
  have hBridge8 : (q11EdgeS002G004082P02AtanDown ^ 2) = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P02AtanDown ^ 2)) = N3.frac (-460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P02AtanH4 = N3.frac (826991502021895965293615) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0d871f65c8d91056
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-460555440351288035209 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-460555440351288035209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P02AtanDown ^ 2)) * q11EdgeS002G004082P02AtanH5) = N3.frac (-460555440351288035209) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-460555440351288035209 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826991502021895965293615 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082P02AtanDown ^ 2)) * q11EdgeS002G004082P02AtanH5)) = N3.frac (826991502021895965293615) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826991502021895965293615 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826991502021895965293615 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082P02AtanDown ^ 2)) * q11EdgeS002G004082P02AtanH5)) = q11EdgeS002G004082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P02AtanDown ^ 2) 4 1 q11EdgeS002G004082P02AtanH5 q11EdgeS002G004082P02AtanH4 q11EdgeS002G004082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f854bd403698c8e4 : q11EdgeS002G004082P02AtanH3 = N3.frac (562523958263896841058412383711575884730567429359) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G004082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P02AtanH3_exact : hsum (-q11EdgeS002G004082P02AtanDown ^ 2) 3 3 = q11EdgeS002G004082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G004082P02AtanDown = N3.frac (21460555453) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21460555453 : Int) * (21460555453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (460555440351288035209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanDown) = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P02AtanDown ^ 2) = (q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanDown) := pow_two q11EdgeS002G004082P02AtanDown
  have hBridge8 : (q11EdgeS002G004082P02AtanDown ^ 2) = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P02AtanDown ^ 2)) = N3.frac (-460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P02AtanH3 = N3.frac (562523958263896841058412383711575884730567429359) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f854bd403698c8e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P02AtanH4 = N3.frac (826991502021895965293615) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0d871f65c8d91056
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-460555440351288035209 : Int) * (826991502021895965293615 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-380875435380467405809837170060598468142890535 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P02AtanDown ^ 2)) * q11EdgeS002G004082P02AtanH4) = N3.frac (-380875435380467405809837170060598468142890535) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-380875435380467405809837170060598468142890535 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562523958263896841058412383711575884730567429359 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082P02AtanDown ^ 2)) * q11EdgeS002G004082P02AtanH4)) = N3.frac (562523958263896841058412383711575884730567429359) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562523958263896841058412383711575884730567429359 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562523958263896841058412383711575884730567429359 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082P02AtanDown ^ 2)) * q11EdgeS002G004082P02AtanH4)) = q11EdgeS002G004082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P02AtanDown ^ 2) 3 2 q11EdgeS002G004082P02AtanH4 q11EdgeS002G004082P02AtanH3 q11EdgeS002G004082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e1995908bf406e5d : q11EdgeS002G004082P02AtanH2 = N3.frac (297636521298834401134243958179388639354486710100258817372660765381801853) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G004082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P02AtanH2_exact : hsum (-q11EdgeS002G004082P02AtanDown ^ 2) 2 4 = q11EdgeS002G004082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G004082P02AtanDown = N3.frac (21460555453) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21460555453 : Int) * (21460555453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (460555440351288035209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanDown) = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P02AtanDown ^ 2) = (q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanDown) := pow_two q11EdgeS002G004082P02AtanDown
  have hBridge8 : (q11EdgeS002G004082P02AtanDown ^ 2) = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P02AtanDown ^ 2)) = N3.frac (-460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P02AtanH2 = N3.frac (297636521298834401134243958179388639354486710100258817372660765381801853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e1995908bf406e5d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P02AtanH3 = N3.frac (562523958263896841058412383711575884730567429359) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f854bd403698c8e4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-460555440351288035209 : Int) * (562523958263896841058412383711575884730567429359 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-259073469306378581804781021097005110960389451374210059563213012301031 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P02AtanDown ^ 2)) * q11EdgeS002G004082P02AtanH3) = N3.frac (-259073469306378581804781021097005110960389451374210059563213012301031) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-259073469306378581804781021097005110960389451374210059563213012301031 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297636521298834401134243958179388639354486710100258817372660765381801853 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082P02AtanDown ^ 2)) * q11EdgeS002G004082P02AtanH3)) = N3.frac (297636521298834401134243958179388639354486710100258817372660765381801853) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297636521298834401134243958179388639354486710100258817372660765381801853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297636521298834401134243958179388639354486710100258817372660765381801853 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082P02AtanDown ^ 2)) * q11EdgeS002G004082P02AtanH3)) = q11EdgeS002G004082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P02AtanDown ^ 2) 2 3 q11EdgeS002G004082P02AtanH3 q11EdgeS002G004082P02AtanH2 q11EdgeS002G004082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d5bb0c47149a22e5 : q11EdgeS002G004082P02AtanH1 = N3.frac (37507346723529892676365848879062351761385712372322471237557107785940593943401776712604658066203) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G004082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P02AtanH1_exact : hsum (-q11EdgeS002G004082P02AtanDown ^ 2) 1 5 = q11EdgeS002G004082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G004082P02AtanDown = N3.frac (21460555453) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21460555453 : Int) * (21460555453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (460555440351288035209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanDown) = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P02AtanDown ^ 2) = (q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanDown) := pow_two q11EdgeS002G004082P02AtanDown
  have hBridge8 : (q11EdgeS002G004082P02AtanDown ^ 2) = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P02AtanDown ^ 2)) = N3.frac (-460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P02AtanH1 = N3.frac (37507346723529892676365848879062351761385712372322471237557107785940593943401776712604658066203) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d5bb0c47149a22e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P02AtanH2 = N3.frac (297636521298834401134243958179388639354486710100258817372660765381801853) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e1995908bf406e5d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-460555440351288035209 : Int) * (297636521298834401134243958179388639354486710100258817372660765381801853 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-137078119131410197875027442742956654845423542624030674198767718128372476224685617664525442277 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P02AtanDown ^ 2)) * q11EdgeS002G004082P02AtanH2) = N3.frac (-137078119131410197875027442742956654845423542624030674198767718128372476224685617664525442277) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-137078119131410197875027442742956654845423542624030674198767718128372476224685617664525442277 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37507346723529892676365848879062351761385712372322471237557107785940593943401776712604658066203 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082P02AtanDown ^ 2)) * q11EdgeS002G004082P02AtanH2)) = N3.frac (37507346723529892676365848879062351761385712372322471237557107785940593943401776712604658066203) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37507346723529892676365848879062351761385712372322471237557107785940593943401776712604658066203 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37507346723529892676365848879062351761385712372322471237557107785940593943401776712604658066203 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082P02AtanDown ^ 2)) * q11EdgeS002G004082P02AtanH2)) = q11EdgeS002G004082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P02AtanDown ^ 2) 1 4 q11EdgeS002G004082P02AtanH2 q11EdgeS002G004082P02AtanH1 q11EdgeS002G004082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_27bd4fba6068561d : q11EdgeS002G004082P02AtanH0 = N3.frac (8515722754320015654198051630828622098896488035380364867170373868862281973999344225263374548490734250271007648833878413) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G004082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P02AtanH0_exact : hsum (-q11EdgeS002G004082P02AtanDown ^ 2) 0 6 = q11EdgeS002G004082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G004082P02AtanDown = N3.frac (21460555453) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21460555453 : Int) * (21460555453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (460555440351288035209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanDown) = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P02AtanDown ^ 2) = (q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanDown) := pow_two q11EdgeS002G004082P02AtanDown
  have hBridge8 : (q11EdgeS002G004082P02AtanDown ^ 2) = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P02AtanDown ^ 2)) = N3.frac (-460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P02AtanH0 = N3.frac (8515722754320015654198051630828622098896488035380364867170373868862281973999344225263374548490734250271007648833878413) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_27bd4fba6068561d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P02AtanH1 = N3.frac (37507346723529892676365848879062351761385712372322471237557107785940593943401776712604658066203) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d5bb0c47149a22e5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-460555440351288035209 : Int) * (37507346723529892676365848879062351761385712372322471237557107785940593943401776712604658066203 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-17274212586663750211127990858729265766093000379808426857178421494682147140520447771027487332780293191177725316941427 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P02AtanDown ^ 2)) * q11EdgeS002G004082P02AtanH1) = N3.frac (-17274212586663750211127990858729265766093000379808426857178421494682147140520447771027487332780293191177725316941427) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-17274212586663750211127990858729265766093000379808426857178421494682147140520447771027487332780293191177725316941427 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8515722754320015654198051630828622098896488035380364867170373868862281973999344225263374548490734250271007648833878413 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082P02AtanDown ^ 2)) * q11EdgeS002G004082P02AtanH1)) = N3.frac (8515722754320015654198051630828622098896488035380364867170373868862281973999344225263374548490734250271007648833878413) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8515722754320015654198051630828622098896488035380364867170373868862281973999344225263374548490734250271007648833878413 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8515722754320015654198051630828622098896488035380364867170373868862281973999344225263374548490734250271007648833878413 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082P02AtanDown ^ 2)) * q11EdgeS002G004082P02AtanH1)) = q11EdgeS002G004082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P02AtanDown ^ 2) 0 5 q11EdgeS002G004082P02AtanH1 q11EdgeS002G004082P02AtanH0 q11EdgeS002G004082P02AtanH1_exact hBridge33
theorem q11EdgeS002G004082P02AtanP0_exact : (q11EdgeS002G004082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G004082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G004082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7ef716cf2588de31 : q11EdgeS002G004082P02AtanP1 = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G004082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P02AtanP1_exact : (q11EdgeS002G004082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G004082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G004082P02AtanP1 = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7ef716cf2588de31
  have hBridge2 : q11EdgeS002G004082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082P02AtanDown = N3.frac (21460555453) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21460555453 : Int) * (21460555453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (460555440351288035209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanDown) = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P02AtanDown ^ 2) = (q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanDown) := pow_two q11EdgeS002G004082P02AtanDown
  have hBridge10 : (q11EdgeS002G004082P02AtanDown ^ 2) = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (460555440351288035209 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (460555440351288035209 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P02AtanP0 * (q11EdgeS002G004082P02AtanDown ^ 2)) = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (460555440351288035209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (460555440351288035209 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P02AtanP0 * (q11EdgeS002G004082P02AtanDown ^ 2)) = q11EdgeS002G004082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P02AtanDown ^ 2) 0 q11EdgeS002G004082P02AtanP0 q11EdgeS002G004082P02AtanP1 q11EdgeS002G004082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_89db6890fb55a58d : q11EdgeS002G004082P02AtanP2 = N3.frac (212111313637168831368236257600999623673681) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G004082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P02AtanP2_exact : (q11EdgeS002G004082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G004082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G004082P02AtanP2 = N3.frac (212111313637168831368236257600999623673681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_89db6890fb55a58d
  have hBridge2 : q11EdgeS002G004082P02AtanP1 = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7ef716cf2588de31
  have hBridge3 : q11EdgeS002G004082P02AtanDown = N3.frac (21460555453) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21460555453 : Int) * (21460555453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (460555440351288035209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanDown) = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P02AtanDown ^ 2) = (q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanDown) := pow_two q11EdgeS002G004082P02AtanDown
  have hBridge10 : (q11EdgeS002G004082P02AtanDown ^ 2) = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (460555440351288035209 : Int) * (460555440351288035209 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (212111313637168831368236257600999623673681 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P02AtanP1 * (q11EdgeS002G004082P02AtanDown ^ 2)) = N3.frac (212111313637168831368236257600999623673681) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (212111313637168831368236257600999623673681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (212111313637168831368236257600999623673681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P02AtanP1 * (q11EdgeS002G004082P02AtanDown ^ 2)) = q11EdgeS002G004082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P02AtanDown ^ 2) 1 q11EdgeS002G004082P02AtanP1 q11EdgeS002G004082P02AtanP2 q11EdgeS002G004082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a0009894e010892b : q11EdgeS002G004082P02AtanP3 = N3.frac (97689019455656458098284857928144088225236919049315801054634329) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G004082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P02AtanP3_exact : (q11EdgeS002G004082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G004082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G004082P02AtanP3 = N3.frac (97689019455656458098284857928144088225236919049315801054634329) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a0009894e010892b
  have hBridge2 : q11EdgeS002G004082P02AtanP2 = N3.frac (212111313637168831368236257600999623673681) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_89db6890fb55a58d
  have hBridge3 : q11EdgeS002G004082P02AtanDown = N3.frac (21460555453) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21460555453 : Int) * (21460555453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (460555440351288035209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanDown) = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P02AtanDown ^ 2) = (q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanDown) := pow_two q11EdgeS002G004082P02AtanDown
  have hBridge10 : (q11EdgeS002G004082P02AtanDown ^ 2) = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (212111313637168831368236257600999623673681 : Int) * (460555440351288035209 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (97689019455656458098284857928144088225236919049315801054634329 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P02AtanP2 * (q11EdgeS002G004082P02AtanDown ^ 2)) = N3.frac (97689019455656458098284857928144088225236919049315801054634329) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97689019455656458098284857928144088225236919049315801054634329 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (97689019455656458098284857928144088225236919049315801054634329 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P02AtanP2 * (q11EdgeS002G004082P02AtanDown ^ 2)) = q11EdgeS002G004082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P02AtanDown ^ 2) 2 q11EdgeS002G004082P02AtanP2 q11EdgeS002G004082P02AtanP3 q11EdgeS002G004082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e4a9197879c58d0d : q11EdgeS002G004082P02AtanP4 = N3.frac (44991209372885404254368477855072413290346251613494249595032309359940183498372089761) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G004082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P02AtanP4_exact : (q11EdgeS002G004082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G004082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G004082P02AtanP4 = N3.frac (44991209372885404254368477855072413290346251613494249595032309359940183498372089761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e4a9197879c58d0d
  have hBridge2 : q11EdgeS002G004082P02AtanP3 = N3.frac (97689019455656458098284857928144088225236919049315801054634329) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a0009894e010892b
  have hBridge3 : q11EdgeS002G004082P02AtanDown = N3.frac (21460555453) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21460555453 : Int) * (21460555453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (460555440351288035209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanDown) = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P02AtanDown ^ 2) = (q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanDown) := pow_two q11EdgeS002G004082P02AtanDown
  have hBridge10 : (q11EdgeS002G004082P02AtanDown ^ 2) = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97689019455656458098284857928144088225236919049315801054634329 : Int) * (460555440351288035209 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (44991209372885404254368477855072413290346251613494249595032309359940183498372089761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P02AtanP3 * (q11EdgeS002G004082P02AtanDown ^ 2)) = N3.frac (44991209372885404254368477855072413290346251613494249595032309359940183498372089761) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44991209372885404254368477855072413290346251613494249595032309359940183498372089761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (44991209372885404254368477855072413290346251613494249595032309359940183498372089761 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P02AtanP3 * (q11EdgeS002G004082P02AtanDown ^ 2)) = q11EdgeS002G004082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P02AtanDown ^ 2) 3 q11EdgeS002G004082P02AtanP3 q11EdgeS002G004082P02AtanP4 q11EdgeS002G004082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_47385856129dd83b : q11EdgeS002G004082P02AtanP5 = N3.frac (20720946244666234968226204940303923775609680383387307636312268062742113466700744518506905302145076395049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G004082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P02AtanP5_exact : (q11EdgeS002G004082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G004082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G004082P02AtanP5 = N3.frac (20720946244666234968226204940303923775609680383387307636312268062742113466700744518506905302145076395049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_47385856129dd83b
  have hBridge2 : q11EdgeS002G004082P02AtanP4 = N3.frac (44991209372885404254368477855072413290346251613494249595032309359940183498372089761) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e4a9197879c58d0d
  have hBridge3 : q11EdgeS002G004082P02AtanDown = N3.frac (21460555453) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21460555453 : Int) * (21460555453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (460555440351288035209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanDown) = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P02AtanDown ^ 2) = (q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanDown) := pow_two q11EdgeS002G004082P02AtanDown
  have hBridge10 : (q11EdgeS002G004082P02AtanDown ^ 2) = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44991209372885404254368477855072413290346251613494249595032309359940183498372089761 : Int) * (460555440351288035209 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (20720946244666234968226204940303923775609680383387307636312268062742113466700744518506905302145076395049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P02AtanP4 * (q11EdgeS002G004082P02AtanDown ^ 2)) = N3.frac (20720946244666234968226204940303923775609680383387307636312268062742113466700744518506905302145076395049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20720946244666234968226204940303923775609680383387307636312268062742113466700744518506905302145076395049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (20720946244666234968226204940303923775609680383387307636312268062742113466700744518506905302145076395049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P02AtanP4 * (q11EdgeS002G004082P02AtanDown ^ 2)) = q11EdgeS002G004082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P02AtanDown ^ 2) 4 q11EdgeS002G004082P02AtanP4 q11EdgeS002G004082P02AtanP5 q11EdgeS002G004082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_78beb0aa12709129 : q11EdgeS002G004082P02AtanP6 = N3.frac (9543144522207625992894914513783561425548312135677535776817753738662720264329484516625980103951526104844974396449967905280241) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G004082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P02AtanP6_exact : (q11EdgeS002G004082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G004082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G004082P02AtanP6 = N3.frac (9543144522207625992894914513783561425548312135677535776817753738662720264329484516625980103951526104844974396449967905280241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_78beb0aa12709129
  have hBridge2 : q11EdgeS002G004082P02AtanP5 = N3.frac (20720946244666234968226204940303923775609680383387307636312268062742113466700744518506905302145076395049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_47385856129dd83b
  have hBridge3 : q11EdgeS002G004082P02AtanDown = N3.frac (21460555453) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21460555453 : Int) * (21460555453 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (460555440351288035209 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanDown) = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P02AtanDown ^ 2) = (q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanDown) := pow_two q11EdgeS002G004082P02AtanDown
  have hBridge10 : (q11EdgeS002G004082P02AtanDown ^ 2) = N3.frac (460555440351288035209) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20720946244666234968226204940303923775609680383387307636312268062742113466700744518506905302145076395049 : Int) * (460555440351288035209 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (9543144522207625992894914513783561425548312135677535776817753738662720264329484516625980103951526104844974396449967905280241 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P02AtanP5 * (q11EdgeS002G004082P02AtanDown ^ 2)) = N3.frac (9543144522207625992894914513783561425548312135677535776817753738662720264329484516625980103951526104844974396449967905280241) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9543144522207625992894914513783561425548312135677535776817753738662720264329484516625980103951526104844974396449967905280241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (9543144522207625992894914513783561425548312135677535776817753738662720264329484516625980103951526104844974396449967905280241 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P02AtanP5 * (q11EdgeS002G004082P02AtanDown ^ 2)) = q11EdgeS002G004082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P02AtanDown ^ 2) 5 q11EdgeS002G004082P02AtanP5 q11EdgeS002G004082P02AtanP6 q11EdgeS002G004082P02AtanP5_exact hBridge19
def q11EdgeS002G004082P02AtanSeries : QI := ⟨((179508697151120172764131300823507933516591135936314790047566956753534858995824141569497998338359760811664797426085457545347633530135983160307752191428907 : Rat) / (45045 * 2 ^ 494)), ((179508697153216980857821368787671636173968994942616208435659993789229876447871388403205945478720270928199607726131919832104379590793030757114808740837077 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G004082P02AtanShifted : QI := ⟨((179508697151120172764131300823507933516591135936314790047566956753534858995824141569497998338359760811664797426085457545347633530135983160307752191428907 : Rat) / (45045 * 2 ^ 494)), ((179508697153216980857821368787671636173968994942616208435659993789229876447871388403205945478720270928199607726131919832104379590793030757114808740837077 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G004082P02AtanPositive : QI := ⟨((65602413763642037667283153139425218061852548260388323139845008750026064947004094024980330159175627283889649321289684794797781664367487128262427437416486893127813696063 : Rat) / (859165191650390625 * 2 ^ 494)), ((65602413763682031108010569937709833793910210159082148979571918022429940054811729718451988493692604198915900507942784853277907390028610154630062739890887269701148603841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G004082P02AtanValue : QI := ⟨((1641440383495 : Rat) / 1099511627776), ((1641440383497 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_834252fd841b632a : q11EdgeS002G004082P02AtanSeries.lo = N3.frac (179508697151120172764131300823507933516591135936314790047566956753534858995824141569497998338359760811664797426085457545347633530135983160307752191428907) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G004082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c28b921063a02e5 : q11EdgeS002G004082P02AtanSeries.hi = N3.frac (179508697153216980857821368787671636173968994942616208435659993789229876447871388403205945478720270928199607726131919832104379590793030757114808740837077) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G004082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P02AtanSeries_exact : atser q11EdgeS002G004082P02AtanRatio = q11EdgeS002G004082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G004082P02AtanRatio q11EdgeS002G004082P02AtanDown q11EdgeS002G004082P02AtanUp q11EdgeS002G004082P02AtanH0 q11EdgeS002G004082P02AtanP6 q11EdgeS002G004082P02AtanSeries
    q11EdgeS002G004082P02AtanDown_exact q11EdgeS002G004082P02AtanUp_exact q11EdgeS002G004082P02AtanH0_exact q11EdgeS002G004082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P02AtanDown = N3.frac (21460555453) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G004082P02AtanUp = N3.frac (85842221813) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G004082P02AtanH0 = N3.frac (8515722754320015654198051630828622098896488035380364867170373868862281973999344225263374548490734250271007648833878413) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_27bd4fba6068561d
  have hBridge7 : q11EdgeS002G004082P02AtanP6 = N3.frac (9543144522207625992894914513783561425548312135677535776817753738662720264329484516625980103951526104844974396449967905280241) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_78beb0aa12709129
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (21460555453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21460555453 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G004082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (21460555453 : Int) * (8515722754320015654198051630828622098896488035380364867170373868862281973999344225263374548490734250271007648833878413 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (182752140391458591254745359267954728892949331590231346179282787611461152323135230931899973027794239834627339925986598467246136089 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanH0) = N3.frac (182752140391458591254745359267954728892949331590231346179282787611461152323135230931899973027794239834627339925986598467246136089) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21460555453 : Int) * (9543144522207625992894914513783561425548312135677535776817753738662720264329484516625980103951526104844974396449967905280241 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (204801182214829947600005496924746652812811283518260616264788835983469378296469720331956746481326430397002665003379742571336863485704173 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanP6) = N3.frac (204801182214829947600005496924746652812811283518260616264788835983469378296469720331956746481326430397002665003379742571336863485704173) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (204801182214829947600005496924746652812811283518260616264788835983469378296469720331956746481326430397002665003379742571336863485704173 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (204801182214829947600005496924746652812811283518260616264788835983469378296469720331956746481326430397002665003379742571336863485704173 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanP6) / (13 : Rat)) = N3.frac (204801182214829947600005496924746652812811283518260616264788835983469378296469720331956746481326430397002665003379742571336863485704173) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((182752140391458591254745359267954728892949331590231346179282787611461152323135230931899973027794239834627339925986598467246136089 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (204801182214829947600005496924746652812811283518260616264788835983469378296469720331956746481326430397002665003379742571336863485704173 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (179508697151120172764131300823507933516591135936314790047566956753534858995824141569497998338359760811664797426085457545347633530135983160307752191428907 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanH0) - ((q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanP6) / (13 : Rat))) = N3.frac (179508697151120172764131300823507933516591135936314790047566956753534858995824141569497998338359760811664797426085457545347633530135983160307752191428907) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((182752140391458591254745359267954728892949331590231346179282787611461152323135230931899973027794239834627339925986598467246136089 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (204801182214829947600005496924746652812811283518260616264788835983469378296469720331956746481326430397002665003379742571336863485704173 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (179508697151121592036324049595044801554684824430618782829761738299605573982457507012289592873521661271917913018248108773816106951752002524771708121347797 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanH0) + ((q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanP6) / (13 : Rat))) = N3.frac (179508697151121592036324049595044801554684824430618782829761738299605573982457507012289592873521661271917913018248108773816106951752002524771708121347797) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((85842221813 : Int) * 274877906944 - (21460555453 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G004082P02AtanUp - q11EdgeS002G004082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((179508697151121592036324049595044801554684824430618782829761738299605573982457507012289592873521661271917913018248108773816106951752002524771708121347797 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (179508697153216980857821368787671636173968994942616208435659993789229876447871388403205945478720270928199607726131919832104379590793030757114808740837077 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanH0) + ((q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G004082P02AtanUp - q11EdgeS002G004082P02AtanDown)) = N3.frac (179508697153216980857821368787671636173968994942616208435659993789229876447871388403205945478720270928199607726131919832104379590793030757114808740837077) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G004082P02AtanSeries.lo = N3.frac (179508697151120172764131300823507933516591135936314790047566956753534858995824141569497998338359760811664797426085457545347633530135983160307752191428907) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_834252fd841b632a
  have hBridge52 : q11EdgeS002G004082P02AtanSeries.hi = N3.frac (179508697153216980857821368787671636173968994942616208435659993789229876447871388403205945478720270928199607726131919832104379590793030757114808740837077) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4c28b921063a02e5
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (179508697151120172764131300823507933516591135936314790047566956753534858995824141569497998338359760811664797426085457545347633530135983160307752191428907 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (179508697151120172764131300823507933516591135936314790047566956753534858995824141569497998338359760811664797426085457545347633530135983160307752191428907 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanH0) - ((q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanP6) / (13 : Rat))) = q11EdgeS002G004082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (179508697153216980857821368787671636173968994942616208435659993789229876447871388403205945478720270928199607726131919832104379590793030757114808740837077 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (179508697153216980857821368787671636173968994942616208435659993789229876447871388403205945478720270928199607726131919832104379590793030757114808740837077 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanH0) + ((q11EdgeS002G004082P02AtanDown * q11EdgeS002G004082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G004082P02AtanUp - q11EdgeS002G004082P02AtanDown)) = q11EdgeS002G004082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7e9101690adf474d : q11EdgeS002G004082P02AtanShifted.lo = N3.frac (179508697151120172764131300823507933516591135936314790047566956753534858995824141569497998338359760811664797426085457545347633530135983160307752191428907) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G004082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5374cb0c536609b1 : q11EdgeS002G004082P02AtanShifted.hi = N3.frac (179508697153216980857821368787671636173968994942616208435659993789229876447871388403205945478720270928199607726131919832104379590793030757114808740837077) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G004082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P02AtanShifted_exact : atanS q11EdgeS002G004082P02AtanReduced = q11EdgeS002G004082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G004082P02AtanReduced q11EdgeS002G004082P02AtanRatio q11EdgeS002G004082P02AtanIndex q11EdgeS002G004082P02AtanSeries q11EdgeS002G004082P02AtanShifted
    q11EdgeS002G004082P02AtanIndex_exact q11EdgeS002G004082P02AtanRatio_exact q11EdgeS002G004082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P02AtanSeries.lo = N3.frac (179508697151120172764131300823507933516591135936314790047566956753534858995824141569497998338359760811664797426085457545347633530135983160307752191428907) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_834252fd841b632a
  have hBridge5 : q11EdgeS002G004082P02AtanSeries.hi = N3.frac (179508697153216980857821368787671636173968994942616208435659993789229876447871388403205945478720270928199607726131919832104379590793030757114808740837077) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4c28b921063a02e5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (179508697151120172764131300823507933516591135936314790047566956753534858995824141569497998338359760811664797426085457545347633530135983160307752191428907 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (179508697151120172764131300823507933516591135936314790047566956753534858995824141569497998338359760811664797426085457545347633530135983160307752191428907 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G004082P02AtanSeries.lo) = N3.frac (179508697151120172764131300823507933516591135936314790047566956753534858995824141569497998338359760811664797426085457545347633530135983160307752191428907) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (179508697153216980857821368787671636173968994942616208435659993789229876447871388403205945478720270928199607726131919832104379590793030757114808740837077 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (179508697153216980857821368787671636173968994942616208435659993789229876447871388403205945478720270928199607726131919832104379590793030757114808740837077 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G004082P02AtanSeries.hi) = N3.frac (179508697153216980857821368787671636173968994942616208435659993789229876447871388403205945478720270928199607726131919832104379590793030757114808740837077) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G004082P02AtanShifted.lo = N3.frac (179508697151120172764131300823507933516591135936314790047566956753534858995824141569497998338359760811664797426085457545347633530135983160307752191428907) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7e9101690adf474d
  have hBridge17 : q11EdgeS002G004082P02AtanShifted.hi = N3.frac (179508697153216980857821368787671636173968994942616208435659993789229876447871388403205945478720270928199607726131919832104379590793030757114808740837077) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5374cb0c536609b1
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (179508697151120172764131300823507933516591135936314790047566956753534858995824141569497998338359760811664797426085457545347633530135983160307752191428907 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (179508697151120172764131300823507933516591135936314790047566956753534858995824141569497998338359760811664797426085457545347633530135983160307752191428907 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G004082P02AtanSeries.lo) = q11EdgeS002G004082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (179508697153216980857821368787671636173968994942616208435659993789229876447871388403205945478720270928199607726131919832104379590793030757114808740837077 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (179508697153216980857821368787671636173968994942616208435659993789229876447871388403205945478720270928199607726131919832104379590793030757114808740837077 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G004082P02AtanSeries.hi) = q11EdgeS002G004082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G004082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_02c622357346f2e8 : q11EdgeS002G004082P02AtanPositive.lo = N3.frac (65602413763642037667283153139425218061852548260388323139845008750026064947004094024980330159175627283889649321289684794797781664367487128262427437416486893127813696063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G004082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd6e5aeebe3cfa0e : q11EdgeS002G004082P02AtanPositive.hi = N3.frac (65602413763682031108010569937709833793910210159082148979571918022429940054811729718451988493692604198915900507942784853277907390028610154630062739890887269701148603841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G004082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P02AtanPositive_exact : atanP q11EdgeS002G004082P02AtanMagnitude = q11EdgeS002G004082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G004082P02AtanMagnitude q11EdgeS002G004082P02AtanReduced q11EdgeS002G004082P02AtanShifted q11EdgeS002G004082P02AtanPositive
    q11EdgeS002G004082P02AtanReduced_exact q11EdgeS002G004082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P02AtanMagnitude = N3.frac (380732243465753990261) (29724925930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt7 : (1 : Int) * 29724925930000000000 < (380732243465753990261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 351007317535753990260 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G004082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G004082P02AtanShifted.lo = N3.frac (179508697151120172764131300823507933516591135936314790047566956753534858995824141569497998338359760811664797426085457545347633530135983160307752191428907) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7e9101690adf474d
  have hBridge24 : q11EdgeS002G004082P02AtanShifted.hi = N3.frac (179508697153216980857821368787671636173968994942616208435659993789229876447871388403205945478720270928199607726131919832104379590793030757114808740837077) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5374cb0c536609b1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (179508697153216980857821368787671636173968994942616208435659993789229876447871388403205945478720270928199607726131919832104379590793030757114808740837077 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65602413763642037667283153139425218061852548260388323139845008750026064947004094024980330159175627283889649321289684794797781664367487128262427437416486893127813696063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082P02AtanShifted.hi) = N3.frac (65602413763642037667283153139425218061852548260388323139845008750026064947004094024980330159175627283889649321289684794797781664367487128262427437416486893127813696063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (179508697151120172764131300823507933516591135936314790047566956753534858995824141569497998338359760811664797426085457545347633530135983160307752191428907 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65602413763682031108010569937709833793910210159082148979571918022429940054811729718451988493692604198915900507942784853277907390028610154630062739890887269701148603841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082P02AtanShifted.lo) = N3.frac (65602413763682031108010569937709833793910210159082148979571918022429940054811729718451988493692604198915900507942784853277907390028610154630062739890887269701148603841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G004082P02AtanPositive.lo = N3.frac (65602413763642037667283153139425218061852548260388323139845008750026064947004094024980330159175627283889649321289684794797781664367487128262427437416486893127813696063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_02c622357346f2e8
  have hBridge46 : q11EdgeS002G004082P02AtanPositive.hi = N3.frac (65602413763682031108010569937709833793910210159082148979571918022429940054811729718451988493692604198915900507942784853277907390028610154630062739890887269701148603841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bd6e5aeebe3cfa0e
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (65602413763642037667283153139425218061852548260388323139845008750026064947004094024980330159175627283889649321289684794797781664367487128262427437416486893127813696063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65602413763642037667283153139425218061852548260388323139845008750026064947004094024980330159175627283889649321289684794797781664367487128262427437416486893127813696063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082P02AtanShifted.hi) = q11EdgeS002G004082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (65602413763682031108010569937709833793910210159082148979571918022429940054811729718451988493692604198915900507942784853277907390028610154630062739890887269701148603841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65602413763682031108010569937709833793910210159082148979571918022429940054811729718451988493692604198915900507942784853277907390028610154630062739890887269701148603841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082P02AtanShifted.lo) = q11EdgeS002G004082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G004082P02AtanValue_exact : atanI q11EdgeS002G004082P02AtanArgument = q11EdgeS002G004082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G004082P02AtanArgument q11EdgeS002G004082P02AtanMagnitude q11EdgeS002G004082P02AtanPositive q11EdgeS002G004082P02AtanValue
    q11EdgeS002G004082P02AtanMagnitude_exact q11EdgeS002G004082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P02AtanArgument = N3.frac (380732243465753990261) (29724925930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt7 : (0 : Int) * 29724925930000000000 ≤ (380732243465753990261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380732243465753990261 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G004082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082P02AtanPositive.lo = N3.frac (65602413763642037667283153139425218061852548260388323139845008750026064947004094024980330159175627283889649321289684794797781664367487128262427437416486893127813696063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_02c622357346f2e8
  have hBridge10 : q11EdgeS002G004082P02AtanPositive.hi = N3.frac (65602413763682031108010569937709833793910210159082148979571918022429940054811729718451988493692604198915900507942784853277907390028610154630062739890887269701148603841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bd6e5aeebe3cfa0e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1641440383495 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (65602413763642037667283153139425218061852548260388323139845008750026064947004094024980330159175627283889649321289684794797781664367487128262427437416486893127813696063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32295066861878072532967465947865488784245997309042883612505217513426309832571753627428442535967020384698232332570477742712493249959221303976300850331384978296052645888 rfl
  have hInt13 : (65602413763642037667283153139425218061852548260388323139845008750026064947004094024980330159175627283889649321289684794797781664367487128262427437416486893127813696063 : Int) * 1099511627776 < ((1641440383495 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11648421715929386861590048807144878791518253733564499353260634126050212034658353359546303842937665815581268952543197672389211145188760199655524455268615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G004082P02AtanPositive.lo) = N3.frac (1641440383495) 1099511627776 := root129_rdn_cert (1641440383495 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1641440383497 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (65602413763682031108010569937709833793910210159082148979571918022429940054811729718451988493692604198915900507942784853277907390028610154630062739890887269701148603841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 32324831398635630531934039286232821333985003545619602056991882149730795976363278547332110704190610192420381783540631494405381336485299827894554160426226466087675887615 rfl
  have hInt17 : (65602413763682031108010569937709833793910210159082148979571918022429940054811729718451988493692604198915900507942784853277907390028610154630062739890887269701148603841 : Int) * 1099511627776 ≤ (1641440383497 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11618657179171828862623475468777546241779247496987780908773969489745725890866828439642635674714076007859119501573043920696323058662681675737271145173773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G004082P02AtanPositive.hi) = N3.frac (1641440383497) 1099511627776 := root129_rup_cert (1641440383497 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G004082P02AtanValue.lo = N3.frac (1641440383495) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G004082P02AtanValue.hi = N3.frac (1641440383497) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1641440383495 : Int) * 1099511627776 = (1641440383495 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G004082P02AtanPositive.lo) = q11EdgeS002G004082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1641440383497 : Int) * 1099511627776 = (1641440383497 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G004082P02AtanPositive.hi) = q11EdgeS002G004082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G004082P02 : EV := ⟨⟨((-501970772623 : Rat) / 1099511627776), ((-501970772619 : Rat) / 1099511627776)⟩, ⟨((176640410155 : Rat) / 274877906944), ((706561640621 : Rat) / 1099511627776)⟩, ⟨((1641440383495 : Rat) / 1099511627776), ((1641440383497 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G004082P02AtU_exact : edge q11EdgeS002G004082P02U q11EdgeS002G004082Y = q11EdgeS002G004082P02 := by
  refine q11Edge082_exact q11EdgeS002G004082P02U q11EdgeS002G004082Y q11EdgeS002G004082P02LogArgument q11EdgeS002G004082P02AtanArgument q11EdgeS002G004082P02LogValue q11EdgeS002G004082P02AtanValue q11EdgeS002G004082P02
    q11EdgeS002G004082P02LogArgument_exact q11EdgeS002G004082P02AtanArgument_exact q11EdgeS002G004082P02LogValue_exact q11EdgeS002G004082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P02U = N3.frac (380732243465753990261) (200842443147102445000) := rfl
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
  have hInt18 : (0 : Int) * 200842443147102445000 ≤ (380732243465753990261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380732243465753990261 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G004082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40168488629420489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40168488629420488 rfl
  have hInt22 : (0 : Int) * 40168488629420489 ≤ (5944985186000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5944985186000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G004082P02LogValue.lo = N3.frac (176640410155) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G004082P02LogValue.hi = N3.frac (706561640621) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (176640410155 : Int) * (274877906944 : Int) = (176640410155 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P02LogValue.lo) = N3.frac (176640410155) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (706561640621 : Int) * (1099511627776 : Int) = (706561640621 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P02LogValue.hi) = N3.frac (706561640621) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G004082P02AtanValue.lo = N3.frac (1641440383495) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G004082P02AtanValue.hi = N3.frac (1641440383497) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((176640410155 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-98237496789 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P02LogValue.lo) - (1 : Rat)) = N3.frac (-98237496789) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (55207150397794836379944878080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (380732243465753990261 : Int) * (-98237496789 : Int) * (55207150397794836379944878080000 : Int) = (-37402182544935773849728924771929 : Int) * 200842443147102445000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P02LogValue.lo) - (1 : Rat))) = N3.frac (-37402182544935773849728924771929) (55207150397794836379944878080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5944985186000000 : Int) * (1641440383495 : Int) * (345044689986217727374655488 : Int) = (76237021590468233633359375 : Int) * 40168488629420489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G004082Y * q11EdgeS002G004082P02AtanValue.lo) = N3.frac (76237021590468233633359375) (345044689986217727374655488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (55207150397794836379944878080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (55207150397794836379944878080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-37402182544935773849728924771929 : Int) * 345044689986217727374655488 + (76237021590468233633359375 : Int) * 55207150397794836379944878080000) * (55207150397794836379944878080000 : Int) = (-25204259090460856468391424771929 : Int) * 55207150397794836379944878080000 * 345044689986217727374655488 := rfl
  have hBridge57 : ((q11EdgeS002G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P02AtanValue.lo)) = N3.frac (-25204259090460856468391424771929) (55207150397794836379944878080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((706561640621 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-392949987155 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P02LogValue.hi) - (1 : Rat)) = N3.frac (-392949987155) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (44165720318235869103955902464000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (380732243465753990261 : Int) * (-392949987155 : Int) * (44165720318235869103955902464000 : Int) = (-29921746035872472631089989019491 : Int) * 200842443147102445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P02LogValue.hi) - (1 : Rat))) = N3.frac (-29921746035872472631089989019491) (44165720318235869103955902464000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5944985186000000 : Int) * (1641440383497 : Int) * (345044689986217727374655488 : Int) = (76237021590561124026890625 : Int) * 40168488629420489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G004082Y * q11EdgeS002G004082P02AtanValue.hi) = N3.frac (76237021590561124026890625) (345044689986217727374655488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (44165720318235869103955902464000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (44165720318235869103955902464000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-29921746035872472631089989019491 : Int) * 345044689986217727374655488 + (76237021590561124026890625 : Int) * 44165720318235869103955902464000) * (44165720318235869103955902464000 : Int) = (-20163407272280648755647989019491 : Int) * 44165720318235869103955902464000 * 345044689986217727374655488 := rfl
  have hBridge77 : ((q11EdgeS002G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P02AtanValue.hi)) = N3.frac (-20163407272280648755647989019491) (44165720318235869103955902464000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (55207150397794836379944878080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-501970772623 : Int) * 55207150397794836379944878080000 ≤ (-25204259090460856468391424771929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54574283508644688665632462340096 rfl
  have hInt80 : (-25204259090460856468391424771929 : Int) * 1099511627776 < ((-501970772623 : Int)+1) * 55207150397794836379944878080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 632866889150147714312415739903 rfl
  have hBridge81 : (rdn ((q11EdgeS002G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P02AtanValue.lo))) = N3.frac (-501970772623) 1099511627776 := root129_rdn_cert (-501970772623 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (44165720318235869103955902464000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-501970772619 : Int)-1) * 44165720318235869103955902464000 < (-20163407272280648755647989019491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7959332282102177781918134697983 rfl
  have hInt84 : (-20163407272280648755647989019491 : Int) * 1099511627776 ≤ (-501970772619 : Int) * 44165720318235869103955902464000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36206388036133691322037767766016 rfl
  have hBridge85 : (rup ((q11EdgeS002G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P02AtanValue.hi))) = N3.frac (-501970772619) 1099511627776 := root129_rup_cert (-501970772619 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G004082P02.g.lo = N3.frac (-501970772623) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-501970772623 : Int) * 1099511627776 = (-501970772623 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P02AtanValue.lo))) = q11EdgeS002G004082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G004082P02.g.hi = N3.frac (-501970772619) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-501970772619 : Int) * 1099511627776 = (-501970772619 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P02AtanValue.hi))) = q11EdgeS002G004082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G004082P02.l.lo = N3.frac (176640410155) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (176640410155 : Int) * 274877906944 = (176640410155 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P02LogValue.lo) = q11EdgeS002G004082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G004082P02.l.hi = N3.frac (706561640621) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (706561640621 : Int) * 1099511627776 = (706561640621 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P02LogValue.hi) = q11EdgeS002G004082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G004082P02.a.lo = N3.frac (1641440383495) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1641440383495 : Int) * 1099511627776 = (1641440383495 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G004082P02AtanValue.lo = q11EdgeS002G004082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G004082P02.a.hi = N3.frac (1641440383497) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1641440383497 : Int) * 1099511627776 = (1641440383497 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G004082P02AtanValue.hi = q11EdgeS002G004082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G004082P02_exact : edge (q11EdgeS002G004082X - pinnedEdge 2) q11EdgeS002G004082Y = q11EdgeS002G004082P02 := by
  rw [q11EdgeS002G004082P02U_exact]
  exact q11EdgeS002G004082P02AtU_exact

end Li2Lean.P0.Q11Data
end
