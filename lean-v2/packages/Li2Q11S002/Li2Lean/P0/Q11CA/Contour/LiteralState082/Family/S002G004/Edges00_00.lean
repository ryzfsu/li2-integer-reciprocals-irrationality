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
def q11EdgeS002G004082P00U : Rat := ((430942854252529601511 : Rat) / 200842443147102445000)
def q11EdgeS002G004082P00LogArgument : Rat := ((186595314852860956817937304427304453483121 : Rat) / 40337686969297077871785399324978025000000)
def q11EdgeS002G004082P00AtanArgument : Rat := ((430942854252529601511 : Rat) / 29724925930000000000)
theorem q11EdgeS002G004082P00U_exact : q11EdgeS002G004082X - pinnedEdge 0 = q11EdgeS002G004082P00U := by
  have hBridge1 : q11EdgeS002G004082X = N3.frac (481153465039305212761) (200842443147102445000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481153465039305212761 : Int) * 32 - (8 : Int) * 200842443147102445000) * (200842443147102445000 : Int) = (430942854252529601511 : Int) * 200842443147102445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G004082X - pinnedEdge 0) = N3.frac (430942854252529601511) (200842443147102445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G004082P00U = N3.frac (430942854252529601511) (200842443147102445000) := rfl
  have hInt9 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (430942854252529601511 : Int) * 200842443147102445000 = (430942854252529601511 : Int) * 200842443147102445000 := rfl
  have hBridge12 : (q11EdgeS002G004082X - pinnedEdge 0) = q11EdgeS002G004082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G004082P00LogArgument_exact : q11EdgeS002G004082P00U ^ 2 + q11EdgeS002G004082Y ^ 2 = q11EdgeS002G004082P00LogArgument := by
  have hBridge1 : q11EdgeS002G004082P00U = N3.frac (430942854252529601511) (200842443147102445000) := rfl
  have hInt2 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (430942854252529601511 : Int) * (430942854252529601511 : Int) * (40337686969297077871785399324978025000000 : Int) = (185711743631316970453037304427304453483121 : Int) * 200842443147102445000 * 200842443147102445000 := rfl
  have hBridge6 : (q11EdgeS002G004082P00U * q11EdgeS002G004082P00U) = N3.frac (185711743631316970453037304427304453483121) (40337686969297077871785399324978025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P00U ^ 2) = (q11EdgeS002G004082P00U * q11EdgeS002G004082P00U) := pow_two q11EdgeS002G004082P00U
  have hBridge8 : (q11EdgeS002G004082P00U ^ 2) = N3.frac (185711743631316970453037304427304453483121) (40337686969297077871785399324978025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((185711743631316970453037304427304453483121 : Int) * 1613507478771883114871415972999121 + (35342848861759454596000000000000 : Int) * 40337686969297077871785399324978025000000) * (40337686969297077871785399324978025000000 : Int) = (186595314852860956817937304427304453483121 : Int) * 40337686969297077871785399324978025000000 * 1613507478771883114871415972999121 := rfl
  have hBridge21 : ((q11EdgeS002G004082P00U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = N3.frac (186595314852860956817937304427304453483121) (40337686969297077871785399324978025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G004082P00LogArgument = N3.frac (186595314852860956817937304427304453483121) (40337686969297077871785399324978025000000) := rfl
  have hInt23 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186595314852860956817937304427304453483121 : Int) * 40337686969297077871785399324978025000000 = (186595314852860956817937304427304453483121 : Int) * 40337686969297077871785399324978025000000 := rfl
  have hBridge26 : ((q11EdgeS002G004082P00U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = q11EdgeS002G004082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G004082P00AtanArgument_exact : q11EdgeS002G004082P00U / q11EdgeS002G004082Y = q11EdgeS002G004082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G004082P00U = N3.frac (430942854252529601511) (200842443147102445000) := rfl
  have hBridge2 : q11EdgeS002G004082Y = N3.frac (5944985186000000) (40168488629420489) := rfl
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5944985186000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (430942854252529601511 : Int) * 40168488629420489 * (29724925930000000000 : Int) = (430942854252529601511 : Int) * 200842443147102445000 * (5944985186000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G004082P00U / q11EdgeS002G004082Y) = N3.frac (430942854252529601511) (29724925930000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G004082P00AtanArgument = N3.frac (430942854252529601511) (29724925930000000000) := rfl
  have hInt10 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (430942854252529601511 : Int) * 29724925930000000000 = (430942854252529601511 : Int) * 29724925930000000000 := rfl
  have hBridge13 : (q11EdgeS002G004082P00U / q11EdgeS002G004082Y) = q11EdgeS002G004082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G004082P00LogK : Int := 2
def q11EdgeS002G004082P00LogDown : Rat := ((635769344327 : Rat) / 549755813888)
def q11EdgeS002G004082P00LogUp : Rat := ((1271538688655 : Rat) / 1099511627776)
def q11EdgeS002G004082P00LogY : Rat := ((86013530439 : Rat) / 1185525158215)
theorem q11EdgeS002G004082P00LogK_exact : logRed q11EdgeS002G004082P00LogArgument = q11EdgeS002G004082P00LogK := by
  have hBridge1 : q11EdgeS002G004082P00LogArgument = N3.frac (186595314852860956817937304427304453483121) (40337686969297077871785399324978025000000) := rfl
  have hInt2 : (40337686969297077871785399324978025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (18566028438145958337756403602939088283281 : Int) * 186595314852860956817937304427304453483121 + (-85883306214852723577308797114809242537792 : Int) * 40337686969297077871785399324978025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G004082P00LogArgument.num = (186595314852860956817937304427304453483121 : Int) ∧ q11EdgeS002G004082P00LogArgument.den = (40337686969297077871785399324978025000000 : Nat) := N3.canonical hInt2 (18566028438145958337756403602939088283281) (-85883306214852723577308797114809242537792) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 186595314852860956817937304427304453483121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (186595314852860956817937304427304453483121 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 186595314852860956817937304427304453483121 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (186595314852860956817937304427304453483121 : Int) * 1 * (322701495754376622974283194599824200000000 : Int) = (186595314852860956817937304427304453483121 : Int) * 40337686969297077871785399324978025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G004082P00LogArgument / pow2z (3 : Int)) = N3.frac (186595314852860956817937304427304453483121) (322701495754376622974283194599824200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (186595314852860956817937304427304453483121 : Int) * 3 ≤ (4 : Int) * 322701495754376622974283194599824200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 731020038458923621443320865117383439550637 rfl
  have hBridge42 : (q11EdgeS002G004082P00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (322701495754376622974283194599824200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322701495754376622974283194599824199999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (186595314852860956817937304427304453483121 : Int) * 3 < (2 : Int) * 322701495754376622974283194599824200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85617046950170375494754475917735039550636 rfl
  have hBridge46 : (q11EdgeS002G004082P00LogArgument / pow2z (3 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G004082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G004082P00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 186595314852860956817937304427304453483121 : Int) - (Nat.log2 40337686969297077871785399324978025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS002G004082P00LogArgument 3 he hBridge42 hBridge46
theorem q11EdgeS002G004082P00LogDown_exact : rdn (q11EdgeS002G004082P00LogArgument / pow2z q11EdgeS002G004082P00LogK) = q11EdgeS002G004082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G004082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G004082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P00LogArgument = N3.frac (186595314852860956817937304427304453483121) (40337686969297077871785399324978025000000) := rfl
  have hInt10 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (161350747877188311487141597299912100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (186595314852860956817937304427304453483121 : Int) * 1 * (161350747877188311487141597299912100000000 : Int) = (186595314852860956817937304427304453483121 : Int) * 40337686969297077871785399324978025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P00LogArgument / pow2z q11EdgeS002G004082P00LogK) = N3.frac (186595314852860956817937304427304453483121) (161350747877188311487141597299912100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (161350747877188311487141597299912100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1271538688654 : Int) * 161350747877188311487141597299912100000000 ≤ (186595314852860956817937304427304453483121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142180732510579652033992325693130250768896 rfl
  have hInt18 : (186595314852860956817937304427304453483121 : Int) * 1099511627776 < ((1271538688654 : Int)+1) * 161350747877188311487141597299912100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19170015366608659453149271606781849231103 rfl
  have hBridge19 : (rdn (q11EdgeS002G004082P00LogArgument / pow2z q11EdgeS002G004082P00LogK)) = N3.frac (1271538688654) 1099511627776 := root129_rdn_cert (1271538688654 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082P00LogDown = N3.frac (635769344327) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1271538688654 : Int) * 549755813888 = (635769344327 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G004082P00LogArgument / pow2z q11EdgeS002G004082P00LogK)) = q11EdgeS002G004082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082P00LogUp_exact : rup (q11EdgeS002G004082P00LogArgument / pow2z q11EdgeS002G004082P00LogK) = q11EdgeS002G004082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G004082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G004082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P00LogArgument = N3.frac (186595314852860956817937304427304453483121) (40337686969297077871785399324978025000000) := rfl
  have hInt10 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (161350747877188311487141597299912100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (186595314852860956817937304427304453483121 : Int) * 1 * (161350747877188311487141597299912100000000 : Int) = (186595314852860956817937304427304453483121 : Int) * 40337686969297077871785399324978025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P00LogArgument / pow2z q11EdgeS002G004082P00LogK) = N3.frac (186595314852860956817937304427304453483121) (161350747877188311487141597299912100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (161350747877188311487141597299912100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1271538688655 : Int)-1) * 161350747877188311487141597299912100000000 < (186595314852860956817937304427304453483121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142180732510579652033992325693130250768895 rfl
  have hInt18 : (186595314852860956817937304427304453483121 : Int) * 1099511627776 ≤ (1271538688655 : Int) * 161350747877188311487141597299912100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19170015366608659453149271606781849231104 rfl
  have hBridge19 : (rup (q11EdgeS002G004082P00LogArgument / pow2z q11EdgeS002G004082P00LogK)) = N3.frac (1271538688655) 1099511627776 := root129_rup_cert (1271538688655 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082P00LogUp = N3.frac (1271538688655) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1271538688655 : Int) * 1099511627776 = (1271538688655 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G004082P00LogArgument / pow2z q11EdgeS002G004082P00LogK)) = q11EdgeS002G004082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082P00LogY_exact : logCoordinate q11EdgeS002G004082P00LogDown = q11EdgeS002G004082P00LogY := by
  have hBridge1 : q11EdgeS002G004082P00LogDown = N3.frac (635769344327) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((635769344327 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (86013530439 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G004082P00LogDown - (1 : Rat)) = N3.frac (86013530439) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((635769344327 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1185525158215 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G004082P00LogDown + (1 : Rat)) = N3.frac (1185525158215) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86013530439 : Int) * 549755813888 * (1185525158215 : Int) = (86013530439 : Int) * 549755813888 * (1185525158215 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G004082P00LogDown - (1 : Rat)) / (q11EdgeS002G004082P00LogDown + (1 : Rat))) = N3.frac (86013530439) (1185525158215) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G004082P00LogDown = ((q11EdgeS002G004082P00LogDown - (1 : Rat)) / (q11EdgeS002G004082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G004082P00LogDown = N3.frac (86013530439) (1185525158215) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G004082P00LogY = N3.frac (86013530439) (1185525158215) := rfl
  have hInt23 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86013530439 : Int) * 1185525158215 = (86013530439 : Int) * 1185525158215 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G004082P00LogDown = q11EdgeS002G004082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G004082P00LogH0 : Rat := ((423021314762886103008121186790106000136477449942232772967266194822866086675002086158747243342054897686432320351654590567132 : Rat) / 422278015196961726764002188512176949630000803908736043102861103157507212004286777226661492494466528202641135421515361328125)
def q11EdgeS002G004082P00LogH1 : Rat := ((301405786958383898365593983694254972206257093284001067191671179553056636664525040244438369874608301 : Rat) / 901359783589260850100540254246645315614539622131956413584815898059079357466436827463165352902734375)
def q11EdgeS002G004082P00LogH2 : Rat := ((42916265982468864921352733813529371276915046918493881153131417362439433952 : Rat) / 213774240938067795771895866124043526966895925436815368430521693637505828125)
def q11EdgeS002G004082P00LogH3 : Rat := ((21818146957095679295195590391254310654804468809687 : Rat) / 152101614429710646050724880965647974744118910798125)
def q11EdgeS002G004082P00LogH4 : Rat := ((15526753855134935617642964 : Rat) / 139141520175309377416636275)
def q11EdgeS002G004082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082P00LogP1 : Rat := ((7398327418580779532721 : Rat) / 1405469900760700781986225)
def q11EdgeS002G004082P00LogP2 : Rat := ((54735248592524141005823309754383623109663841 : Rat) / 1975345641944294104554868583969454217456089750625)
def q11EdgeS002G004082P00LogP3 : Rat := ((404949290424906374331214633766637181321444977544498080515370041361 : Rat) / 2776288843351529815219426832779786064505141888789809979617164852435140625)
def q11EdgeS002G004082P00LogP4 : Rat := ((2995947438485415958966274281862797616112028539073267827480039680603078383378044022873281 : Rat) / 3901990405148315368400607161240888812184154208363447677856345879043633582105787131875174687890625)
def q11EdgeS002G004082P00LogP5 : Rat := ((22165000078773506235735186729435544605085254745143578354613260195960057867604092504606850463013769174976127601 : Rat) / 5484130067493009438493534915742557787402607842970597962374819521526067688367360743203396006421643223410923836643056640625)
def q11EdgeS002G004082P00LogP6 : Rat := ((163983927815635169384344608510117798736183478260339904818818345074985488246042042846168377619793588550473783680776453292438850732321 : Rat) / 7707779741718175257074665836390897826539383880892101822584737505386502001564938052030964703029490391946023025379565486867882653043972363525390625)
theorem q11EdgeS002G004082P00LogH6_exact : hsum (q11EdgeS002G004082P00LogY ^ 2) 6 0 = q11EdgeS002G004082P00LogH6 := by
  have hBridge1 : q11EdgeS002G004082P00LogY = N3.frac (86013530439) (1185525158215) := rfl
  have hInt2 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86013530439 : Int) * (86013530439 : Int) * (1405469900760700781986225 : Int) = (7398327418580779532721 : Int) * 1185525158215 * 1185525158215 := rfl
  have hBridge6 : (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogY) = N3.frac (7398327418580779532721) (1405469900760700781986225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P00LogY ^ 2) = (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogY) := pow_two q11EdgeS002G004082P00LogY
  have hBridge8 : (q11EdgeS002G004082P00LogY ^ 2) = N3.frac (7398327418580779532721) (1405469900760700781986225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G004082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G004082P00LogH5_exact : hsum (q11EdgeS002G004082P00LogY ^ 2) 5 1 = q11EdgeS002G004082P00LogH5 := by
  have hBridge1 : q11EdgeS002G004082P00LogY = N3.frac (86013530439) (1185525158215) := rfl
  have hInt2 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86013530439 : Int) * (86013530439 : Int) * (1405469900760700781986225 : Int) = (7398327418580779532721 : Int) * 1185525158215 * 1185525158215 := rfl
  have hBridge6 : (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogY) = N3.frac (7398327418580779532721) (1405469900760700781986225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P00LogY ^ 2) = (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogY) := pow_two q11EdgeS002G004082P00LogY
  have hBridge8 : (q11EdgeS002G004082P00LogY ^ 2) = N3.frac (7398327418580779532721) (1405469900760700781986225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7398327418580779532721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1405469900760700781986225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G004082P00LogY ^ 2) * q11EdgeS002G004082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082P00LogY ^ 2) * q11EdgeS002G004082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082P00LogY ^ 2) * q11EdgeS002G004082P00LogH6)) = q11EdgeS002G004082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P00LogY ^ 2) 5 0 q11EdgeS002G004082P00LogH6 q11EdgeS002G004082P00LogH5 q11EdgeS002G004082P00LogH6_exact hBridge32
theorem q11EdgeS002G004082P00LogH4_exact : hsum (q11EdgeS002G004082P00LogY ^ 2) 4 2 = q11EdgeS002G004082P00LogH4 := by
  have hBridge1 : q11EdgeS002G004082P00LogY = N3.frac (86013530439) (1185525158215) := rfl
  have hInt2 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86013530439 : Int) * (86013530439 : Int) * (1405469900760700781986225 : Int) = (7398327418580779532721 : Int) * 1185525158215 * 1185525158215 := rfl
  have hBridge6 : (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogY) = N3.frac (7398327418580779532721) (1405469900760700781986225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P00LogY ^ 2) = (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogY) := pow_two q11EdgeS002G004082P00LogY
  have hBridge8 : (q11EdgeS002G004082P00LogY ^ 2) = N3.frac (7398327418580779532721) (1405469900760700781986225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P00LogH4 = N3.frac (15526753855134935617642964) (139141520175309377416636275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15460168908367708601848475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7398327418580779532721 : Int) * (1 : Int) * (15460168908367708601848475 : Int) = (7398327418580779532721 : Int) * 1405469900760700781986225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G004082P00LogY ^ 2) * q11EdgeS002G004082P00LogH5) = N3.frac (7398327418580779532721) (15460168908367708601848475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15460168908367708601848475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139141520175309377416636275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15460168908367708601848475 + (7398327418580779532721 : Int) * 9) * (139141520175309377416636275 : Int) = (15526753855134935617642964 : Int) * 9 * 15460168908367708601848475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082P00LogY ^ 2) * q11EdgeS002G004082P00LogH5)) = N3.frac (15526753855134935617642964) (139141520175309377416636275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139141520175309377416636275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139141520175309377416636275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15526753855134935617642964 : Int) * 139141520175309377416636275 = (15526753855134935617642964 : Int) * 139141520175309377416636275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082P00LogY ^ 2) * q11EdgeS002G004082P00LogH5)) = q11EdgeS002G004082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P00LogY ^ 2) 4 1 q11EdgeS002G004082P00LogH5 q11EdgeS002G004082P00LogH4 q11EdgeS002G004082P00LogH5_exact hBridge32
theorem q11EdgeS002G004082P00LogH3_exact : hsum (q11EdgeS002G004082P00LogY ^ 2) 3 3 = q11EdgeS002G004082P00LogH3 := by
  have hBridge1 : q11EdgeS002G004082P00LogY = N3.frac (86013530439) (1185525158215) := rfl
  have hInt2 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86013530439 : Int) * (86013530439 : Int) * (1405469900760700781986225 : Int) = (7398327418580779532721 : Int) * 1185525158215 * 1185525158215 := rfl
  have hBridge6 : (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogY) = N3.frac (7398327418580779532721) (1405469900760700781986225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P00LogY ^ 2) = (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogY) := pow_two q11EdgeS002G004082P00LogY
  have hBridge8 : (q11EdgeS002G004082P00LogY ^ 2) = N3.frac (7398327418580779532721) (1405469900760700781986225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P00LogH3 = N3.frac (21818146957095679295195590391254310654804468809687) (152101614429710646050724880965647974744118910798125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P00LogH4 = N3.frac (15526753855134935617642964) (139141520175309377416636275) := rfl
  have hInt19 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139141520175309377416636275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21728802061387235150103554423663996392016987256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7398327418580779532721 : Int) * (15526753855134935617642964 : Int) * (21728802061387235150103554423663996392016987256875 : Int) = (12763556529777735013147995370044894683925936116 : Int) * 1405469900760700781986225 * 139141520175309377416636275 := rfl
  have hBridge23 : ((q11EdgeS002G004082P00LogY ^ 2) * q11EdgeS002G004082P00LogH4) = N3.frac (12763556529777735013147995370044894683925936116) (21728802061387235150103554423663996392016987256875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21728802061387235150103554423663996392016987256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (152101614429710646050724880965647974744118910798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21728802061387235150103554423663996392016987256875 + (12763556529777735013147995370044894683925936116 : Int) * 7) * (152101614429710646050724880965647974744118910798125 : Int) = (21818146957095679295195590391254310654804468809687 : Int) * 7 * 21728802061387235150103554423663996392016987256875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082P00LogY ^ 2) * q11EdgeS002G004082P00LogH4)) = N3.frac (21818146957095679295195590391254310654804468809687) (152101614429710646050724880965647974744118910798125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (152101614429710646050724880965647974744118910798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (152101614429710646050724880965647974744118910798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21818146957095679295195590391254310654804468809687 : Int) * 152101614429710646050724880965647974744118910798125 = (21818146957095679295195590391254310654804468809687 : Int) * 152101614429710646050724880965647974744118910798125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082P00LogY ^ 2) * q11EdgeS002G004082P00LogH4)) = q11EdgeS002G004082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P00LogY ^ 2) 3 2 q11EdgeS002G004082P00LogH4 q11EdgeS002G004082P00LogH3 q11EdgeS002G004082P00LogH4_exact hBridge32
theorem q11EdgeS002G004082P00LogH2_exact : hsum (q11EdgeS002G004082P00LogY ^ 2) 2 4 = q11EdgeS002G004082P00LogH2 := by
  have hBridge1 : q11EdgeS002G004082P00LogY = N3.frac (86013530439) (1185525158215) := rfl
  have hInt2 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86013530439 : Int) * (86013530439 : Int) * (1405469900760700781986225 : Int) = (7398327418580779532721 : Int) * 1185525158215 * 1185525158215 := rfl
  have hBridge6 : (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogY) = N3.frac (7398327418580779532721) (1405469900760700781986225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P00LogY ^ 2) = (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogY) := pow_two q11EdgeS002G004082P00LogY
  have hBridge8 : (q11EdgeS002G004082P00LogY ^ 2) = N3.frac (7398327418580779532721) (1405469900760700781986225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P00LogH2 = N3.frac (42916265982468864921352733813529371276915046918493881153131417362439433952) (213774240938067795771895866124043526966895925436815368430521693637505828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P00LogH3 = N3.frac (21818146957095679295195590391254310654804468809687) (152101614429710646050724880965647974744118910798125) := rfl
  have hInt19 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (152101614429710646050724880965647974744118910798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (213774240938067795771895866124043526966895925436815368430521693637505828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7398327418580779532721 : Int) * (21818146957095679295195590391254310654804468809687 : Int) * (213774240938067795771895866124043526966895925436815368430521693637505828125 : Int) = (161417794855305766973560588720665883535861831130807467027078634938268327 : Int) * 1405469900760700781986225 * 152101614429710646050724880965647974744118910798125 := rfl
  have hBridge23 : ((q11EdgeS002G004082P00LogY ^ 2) * q11EdgeS002G004082P00LogH3) = N3.frac (161417794855305766973560588720665883535861831130807467027078634938268327) (213774240938067795771895866124043526966895925436815368430521693637505828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213774240938067795771895866124043526966895925436815368430521693637505828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (213774240938067795771895866124043526966895925436815368430521693637505828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 213774240938067795771895866124043526966895925436815368430521693637505828125 + (161417794855305766973560588720665883535861831130807467027078634938268327 : Int) * 5) * (213774240938067795771895866124043526966895925436815368430521693637505828125 : Int) = (42916265982468864921352733813529371276915046918493881153131417362439433952 : Int) * 5 * 213774240938067795771895866124043526966895925436815368430521693637505828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082P00LogY ^ 2) * q11EdgeS002G004082P00LogH3)) = N3.frac (42916265982468864921352733813529371276915046918493881153131417362439433952) (213774240938067795771895866124043526966895925436815368430521693637505828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (213774240938067795771895866124043526966895925436815368430521693637505828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (213774240938067795771895866124043526966895925436815368430521693637505828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42916265982468864921352733813529371276915046918493881153131417362439433952 : Int) * 213774240938067795771895866124043526966895925436815368430521693637505828125 = (42916265982468864921352733813529371276915046918493881153131417362439433952 : Int) * 213774240938067795771895866124043526966895925436815368430521693637505828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082P00LogY ^ 2) * q11EdgeS002G004082P00LogH3)) = q11EdgeS002G004082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P00LogY ^ 2) 2 3 q11EdgeS002G004082P00LogH3 q11EdgeS002G004082P00LogH2 q11EdgeS002G004082P00LogH3_exact hBridge32
theorem q11EdgeS002G004082P00LogH1_exact : hsum (q11EdgeS002G004082P00LogY ^ 2) 1 5 = q11EdgeS002G004082P00LogH1 := by
  have hBridge1 : q11EdgeS002G004082P00LogY = N3.frac (86013530439) (1185525158215) := rfl
  have hInt2 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86013530439 : Int) * (86013530439 : Int) * (1405469900760700781986225 : Int) = (7398327418580779532721 : Int) * 1185525158215 * 1185525158215 := rfl
  have hBridge6 : (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogY) = N3.frac (7398327418580779532721) (1405469900760700781986225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P00LogY ^ 2) = (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogY) := pow_two q11EdgeS002G004082P00LogY
  have hBridge8 : (q11EdgeS002G004082P00LogY ^ 2) = N3.frac (7398327418580779532721) (1405469900760700781986225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P00LogH1 = N3.frac (301405786958383898365593983694254972206257093284001067191671179553056636664525040244438369874608301) (901359783589260850100540254246645315614539622131956413584815898059079357466436827463165352902734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P00LogH2 = N3.frac (42916265982468864921352733813529371276915046918493881153131417362439433952) (213774240938067795771895866124043526966895925436815368430521693637505828125) := rfl
  have hInt19 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (213774240938067795771895866124043526966895925436815368430521693637505828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (300453261196420283366846751415548438538179874043985471194938632686359785822145609154388450967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7398327418580779532721 : Int) * (42916265982468864921352733813529371276915046918493881153131417362439433952 : Int) * (300453261196420283366846751415548438538179874043985471194938632686359785822145609154388450967578125 : Int) = (317508587321204999582410759568844556025739746671865332244182288898950280793143696683306302343392 : Int) * 1405469900760700781986225 * 213774240938067795771895866124043526966895925436815368430521693637505828125 := rfl
  have hBridge23 : ((q11EdgeS002G004082P00LogY ^ 2) * q11EdgeS002G004082P00LogH2) = N3.frac (317508587321204999582410759568844556025739746671865332244182288898950280793143696683306302343392) (300453261196420283366846751415548438538179874043985471194938632686359785822145609154388450967578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (300453261196420283366846751415548438538179874043985471194938632686359785822145609154388450967578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (901359783589260850100540254246645315614539622131956413584815898059079357466436827463165352902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 300453261196420283366846751415548438538179874043985471194938632686359785822145609154388450967578125 + (317508587321204999582410759568844556025739746671865332244182288898950280793143696683306302343392 : Int) * 3) * (901359783589260850100540254246645315614539622131956413584815898059079357466436827463165352902734375 : Int) = (301405786958383898365593983694254972206257093284001067191671179553056636664525040244438369874608301 : Int) * 3 * 300453261196420283366846751415548438538179874043985471194938632686359785822145609154388450967578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082P00LogY ^ 2) * q11EdgeS002G004082P00LogH2)) = N3.frac (301405786958383898365593983694254972206257093284001067191671179553056636664525040244438369874608301) (901359783589260850100540254246645315614539622131956413584815898059079357466436827463165352902734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (901359783589260850100540254246645315614539622131956413584815898059079357466436827463165352902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (901359783589260850100540254246645315614539622131956413584815898059079357466436827463165352902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (301405786958383898365593983694254972206257093284001067191671179553056636664525040244438369874608301 : Int) * 901359783589260850100540254246645315614539622131956413584815898059079357466436827463165352902734375 = (301405786958383898365593983694254972206257093284001067191671179553056636664525040244438369874608301 : Int) * 901359783589260850100540254246645315614539622131956413584815898059079357466436827463165352902734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082P00LogY ^ 2) * q11EdgeS002G004082P00LogH2)) = q11EdgeS002G004082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P00LogY ^ 2) 1 4 q11EdgeS002G004082P00LogH2 q11EdgeS002G004082P00LogH1 q11EdgeS002G004082P00LogH2_exact hBridge32
theorem q11EdgeS002G004082P00LogH0_exact : hsum (q11EdgeS002G004082P00LogY ^ 2) 0 6 = q11EdgeS002G004082P00LogH0 := by
  have hBridge1 : q11EdgeS002G004082P00LogY = N3.frac (86013530439) (1185525158215) := rfl
  have hInt2 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86013530439 : Int) * (86013530439 : Int) * (1405469900760700781986225 : Int) = (7398327418580779532721 : Int) * 1185525158215 * 1185525158215 := rfl
  have hBridge6 : (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogY) = N3.frac (7398327418580779532721) (1405469900760700781986225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P00LogY ^ 2) = (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogY) := pow_two q11EdgeS002G004082P00LogY
  have hBridge8 : (q11EdgeS002G004082P00LogY ^ 2) = N3.frac (7398327418580779532721) (1405469900760700781986225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P00LogH0 = N3.frac (423021314762886103008121186790106000136477449942232772967266194822866086675002086158747243342054897686432320351654590567132) (422278015196961726764002188512176949630000803908736043102861103157507212004286777226661492494466528202641135421515361328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P00LogH1 = N3.frac (301405786958383898365593983694254972206257093284001067191671179553056636664525040244438369874608301) (901359783589260850100540254246645315614539622131956413584815898059079357466436827463165352902734375) := rfl
  have hInt19 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (901359783589260850100540254246645315614539622131956413584815898059079357466436827463165352902734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (422278015196961726764002188512176949630000803908736043102861103157507212004286777226661492494466528202641135421515361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7398327418580779532721 : Int) * (301405786958383898365593983694254972206257093284001067191671179553056636664525040244438369874608301 : Int) * (422278015196961726764002188512176949630000803908736043102861103157507212004286777226661492494466528202641135421515361328125 : Int) = (743299565924376244118998277929050506476646033496729864405091665358874670715308932085750847588369483791184930139229239007 : Int) * 1405469900760700781986225 * 901359783589260850100540254246645315614539622131956413584815898059079357466436827463165352902734375 := rfl
  have hBridge23 : ((q11EdgeS002G004082P00LogY ^ 2) * q11EdgeS002G004082P00LogH1) = N3.frac (743299565924376244118998277929050506476646033496729864405091665358874670715308932085750847588369483791184930139229239007) (422278015196961726764002188512176949630000803908736043102861103157507212004286777226661492494466528202641135421515361328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (422278015196961726764002188512176949630000803908736043102861103157507212004286777226661492494466528202641135421515361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (422278015196961726764002188512176949630000803908736043102861103157507212004286777226661492494466528202641135421515361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 422278015196961726764002188512176949630000803908736043102861103157507212004286777226661492494466528202641135421515361328125 + (743299565924376244118998277929050506476646033496729864405091665358874670715308932085750847588369483791184930139229239007 : Int) * 1) * (422278015196961726764002188512176949630000803908736043102861103157507212004286777226661492494466528202641135421515361328125 : Int) = (423021314762886103008121186790106000136477449942232772967266194822866086675002086158747243342054897686432320351654590567132 : Int) * 1 * 422278015196961726764002188512176949630000803908736043102861103157507212004286777226661492494466528202641135421515361328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082P00LogY ^ 2) * q11EdgeS002G004082P00LogH1)) = N3.frac (423021314762886103008121186790106000136477449942232772967266194822866086675002086158747243342054897686432320351654590567132) (422278015196961726764002188512176949630000803908736043102861103157507212004286777226661492494466528202641135421515361328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (422278015196961726764002188512176949630000803908736043102861103157507212004286777226661492494466528202641135421515361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (422278015196961726764002188512176949630000803908736043102861103157507212004286777226661492494466528202641135421515361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (423021314762886103008121186790106000136477449942232772967266194822866086675002086158747243342054897686432320351654590567132 : Int) * 422278015196961726764002188512176949630000803908736043102861103157507212004286777226661492494466528202641135421515361328125 = (423021314762886103008121186790106000136477449942232772967266194822866086675002086158747243342054897686432320351654590567132 : Int) * 422278015196961726764002188512176949630000803908736043102861103157507212004286777226661492494466528202641135421515361328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082P00LogY ^ 2) * q11EdgeS002G004082P00LogH1)) = q11EdgeS002G004082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P00LogY ^ 2) 0 5 q11EdgeS002G004082P00LogH1 q11EdgeS002G004082P00LogH0 q11EdgeS002G004082P00LogH1_exact hBridge32
theorem q11EdgeS002G004082P00LogP0_exact : (q11EdgeS002G004082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G004082P00LogP0 := by
  have hBridge1 : q11EdgeS002G004082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G004082P00LogP1_exact : (q11EdgeS002G004082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G004082P00LogP1 := by
  have hBridge1 : q11EdgeS002G004082P00LogP1 = N3.frac (7398327418580779532721) (1405469900760700781986225) := rfl
  have hBridge2 : q11EdgeS002G004082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082P00LogY = N3.frac (86013530439) (1185525158215) := rfl
  have hInt4 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86013530439 : Int) * (86013530439 : Int) * (1405469900760700781986225 : Int) = (7398327418580779532721 : Int) * 1185525158215 * 1185525158215 := rfl
  have hBridge8 : (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogY) = N3.frac (7398327418580779532721) (1405469900760700781986225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P00LogY ^ 2) = (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogY) := pow_two q11EdgeS002G004082P00LogY
  have hBridge10 : (q11EdgeS002G004082P00LogY ^ 2) = N3.frac (7398327418580779532721) (1405469900760700781986225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7398327418580779532721 : Int) * (1405469900760700781986225 : Int) = (7398327418580779532721 : Int) * 1 * 1405469900760700781986225 := rfl
  have hBridge15 : (q11EdgeS002G004082P00LogP0 * (q11EdgeS002G004082P00LogY ^ 2)) = N3.frac (7398327418580779532721) (1405469900760700781986225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7398327418580779532721 : Int) * 1405469900760700781986225 = (7398327418580779532721 : Int) * 1405469900760700781986225 := rfl
  have hBridge19 : (q11EdgeS002G004082P00LogP0 * (q11EdgeS002G004082P00LogY ^ 2)) = q11EdgeS002G004082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P00LogY ^ 2) 0 q11EdgeS002G004082P00LogP0 q11EdgeS002G004082P00LogP1 q11EdgeS002G004082P00LogP0_exact hBridge19
theorem q11EdgeS002G004082P00LogP2_exact : (q11EdgeS002G004082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G004082P00LogP2 := by
  have hBridge1 : q11EdgeS002G004082P00LogP2 = N3.frac (54735248592524141005823309754383623109663841) (1975345641944294104554868583969454217456089750625) := rfl
  have hBridge2 : q11EdgeS002G004082P00LogP1 = N3.frac (7398327418580779532721) (1405469900760700781986225) := rfl
  have hBridge3 : q11EdgeS002G004082P00LogY = N3.frac (86013530439) (1185525158215) := rfl
  have hInt4 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86013530439 : Int) * (86013530439 : Int) * (1405469900760700781986225 : Int) = (7398327418580779532721 : Int) * 1185525158215 * 1185525158215 := rfl
  have hBridge8 : (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogY) = N3.frac (7398327418580779532721) (1405469900760700781986225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P00LogY ^ 2) = (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogY) := pow_two q11EdgeS002G004082P00LogY
  have hBridge10 : (q11EdgeS002G004082P00LogY ^ 2) = N3.frac (7398327418580779532721) (1405469900760700781986225) := hBridge9.trans hBridge8
  have hInt11 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1975345641944294104554868583969454217456089750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7398327418580779532721 : Int) * (7398327418580779532721 : Int) * (1975345641944294104554868583969454217456089750625 : Int) = (54735248592524141005823309754383623109663841 : Int) * 1405469900760700781986225 * 1405469900760700781986225 := rfl
  have hBridge15 : (q11EdgeS002G004082P00LogP1 * (q11EdgeS002G004082P00LogY ^ 2)) = N3.frac (54735248592524141005823309754383623109663841) (1975345641944294104554868583969454217456089750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1975345641944294104554868583969454217456089750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1975345641944294104554868583969454217456089750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54735248592524141005823309754383623109663841 : Int) * 1975345641944294104554868583969454217456089750625 = (54735248592524141005823309754383623109663841 : Int) * 1975345641944294104554868583969454217456089750625 := rfl
  have hBridge19 : (q11EdgeS002G004082P00LogP1 * (q11EdgeS002G004082P00LogY ^ 2)) = q11EdgeS002G004082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P00LogY ^ 2) 1 q11EdgeS002G004082P00LogP1 q11EdgeS002G004082P00LogP2 q11EdgeS002G004082P00LogP1_exact hBridge19
theorem q11EdgeS002G004082P00LogP3_exact : (q11EdgeS002G004082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G004082P00LogP3 := by
  have hBridge1 : q11EdgeS002G004082P00LogP3 = N3.frac (404949290424906374331214633766637181321444977544498080515370041361) (2776288843351529815219426832779786064505141888789809979617164852435140625) := rfl
  have hBridge2 : q11EdgeS002G004082P00LogP2 = N3.frac (54735248592524141005823309754383623109663841) (1975345641944294104554868583969454217456089750625) := rfl
  have hBridge3 : q11EdgeS002G004082P00LogY = N3.frac (86013530439) (1185525158215) := rfl
  have hInt4 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86013530439 : Int) * (86013530439 : Int) * (1405469900760700781986225 : Int) = (7398327418580779532721 : Int) * 1185525158215 * 1185525158215 := rfl
  have hBridge8 : (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogY) = N3.frac (7398327418580779532721) (1405469900760700781986225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P00LogY ^ 2) = (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogY) := pow_two q11EdgeS002G004082P00LogY
  have hBridge10 : (q11EdgeS002G004082P00LogY ^ 2) = N3.frac (7398327418580779532721) (1405469900760700781986225) := hBridge9.trans hBridge8
  have hInt11 : (1975345641944294104554868583969454217456089750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2776288843351529815219426832779786064505141888789809979617164852435140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54735248592524141005823309754383623109663841 : Int) * (7398327418580779532721 : Int) * (2776288843351529815219426832779786064505141888789809979617164852435140625 : Int) = (404949290424906374331214633766637181321444977544498080515370041361 : Int) * 1975345641944294104554868583969454217456089750625 * 1405469900760700781986225 := rfl
  have hBridge15 : (q11EdgeS002G004082P00LogP2 * (q11EdgeS002G004082P00LogY ^ 2)) = N3.frac (404949290424906374331214633766637181321444977544498080515370041361) (2776288843351529815219426832779786064505141888789809979617164852435140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2776288843351529815219426832779786064505141888789809979617164852435140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2776288843351529815219426832779786064505141888789809979617164852435140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (404949290424906374331214633766637181321444977544498080515370041361 : Int) * 2776288843351529815219426832779786064505141888789809979617164852435140625 = (404949290424906374331214633766637181321444977544498080515370041361 : Int) * 2776288843351529815219426832779786064505141888789809979617164852435140625 := rfl
  have hBridge19 : (q11EdgeS002G004082P00LogP2 * (q11EdgeS002G004082P00LogY ^ 2)) = q11EdgeS002G004082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P00LogY ^ 2) 2 q11EdgeS002G004082P00LogP2 q11EdgeS002G004082P00LogP3 q11EdgeS002G004082P00LogP2_exact hBridge19
theorem q11EdgeS002G004082P00LogP4_exact : (q11EdgeS002G004082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G004082P00LogP4 := by
  have hBridge1 : q11EdgeS002G004082P00LogP4 = N3.frac (2995947438485415958966274281862797616112028539073267827480039680603078383378044022873281) (3901990405148315368400607161240888812184154208363447677856345879043633582105787131875174687890625) := rfl
  have hBridge2 : q11EdgeS002G004082P00LogP3 = N3.frac (404949290424906374331214633766637181321444977544498080515370041361) (2776288843351529815219426832779786064505141888789809979617164852435140625) := rfl
  have hBridge3 : q11EdgeS002G004082P00LogY = N3.frac (86013530439) (1185525158215) := rfl
  have hInt4 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86013530439 : Int) * (86013530439 : Int) * (1405469900760700781986225 : Int) = (7398327418580779532721 : Int) * 1185525158215 * 1185525158215 := rfl
  have hBridge8 : (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogY) = N3.frac (7398327418580779532721) (1405469900760700781986225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P00LogY ^ 2) = (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogY) := pow_two q11EdgeS002G004082P00LogY
  have hBridge10 : (q11EdgeS002G004082P00LogY ^ 2) = N3.frac (7398327418580779532721) (1405469900760700781986225) := hBridge9.trans hBridge8
  have hInt11 : (2776288843351529815219426832779786064505141888789809979617164852435140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3901990405148315368400607161240888812184154208363447677856345879043633582105787131875174687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (404949290424906374331214633766637181321444977544498080515370041361 : Int) * (7398327418580779532721 : Int) * (3901990405148315368400607161240888812184154208363447677856345879043633582105787131875174687890625 : Int) = (2995947438485415958966274281862797616112028539073267827480039680603078383378044022873281 : Int) * 2776288843351529815219426832779786064505141888789809979617164852435140625 * 1405469900760700781986225 := rfl
  have hBridge15 : (q11EdgeS002G004082P00LogP3 * (q11EdgeS002G004082P00LogY ^ 2)) = N3.frac (2995947438485415958966274281862797616112028539073267827480039680603078383378044022873281) (3901990405148315368400607161240888812184154208363447677856345879043633582105787131875174687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3901990405148315368400607161240888812184154208363447677856345879043633582105787131875174687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3901990405148315368400607161240888812184154208363447677856345879043633582105787131875174687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2995947438485415958966274281862797616112028539073267827480039680603078383378044022873281 : Int) * 3901990405148315368400607161240888812184154208363447677856345879043633582105787131875174687890625 = (2995947438485415958966274281862797616112028539073267827480039680603078383378044022873281 : Int) * 3901990405148315368400607161240888812184154208363447677856345879043633582105787131875174687890625 := rfl
  have hBridge19 : (q11EdgeS002G004082P00LogP3 * (q11EdgeS002G004082P00LogY ^ 2)) = q11EdgeS002G004082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P00LogY ^ 2) 3 q11EdgeS002G004082P00LogP3 q11EdgeS002G004082P00LogP4 q11EdgeS002G004082P00LogP3_exact hBridge19
theorem q11EdgeS002G004082P00LogP5_exact : (q11EdgeS002G004082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G004082P00LogP5 := by
  have hBridge1 : q11EdgeS002G004082P00LogP5 = N3.frac (22165000078773506235735186729435544605085254745143578354613260195960057867604092504606850463013769174976127601) (5484130067493009438493534915742557787402607842970597962374819521526067688367360743203396006421643223410923836643056640625) := rfl
  have hBridge2 : q11EdgeS002G004082P00LogP4 = N3.frac (2995947438485415958966274281862797616112028539073267827480039680603078383378044022873281) (3901990405148315368400607161240888812184154208363447677856345879043633582105787131875174687890625) := rfl
  have hBridge3 : q11EdgeS002G004082P00LogY = N3.frac (86013530439) (1185525158215) := rfl
  have hInt4 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86013530439 : Int) * (86013530439 : Int) * (1405469900760700781986225 : Int) = (7398327418580779532721 : Int) * 1185525158215 * 1185525158215 := rfl
  have hBridge8 : (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogY) = N3.frac (7398327418580779532721) (1405469900760700781986225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P00LogY ^ 2) = (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogY) := pow_two q11EdgeS002G004082P00LogY
  have hBridge10 : (q11EdgeS002G004082P00LogY ^ 2) = N3.frac (7398327418580779532721) (1405469900760700781986225) := hBridge9.trans hBridge8
  have hInt11 : (3901990405148315368400607161240888812184154208363447677856345879043633582105787131875174687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5484130067493009438493534915742557787402607842970597962374819521526067688367360743203396006421643223410923836643056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2995947438485415958966274281862797616112028539073267827480039680603078383378044022873281 : Int) * (7398327418580779532721 : Int) * (5484130067493009438493534915742557787402607842970597962374819521526067688367360743203396006421643223410923836643056640625 : Int) = (22165000078773506235735186729435544605085254745143578354613260195960057867604092504606850463013769174976127601 : Int) * 3901990405148315368400607161240888812184154208363447677856345879043633582105787131875174687890625 * 1405469900760700781986225 := rfl
  have hBridge15 : (q11EdgeS002G004082P00LogP4 * (q11EdgeS002G004082P00LogY ^ 2)) = N3.frac (22165000078773506235735186729435544605085254745143578354613260195960057867604092504606850463013769174976127601) (5484130067493009438493534915742557787402607842970597962374819521526067688367360743203396006421643223410923836643056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5484130067493009438493534915742557787402607842970597962374819521526067688367360743203396006421643223410923836643056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5484130067493009438493534915742557787402607842970597962374819521526067688367360743203396006421643223410923836643056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22165000078773506235735186729435544605085254745143578354613260195960057867604092504606850463013769174976127601 : Int) * 5484130067493009438493534915742557787402607842970597962374819521526067688367360743203396006421643223410923836643056640625 = (22165000078773506235735186729435544605085254745143578354613260195960057867604092504606850463013769174976127601 : Int) * 5484130067493009438493534915742557787402607842970597962374819521526067688367360743203396006421643223410923836643056640625 := rfl
  have hBridge19 : (q11EdgeS002G004082P00LogP4 * (q11EdgeS002G004082P00LogY ^ 2)) = q11EdgeS002G004082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P00LogY ^ 2) 4 q11EdgeS002G004082P00LogP4 q11EdgeS002G004082P00LogP5 q11EdgeS002G004082P00LogP4_exact hBridge19
theorem q11EdgeS002G004082P00LogP6_exact : (q11EdgeS002G004082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G004082P00LogP6 := by
  have hBridge1 : q11EdgeS002G004082P00LogP6 = N3.frac (163983927815635169384344608510117798736183478260339904818818345074985488246042042846168377619793588550473783680776453292438850732321) (7707779741718175257074665836390897826539383880892101822584737505386502001564938052030964703029490391946023025379565486867882653043972363525390625) := rfl
  have hBridge2 : q11EdgeS002G004082P00LogP5 = N3.frac (22165000078773506235735186729435544605085254745143578354613260195960057867604092504606850463013769174976127601) (5484130067493009438493534915742557787402607842970597962374819521526067688367360743203396006421643223410923836643056640625) := rfl
  have hBridge3 : q11EdgeS002G004082P00LogY = N3.frac (86013530439) (1185525158215) := rfl
  have hInt4 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86013530439 : Int) * (86013530439 : Int) * (1405469900760700781986225 : Int) = (7398327418580779532721 : Int) * 1185525158215 * 1185525158215 := rfl
  have hBridge8 : (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogY) = N3.frac (7398327418580779532721) (1405469900760700781986225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P00LogY ^ 2) = (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogY) := pow_two q11EdgeS002G004082P00LogY
  have hBridge10 : (q11EdgeS002G004082P00LogY ^ 2) = N3.frac (7398327418580779532721) (1405469900760700781986225) := hBridge9.trans hBridge8
  have hInt11 : (5484130067493009438493534915742557787402607842970597962374819521526067688367360743203396006421643223410923836643056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7707779741718175257074665836390897826539383880892101822584737505386502001564938052030964703029490391946023025379565486867882653043972363525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22165000078773506235735186729435544605085254745143578354613260195960057867604092504606850463013769174976127601 : Int) * (7398327418580779532721 : Int) * (7707779741718175257074665836390897826539383880892101822584737505386502001564938052030964703029490391946023025379565486867882653043972363525390625 : Int) = (163983927815635169384344608510117798736183478260339904818818345074985488246042042846168377619793588550473783680776453292438850732321 : Int) * 5484130067493009438493534915742557787402607842970597962374819521526067688367360743203396006421643223410923836643056640625 * 1405469900760700781986225 := rfl
  have hBridge15 : (q11EdgeS002G004082P00LogP5 * (q11EdgeS002G004082P00LogY ^ 2)) = N3.frac (163983927815635169384344608510117798736183478260339904818818345074985488246042042846168377619793588550473783680776453292438850732321) (7707779741718175257074665836390897826539383880892101822584737505386502001564938052030964703029490391946023025379565486867882653043972363525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7707779741718175257074665836390897826539383880892101822584737505386502001564938052030964703029490391946023025379565486867882653043972363525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7707779741718175257074665836390897826539383880892101822584737505386502001564938052030964703029490391946023025379565486867882653043972363525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (163983927815635169384344608510117798736183478260339904818818345074985488246042042846168377619793588550473783680776453292438850732321 : Int) * 7707779741718175257074665836390897826539383880892101822584737505386502001564938052030964703029490391946023025379565486867882653043972363525390625 = (163983927815635169384344608510117798736183478260339904818818345074985488246042042846168377619793588550473783680776453292438850732321 : Int) * 7707779741718175257074665836390897826539383880892101822584737505386502001564938052030964703029490391946023025379565486867882653043972363525390625 := rfl
  have hBridge19 : (q11EdgeS002G004082P00LogP5 * (q11EdgeS002G004082P00LogY ^ 2)) = q11EdgeS002G004082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P00LogY ^ 2) 5 q11EdgeS002G004082P00LogP5 q11EdgeS002G004082P00LogP6 q11EdgeS002G004082P00LogP5_exact hBridge19
def q11EdgeS002G004082P00LogPositive : QI := ⟨((1684073568159 : Rat) / 1099511627776), ((1684073568161 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G004082P00LogPositive_exact : logPos q11EdgeS002G004082P00LogArgument q11EdgeS002G004082P00LogK = q11EdgeS002G004082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G004082P00LogArgument q11EdgeS002G004082P00LogK q11EdgeS002G004082P00LogDown q11EdgeS002G004082P00LogUp q11EdgeS002G004082P00LogY q11EdgeS002G004082P00LogH0 q11EdgeS002G004082P00LogP6 q11EdgeS002G004082P00LogPositive
    q11EdgeS002G004082P00LogDown_exact q11EdgeS002G004082P00LogUp_exact q11EdgeS002G004082P00LogY_exact q11EdgeS002G004082P00LogH0_exact q11EdgeS002G004082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P00LogDown = N3.frac (635769344327) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G004082P00LogUp = N3.frac (1271538688655) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G004082P00LogY = N3.frac (86013530439) (1185525158215) := rfl
  have hBridge7 : q11EdgeS002G004082P00LogH0 = N3.frac (423021314762886103008121186790106000136477449942232772967266194822866086675002086158747243342054897686432320351654590567132) (422278015196961726764002188512176949630000803908736043102861103157507212004286777226661492494466528202641135421515361328125) := rfl
  have hBridge8 : q11EdgeS002G004082P00LogP6 = N3.frac (163983927815635169384344608510117798736183478260339904818818345074985488246042042846168377619793588550473783680776453292438850732321) (7707779741718175257074665836390897826539383880892101822584737505386502001564938052030964703029490391946023025379565486867882653043972363525390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (635769344327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 635769344326 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G004082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1185525158215 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1185525158214 rfl
  have hInt15 : (0 : Int) * 1185525158215 ≤ (86013530439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86013530439 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G004082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (422278015196961726764002188512176949630000803908736043102861103157507212004286777226661492494466528202641135421515361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (500621210777094225509193294502504833664182788764481487920192468839973173576385628829870324805750465859457891651459239453578283154296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86013530439 : Int) * (423021314762886103008121186790106000136477449942232772967266194822866086675002086158747243342054897686432320351654590567132 : Int) * (500621210777094225509193294502504833664182788764481487920192468839973173576385628829870324805750465859457891651459239453578283154296875 : Int) = (36385556733703303888579121164171587146775441294843337409243327199012296359441104238203906601309179030960977063880441309760090554930948 : Int) * 1185525158215 * 422278015196961726764002188512176949630000803908736043102861103157507212004286777226661492494466528202641135421515361328125 := rfl
  have hBridge21 : (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogH0) = N3.frac (36385556733703303888579121164171587146775441294843337409243327199012296359441104238203906601309179030960977063880441309760090554930948) (500621210777094225509193294502504833664182788764481487920192468839973173576385628829870324805750465859457891651459239453578283154296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (500621210777094225509193294502504833664182788764481487920192468839973173576385628829870324805750465859457891651459239453578283154296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (500621210777094225509193294502504833664182788764481487920192468839973173576385628829870324805750465859457891651459239453578283154296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (36385556733703303888579121164171587146775441294843337409243327199012296359441104238203906601309179030960977063880441309760090554930948 : Int) * (500621210777094225509193294502504833664182788764481487920192468839973173576385628829870324805750465859457891651459239453578283154296875 : Int) = (72771113467406607777158242328343174293550882589686674818486654398024592718882208476407813202618358061921954127760882619520181109861896 : Int) * 1 * 500621210777094225509193294502504833664182788764481487920192468839973173576385628829870324805750465859457891651459239453578283154296875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogH0)) = N3.frac (72771113467406607777158242328343174293550882589686674818486654398024592718882208476407813202618358061921954127760882619520181109861896) (500621210777094225509193294502504833664182788764481487920192468839973173576385628829870324805750465859457891651459239453578283154296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7707779741718175257074665836390897826539383880892101822584737505386502001564938052030964703029490391946023025379565486867882653043972363525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9137766797786811557584541513755574450394002701323229728563660791317577200130687361730683331638117086722631308903142334247000087052009287620526215872802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86013530439 : Int) * (163983927815635169384344608510117798736183478260339904818818345074985488246042042846168377619793588550473783680776453292438850732321 : Int) * (9137766797786811557584541513755574450394002701323229728563660791317577200130687361730683331638117086722631308903142334247000087052009287620526215872802734375 : Int) = (14104836566676914421959245874150555721070393338034641169619794504118870030734213973622645942919362197683218680497966924423650856010669774618919 : Int) * 1185525158215 * 7707779741718175257074665836390897826539383880892101822584737505386502001564938052030964703029490391946023025379565486867882653043972363525390625 := rfl
  have hBridge31 : (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogP6) = N3.frac (14104836566676914421959245874150555721070393338034641169619794504118870030734213973622645942919362197683218680497966924423650856010669774618919) (9137766797786811557584541513755574450394002701323229728563660791317577200130687361730683331638117086722631308903142334247000087052009287620526215872802734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1185525158215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (86013530439 : Int) * (86013530439 : Int) * (1405469900760700781986225 : Int) = (7398327418580779532721 : Int) * 1185525158215 * 1185525158215 := rfl
  have hBridge36 : (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogY) = N3.frac (7398327418580779532721) (1405469900760700781986225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G004082P00LogY ^ 2) = (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogY) := pow_two q11EdgeS002G004082P00LogY
  have hBridge38 : (q11EdgeS002G004082P00LogY ^ 2) = N3.frac (7398327418580779532721) (1405469900760700781986225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1405469900760700781986225 - (7398327418580779532721 : Int) * 1) * (1405469900760700781986225 : Int) = (1398071573342120002453504 : Int) * 1 * 1405469900760700781986225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G004082P00LogY ^ 2)) = N3.frac (1398071573342120002453504) (1405469900760700781986225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9137766797786811557584541513755574450394002701323229728563660791317577200130687361730683331638117086722631308903142334247000087052009287620526215872802734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1405469900760700781986225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9089666023371028650470002789140495919738858750334405135746435311505472935550844376174981129673092917516371458187855993871278711798016698822007193600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1398071573342120002453504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (14104836566676914421959245874150555721070393338034641169619794504118870030734213973622645942919362197683218680497966924423650856010669774618919 : Int) * 1405469900760700781986225 * (9089666023371028650470002789140495919738858750334405135746435311505472935550844376174981129673092917516371458187855993871278711798016698822007193600000000000 : Int) = (14104836566676914421959245874150555721070393338034641169619794504118870030734213973622645942919362197683218680497966924423650856010669774618919 : Int) * 9137766797786811557584541513755574450394002701323229728563660791317577200130687361730683331638117086722631308903142334247000087052009287620526215872802734375 * (1398071573342120002453504 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogP6) / ((1 : Rat) - (q11EdgeS002G004082P00LogY ^ 2))) = N3.frac (14104836566676914421959245874150555721070393338034641169619794504118870030734213973622645942919362197683218680497966924423650856010669774618919) (9089666023371028650470002789140495919738858750334405135746435311505472935550844376174981129673092917516371458187855993871278711798016698822007193600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9089666023371028650470002789140495919738858750334405135746435311505472935550844376174981129673092917516371458187855993871278711798016698822007193600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4544833011685514325235001394570247959869429375167202567873217655752736467775422188087490564836546458758185729093927996935639355899008349411003596800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (14104836566676914421959245874150555721070393338034641169619794504118870030734213973622645942919362197683218680497966924423650856010669774618919 : Int) * (4544833011685514325235001394570247959869429375167202567873217655752736467775422188087490564836546458758185729093927996935639355899008349411003596800000000000 : Int) = (14104836566676914421959245874150555721070393338034641169619794504118870030734213973622645942919362197683218680497966924423650856010669774618919 : Int) * 1 * 9089666023371028650470002789140495919738858750334405135746435311505472935550844376174981129673092917516371458187855993871278711798016698822007193600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogP6) / ((1 : Rat) - (q11EdgeS002G004082P00LogY ^ 2)))) = N3.frac (14104836566676914421959245874150555721070393338034641169619794504118870030734213973622645942919362197683218680497966924423650856010669774618919) (4544833011685514325235001394570247959869429375167202567873217655752736467775422188087490564836546458758185729093927996935639355899008349411003596800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G004082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G004082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G004082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G004082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1271538688655 : Int) * 549755813888 - (635769344327 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G004082P00LogUp - q11EdgeS002G004082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1271538688654 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (635769344327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1271538688654 : Int) = (1 : Int) * 1099511627776 * (635769344327 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G004082P00LogUp - q11EdgeS002G004082P00LogDown) / q11EdgeS002G004082P00LogDown) = N3.frac (1) (1271538688654) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (500621210777094225509193294502504833664182788764481487920192468839973173576385628829870324805750465859457891651459239453578283154296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4544833011685514325235001394570247959869429375167202567873217655752736467775422188087490564836546458758185729093927996935639355899008349411003596800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (349952141899784603043095107381909092909946061887874597726237759492960708018707508482736773492414077324380301140232455764044230404223642904647276953600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((72771113467406607777158242328343174293550882589686674818486654398024592718882208476407813202618358061921954127760882619520181109861896 : Int) * 4544833011685514325235001394570247959869429375167202567873217655752736467775422188087490564836546458758185729093927996935639355899008349411003596800000000000 - (14104836566676914421959245874150555721070393338034641169619794504118870030734213973622645942919362197683218680497966924423650856010669774618919 : Int) * 500621210777094225509193294502504833664182788764481487920192468839973173576385628829870324805750465859457891651459239453578283154296875) * (349952141899784603043095107381909092909946061887874597726237759492960708018707508482736773492414077324380301140232455764044230404223642904647276953600000000000 : Int) = (50869612549616460869393877853269151058797424983494718826777469442620379301663407936747791611409946382706758106437873920305729362335613211539888325072654985029 : Int) * 500621210777094225509193294502504833664182788764481487920192468839973173576385628829870324805750465859457891651459239453578283154296875 * 4544833011685514325235001394570247959869429375167202567873217655752736467775422188087490564836546458758185729093927996935639355899008349411003596800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogP6) / ((1 : Rat) - (q11EdgeS002G004082P00LogY ^ 2))))) = N3.frac (50869612549616460869393877853269151058797424983494718826777469442620379301663407936747791611409946382706758106437873920305729362335613211539888325072654985029) (349952141899784603043095107381909092909946061887874597726237759492960708018707508482736773492414077324380301140232455764044230404223642904647276953600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G004082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (349952141899784603043095107381909092909946061887874597726237759492960708018707508482736773492414077324380301140232455764044230404223642904647276953600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3417501385740084014092725658026455985448692010623775368420290620048444414245190512526726303636856223870901378322582575820744437541246512740696064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((50869612549616460869393877853269151058797424983494718826777469442620379301663407936747791611409946382706758106437873920305729362335613211539888325072654985029 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 349952141899784603043095107381909092909946061887874597726237759492960708018707508482736773492414077324380301140232455764044230404223642904647276953600000000000) * (3417501385740084014092725658026455985448692010623775368420290620048444414245190512526726303636856223870901378322582575820744437541246512740696064000000000000000000000 : Int) = (5234436460225738887083095914781649530949370059747239483624051220853256663347595964901709724532377678070772934879073035492616576781820244363669136474859266827041897501 : Int) * 349952141899784603043095107381909092909946061887874597726237759492960708018707508482736773492414077324380301140232455764044230404223642904647276953600000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogP6) / ((1 : Rat) - (q11EdgeS002G004082P00LogY ^ 2))))) + ((q11EdgeS002G004082P00LogK : Rat) * L2.lo)) = N3.frac (5234436460225738887083095914781649530949370059747239483624051220853256663347595964901709724532377678070772934879073035492616576781820244363669136474859266827041897501) (3417501385740084014092725658026455985448692010623775368420290620048444414245190512526726303636856223870901378322582575820744437541246512740696064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (500621210777094225509193294502504833664182788764481487920192468839973173576385628829870324805750465859457891651459239453578283154296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4544833011685514325235001394570247959869429375167202567873217655752736467775422188087490564836546458758185729093927996935639355899008349411003596800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (69990428379956920608619021476381818581989212377574919545247551898592141603741501696547354698482815464876060228046491152808846080844728580929455390720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((72771113467406607777158242328343174293550882589686674818486654398024592718882208476407813202618358061921954127760882619520181109861896 : Int) * 4544833011685514325235001394570247959869429375167202567873217655752736467775422188087490564836546458758185729093927996935639355899008349411003596800000000000 + (14104836566676914421959245874150555721070393338034641169619794504118870030734213973622645942919362197683218680497966924423650856010669774618919 : Int) * 500621210777094225509193294502504833664182788764481487920192468839973173576385628829870324805750465859457891651459239453578283154296875) * (69990428379956920608619021476381818581989212377574919545247551898592141603741501696547354698482815464876060228046491152808846080844728580929455390720000000000 : Int) = (10173922509923726602845029219618026556532408833815152733470305355472100150003408448546504936072376854036393537643263427196505209848394890754342793643589259711 : Int) * 500621210777094225509193294502504833664182788764481487920192468839973173576385628829870324805750465859457891651459239453578283154296875 * 4544833011685514325235001394570247959869429375167202567873217655752736467775422188087490564836546458758185729093927996935639355899008349411003596800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogP6) / ((1 : Rat) - (q11EdgeS002G004082P00LogY ^ 2))))) = N3.frac (10173922509923726602845029219618026556532408833815152733470305355472100150003408448546504936072376854036393537643263427196505209848394890754342793643589259711) (69990428379956920608619021476381818581989212377574919545247551898592141603741501696547354698482815464876060228046491152808846080844728580929455390720000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (69990428379956920608619021476381818581989212377574919545247551898592141603741501696547354698482815464876060228046491152808846080844728580929455390720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1271538688654 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (69990428379956920608619021476381818581989212377574919545247551898592141603741501696547354698482815464876060228046491152808846080844728580929455390720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((10173922509923726602845029219618026556532408833815152733470305355472100150003408448546504936072376854036393537643263427196505209848394890754342793643589259711 : Int) * 1271538688654 + (1 : Int) * 69990428379956920608619021476381818581989212377574919545247551898592141603741501696547354698482815464876060228046491152808846080844728580929455390720000000000) * (69990428379956920608619021476381818581989212377574919545247551898592141603741501696547354698482815464876060228046491152808846080844728580929455390720000000000 : Int) = (10173922509978770487081100706196520870701516157992294107532629175939675080222753954800019371495319261536210390215503713325967708770126772644225233323589259711 : Int) * 69990428379956920608619021476381818581989212377574919545247551898592141603741501696547354698482815464876060228046491152808846080844728580929455390720000000000 * 1271538688654 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogP6) / ((1 : Rat) - (q11EdgeS002G004082P00LogY ^ 2))))) + ((q11EdgeS002G004082P00LogUp - q11EdgeS002G004082P00LogDown) / q11EdgeS002G004082P00LogDown)) = N3.frac (10173922509978770487081100706196520870701516157992294107532629175939675080222753954800019371495319261536210390215503713325967708770126772644225233323589259711) (69990428379956920608619021476381818581989212377574919545247551898592141603741501696547354698482815464876060228046491152808846080844728580929455390720000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G004082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (69990428379956920608619021476381818581989212377574919545247551898592141603741501696547354698482815464876060228046491152808846080844728580929455390720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3417501385740084014092725658026455985448692010623775368420290620048444414245190512526726303636856223870901378322582575820744437541246512740696064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((10173922509978770487081100706196520870701516157992294107532629175939675080222753954800019371495319261536210390215503713325967708770126772644225233323589259711 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 69990428379956920608619021476381818581989212377574919545247551898592141603741501696547354698482815464876060228046491152808846080844728580929455390720000000000) * (3417501385740084014092725658026455985448692010623775368420290620048444414245190512526726303636856223870901378322582575820744437541246512740696064000000000000000000000 : Int) = (5234436460228447789101763199562050141308709376360819267771566538830344019743131485958723656779487687269403475812905777689617258264198033066885213646282495336175633379 : Int) * 69990428379956920608619021476381818581989212377574919545247551898592141603741501696547354698482815464876060228046491152808846080844728580929455390720000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogP6) / ((1 : Rat) - (q11EdgeS002G004082P00LogY ^ 2))))) + ((q11EdgeS002G004082P00LogUp - q11EdgeS002G004082P00LogDown) / q11EdgeS002G004082P00LogDown)) + ((q11EdgeS002G004082P00LogK : Rat) * L2.hi)) = N3.frac (5234436460228447789101763199562050141308709376360819267771566538830344019743131485958723656779487687269403475812905777689617258264198033066885213646282495336175633379) (3417501385740084014092725658026455985448692010623775368420290620048444414245190512526726303636856223870901378322582575820744437541246512740696064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3417501385740084014092725658026455985448692010623775368420290620048444414245190512526726303636856223870901378322582575820744437541246512740696064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1684073568159 : Int) * 3417501385740084014092725658026455985448692010623775368420290620048444414245190512526726303636856223870901378322582575820744437541246512740696064000000000000000000000 ≤ (5234436460225738887083095914781649530949370059747239483624051220853256663347595964901709724532377678070772934879073035492616576781820244363669136474859266827041897501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1215317583505309836602305952747428083868339746724621783221983412763001529830270049121821715667053796071626382114031465081537036688266731557780793518755376276256587776 rfl
  have hInt114 : (5234436460225738887083095914781649530949370059747239483624051220853256663347595964901709724532377678070772934879073035492616576781820244363669136474859266827041897501 : Int) * 1099511627776 < ((1684073568159 : Int)+1) * 3417501385740084014092725658026455985448692010623775368420290620048444414245190512526726303636856223870901378322582575820744437541246512740696064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2202183802234774177490419705279027901580352263899153585198307207285442884414920463404904587969802427799274996208551110739207400852979781182915270481244623723743412223 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogP6) / ((1 : Rat) - (q11EdgeS002G004082P00LogY ^ 2))))) + ((q11EdgeS002G004082P00LogK : Rat) * L2.lo))) = N3.frac (1684073568159) 1099511627776 := root129_rdn_cert (1684073568159 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3417501385740084014092725658026455985448692010623775368420290620048444414245190512526726303636856223870901378322582575820744437541246512740696064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1684073568161 : Int)-1) * 3417501385740084014092725658026455985448692010623775368420290620048444414245190512526726303636856223870901378322582575820744437541246512740696064000000000000000000000 < (5234436460228447789101763199562050141308709376360819267771566538830344019743131485958723656779487687269403475812905777689617258264198033066885213646282495336175633379 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 776285465795784449566006092302072392132196190582134189683247494518461972210792283525599097758796944386562487341430650931295715207513395821872498213598995172089135103 rfl
  have hInt118 : (5234436460228447789101763199562050141308709376360819267771566538830344019743131485958723656779487687269403475812905777689617258264198033066885213646282495336175633379 : Int) * 1099511627776 ≤ (1684073568161 : Int) * 3417501385740084014092725658026455985448692010623775368420290620048444414245190512526726303636856223870901378322582575820744437541246512740696064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2641215919944299564526719565724383593316495820041641178737043125529982442034398229001127205878059279484338890981151924889448722333733116918823565786401004827910864896 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogP6) / ((1 : Rat) - (q11EdgeS002G004082P00LogY ^ 2))))) + ((q11EdgeS002G004082P00LogUp - q11EdgeS002G004082P00LogDown) / q11EdgeS002G004082P00LogDown)) + ((q11EdgeS002G004082P00LogK : Rat) * L2.hi))) = N3.frac (1684073568161) 1099511627776 := root129_rup_cert (1684073568161 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G004082P00LogPositive.lo = N3.frac (1684073568159) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G004082P00LogPositive.hi = N3.frac (1684073568161) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1684073568159 : Int) * 1099511627776 = (1684073568159 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogP6) / ((1 : Rat) - (q11EdgeS002G004082P00LogY ^ 2))))) + ((q11EdgeS002G004082P00LogK : Rat) * L2.lo))) = q11EdgeS002G004082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1684073568161 : Int) * 1099511627776 = (1684073568161 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G004082P00LogY * q11EdgeS002G004082P00LogP6) / ((1 : Rat) - (q11EdgeS002G004082P00LogY ^ 2))))) + ((q11EdgeS002G004082P00LogUp - q11EdgeS002G004082P00LogDown) / q11EdgeS002G004082P00LogDown)) + ((q11EdgeS002G004082P00LogK : Rat) * L2.hi))) = q11EdgeS002G004082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G004082P00LogValue : QI := ⟨((1684073568159 : Rat) / 1099511627776), ((1684073568161 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G004082P00LogValue_exact : logI q11EdgeS002G004082P00LogArgument = q11EdgeS002G004082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G004082P00LogArgument q11EdgeS002G004082P00LogK q11EdgeS002G004082P00LogPositive q11EdgeS002G004082P00LogValue q11EdgeS002G004082P00LogK_exact q11EdgeS002G004082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P00LogArgument = N3.frac (186595314852860956817937304427304453483121) (40337686969297077871785399324978025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40337686969297077871785399324978025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40337686969297077871785399324978024999999 rfl
  have hInt7 : (0 : Int) * 40337686969297077871785399324978025000000 < (186595314852860956817937304427304453483121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186595314852860956817937304427304453483120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G004082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082P00LogPositive.lo = N3.frac (1684073568159) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G004082P00LogPositive.hi = N3.frac (1684073568161) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G004082P00LogValue.lo = N3.frac (1684073568159) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G004082P00LogValue.hi = N3.frac (1684073568161) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1684073568159 : Int) * 1099511627776 = (1684073568159 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G004082P00LogPositive.lo = q11EdgeS002G004082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1684073568161 : Int) * 1099511627776 = (1684073568161 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G004082P00LogPositive.hi = q11EdgeS002G004082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G004082P00AtanMagnitude : Rat := ((430942854252529601511 : Rat) / 29724925930000000000)
def q11EdgeS002G004082P00AtanReduced : Rat := ((29724925930000000000 : Rat) / 430942854252529601511)
def q11EdgeS002G004082P00AtanRatio : Rat := ((29724925930000000000 : Rat) / 430942854252529601511)
def q11EdgeS002G004082P00AtanDown : Rat := ((37920226977 : Rat) / 549755813888)
def q11EdgeS002G004082P00AtanUp : Rat := ((75840453955 : Rat) / 1099511627776)
def q11EdgeS002G004082P00AtanIndex : Nat := 0
theorem q11EdgeS002G004082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G004082P00AtanArgument = q11EdgeS002G004082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G004082P00AtanArgument = N3.frac (430942854252529601511) (29724925930000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt5 : (0 : Int) * 29724925930000000000 ≤ (430942854252529601511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 430942854252529601511 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G004082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G004082P00AtanMagnitude = N3.frac (430942854252529601511) (29724925930000000000) := rfl
  have hInt8 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (430942854252529601511 : Int) * 29724925930000000000 = (430942854252529601511 : Int) * 29724925930000000000 := rfl
  have hBridge11 : q11EdgeS002G004082P00AtanArgument = q11EdgeS002G004082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G004082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G004082P00AtanMagnitude = q11EdgeS002G004082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G004082P00AtanMagnitude = N3.frac (430942854252529601511) (29724925930000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt5 : (1 : Int) * 29724925930000000000 < (430942854252529601511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401217928322529601510 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G004082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (29724925930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (430942854252529601511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (430942854252529601511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 29724925930000000000 * (430942854252529601511 : Int) = (29724925930000000000 : Int) * 1 * (430942854252529601511 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G004082P00AtanMagnitude) = N3.frac (29724925930000000000) (430942854252529601511) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G004082P00AtanReduced = N3.frac (29724925930000000000) (430942854252529601511) := rfl
  have hInt14 : (430942854252529601511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (430942854252529601511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29724925930000000000 : Int) * 430942854252529601511 = (29724925930000000000 : Int) * 430942854252529601511 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G004082P00AtanMagnitude) = q11EdgeS002G004082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G004082P00AtanIndex_exact : atIdx q11EdgeS002G004082P00AtanReduced = q11EdgeS002G004082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G004082P00AtanReduced = N3.frac (29724925930000000000) (430942854252529601511) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (430942854252529601511 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 430942854252529601510 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (29724925930000000000 : Int) * 8 < (1 : Int) * 430942854252529601511 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193143446812529601510 rfl
  have hBridge13 : q11EdgeS002G004082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G004082P00AtanIndex]
theorem q11EdgeS002G004082P00AtanRatio_exact : (q11EdgeS002G004082P00AtanReduced - (q11EdgeS002G004082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G004082P00AtanReduced * ((q11EdgeS002G004082P00AtanIndex : Rat) / 4)) = q11EdgeS002G004082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G004082P00AtanReduced = N3.frac (29724925930000000000) (430942854252529601511) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G004082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G004082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G004082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G004082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (430942854252529601511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (430942854252529601511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((29724925930000000000 : Int) * 1 - (0 : Int) * 430942854252529601511) * (430942854252529601511 : Int) = (29724925930000000000 : Int) * 430942854252529601511 * 1 := rfl
  have hBridge16 : (q11EdgeS002G004082P00AtanReduced - ((q11EdgeS002G004082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (29724925930000000000) (430942854252529601511) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (430942854252529601511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29724925930000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 430942854252529601511 * 1 := rfl
  have hBridge22 : (q11EdgeS002G004082P00AtanReduced * ((q11EdgeS002G004082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G004082P00AtanReduced * ((q11EdgeS002G004082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (430942854252529601511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (430942854252529601511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (29724925930000000000 : Int) * 1 * (430942854252529601511 : Int) = (29724925930000000000 : Int) * 430942854252529601511 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082P00AtanReduced - ((q11EdgeS002G004082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082P00AtanReduced * ((q11EdgeS002G004082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (29724925930000000000) (430942854252529601511) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G004082P00AtanRatio = N3.frac (29724925930000000000) (430942854252529601511) := rfl
  have hInt35 : (430942854252529601511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (430942854252529601511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (29724925930000000000 : Int) * 430942854252529601511 = (29724925930000000000 : Int) * 430942854252529601511 := rfl
  have hBridge38 : ((q11EdgeS002G004082P00AtanReduced - ((q11EdgeS002G004082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082P00AtanReduced * ((q11EdgeS002G004082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G004082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G004082P00AtanDown_exact : rdn q11EdgeS002G004082P00AtanRatio = q11EdgeS002G004082P00AtanDown := by
  have hBridge1 : q11EdgeS002G004082P00AtanRatio = N3.frac (29724925930000000000) (430942854252529601511) := rfl
  have hInt2 : 0 < (430942854252529601511 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (75840453954 : Int) * 430942854252529601511 ≤ (29724925930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71026300263035675506 rfl
  have hInt4 : (29724925930000000000 : Int) * 1099511627776 < ((75840453954 : Int)+1) * 430942854252529601511 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359916553989493926004 rfl
  have hBridge5 : (rdn q11EdgeS002G004082P00AtanRatio) = N3.frac (75840453954) 1099511627776 := root129_rdn_cert (75840453954 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082P00AtanDown = N3.frac (37920226977) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75840453954 : Int) * 549755813888 = (37920226977 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G004082P00AtanRatio) = q11EdgeS002G004082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G004082P00AtanUp_exact : rup q11EdgeS002G004082P00AtanRatio = q11EdgeS002G004082P00AtanUp := by
  have hBridge1 : q11EdgeS002G004082P00AtanRatio = N3.frac (29724925930000000000) (430942854252529601511) := rfl
  have hInt2 : 0 < (430942854252529601511 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((75840453955 : Int)-1) * 430942854252529601511 < (29724925930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71026300263035675505 rfl
  have hInt4 : (29724925930000000000 : Int) * 1099511627776 ≤ (75840453955 : Int) * 430942854252529601511 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 359916553989493926005 rfl
  have hBridge5 : (rup q11EdgeS002G004082P00AtanRatio) = N3.frac (75840453955) 1099511627776 := root129_rup_cert (75840453955 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082P00AtanUp = N3.frac (75840453955) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75840453955 : Int) * 1099511627776 = (75840453955 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G004082P00AtanRatio) = q11EdgeS002G004082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G004082P00AtanH0 : Rat := ((969330099431334421906909548498732703809416807784048675571943390356288284180920366759056174700239571188458558300513215773 : Rat) / (385 * 2 ^ 390))
def q11EdgeS002G004082P00AtanH1 : Rat := ((3203185228317056275865258840507165661485333684183944974208608254206633243842412463041856782200169 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS002G004082P00AtanH2 : Rat := ((2118540401370764702202377726985659308380696281406854725310473914073025693 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G004082P00AtanH3 : Rat := ((1001078675230031735844017029627968368750908555655 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G004082P00AtanH4 : Rat := ((3311604511414345443415223 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G004082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082P00AtanP1 : Rat := ((1437943613987198558529 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G004082P00AtanP2 : Rat := ((2067681837006565493973725444515735438643841 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G004082P00AtanP3 : Rat := ((2973209893280910420115184676716880247021608341225054357823869889 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G004082P00AtanP4 : Rat := ((4275308179086845274280853219410993879490117035353736709383226713853963084689247233281 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G004082P00AtanP5 : Rat := ((6147652093945167406133163493318640206301667607857285971743963833634198032934119060293538202854104595203649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G004082P00AtanP6 : Rat := ((8839977069503482729345417224802559772923333022114762423189335611533063760655169218122144768709803026977802763919874340000872321 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G004082P00AtanH6_exact : hsum (-q11EdgeS002G004082P00AtanDown ^ 2) 6 0 = q11EdgeS002G004082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G004082P00AtanDown = N3.frac (37920226977) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37920226977 : Int) * (37920226977 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1437943613987198558529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanDown) = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P00AtanDown ^ 2) = (q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanDown) := pow_two q11EdgeS002G004082P00AtanDown
  have hBridge8 : (q11EdgeS002G004082P00AtanDown ^ 2) = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P00AtanDown ^ 2)) = N3.frac (-1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G004082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G004082P00AtanH5_exact : hsum (-q11EdgeS002G004082P00AtanDown ^ 2) 5 1 = q11EdgeS002G004082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G004082P00AtanDown = N3.frac (37920226977) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37920226977 : Int) * (37920226977 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1437943613987198558529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanDown) = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P00AtanDown ^ 2) = (q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanDown) := pow_two q11EdgeS002G004082P00AtanDown
  have hBridge8 : (q11EdgeS002G004082P00AtanDown ^ 2) = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P00AtanDown ^ 2)) = N3.frac (-1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1437943613987198558529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P00AtanDown ^ 2)) * q11EdgeS002G004082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082P00AtanDown ^ 2)) * q11EdgeS002G004082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082P00AtanDown ^ 2)) * q11EdgeS002G004082P00AtanH6)) = q11EdgeS002G004082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P00AtanDown ^ 2) 5 0 q11EdgeS002G004082P00AtanH6 q11EdgeS002G004082P00AtanH5 q11EdgeS002G004082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e5d195aee88a61b5 : q11EdgeS002G004082P00AtanH4 = N3.frac (3311604511414345443415223) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G004082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P00AtanH4_exact : hsum (-q11EdgeS002G004082P00AtanDown ^ 2) 4 2 = q11EdgeS002G004082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G004082P00AtanDown = N3.frac (37920226977) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37920226977 : Int) * (37920226977 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1437943613987198558529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanDown) = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P00AtanDown ^ 2) = (q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanDown) := pow_two q11EdgeS002G004082P00AtanDown
  have hBridge8 : (q11EdgeS002G004082P00AtanDown ^ 2) = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P00AtanDown ^ 2)) = N3.frac (-1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P00AtanH4 = N3.frac (3311604511414345443415223) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e5d195aee88a61b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1437943613987198558529 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1437943613987198558529 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P00AtanDown ^ 2)) * q11EdgeS002G004082P00AtanH5) = N3.frac (-1437943613987198558529) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1437943613987198558529 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3311604511414345443415223 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082P00AtanDown ^ 2)) * q11EdgeS002G004082P00AtanH5)) = N3.frac (3311604511414345443415223) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3311604511414345443415223 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3311604511414345443415223 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082P00AtanDown ^ 2)) * q11EdgeS002G004082P00AtanH5)) = q11EdgeS002G004082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P00AtanDown ^ 2) 4 1 q11EdgeS002G004082P00AtanH5 q11EdgeS002G004082P00AtanH4 q11EdgeS002G004082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d0622f6522d9ec6b : q11EdgeS002G004082P00AtanH3 = N3.frac (1001078675230031735844017029627968368750908555655) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G004082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P00AtanH3_exact : hsum (-q11EdgeS002G004082P00AtanDown ^ 2) 3 3 = q11EdgeS002G004082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G004082P00AtanDown = N3.frac (37920226977) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37920226977 : Int) * (37920226977 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1437943613987198558529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanDown) = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P00AtanDown ^ 2) = (q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanDown) := pow_two q11EdgeS002G004082P00AtanDown
  have hBridge8 : (q11EdgeS002G004082P00AtanDown ^ 2) = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P00AtanDown ^ 2)) = N3.frac (-1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P00AtanH3 = N3.frac (1001078675230031735844017029627968368750908555655) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d0622f6522d9ec6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P00AtanH4 = N3.frac (3311604511414345443415223) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e5d195aee88a61b5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1437943613987198558529 : Int) * (3311604511414345443415223 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-529100062137717203002327552068029608935009663 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P00AtanDown ^ 2)) * q11EdgeS002G004082P00AtanH4) = N3.frac (-529100062137717203002327552068029608935009663) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-529100062137717203002327552068029608935009663 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1001078675230031735844017029627968368750908555655 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082P00AtanDown ^ 2)) * q11EdgeS002G004082P00AtanH4)) = N3.frac (1001078675230031735844017029627968368750908555655) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1001078675230031735844017029627968368750908555655 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1001078675230031735844017029627968368750908555655 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082P00AtanDown ^ 2)) * q11EdgeS002G004082P00AtanH4)) = q11EdgeS002G004082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P00AtanDown ^ 2) 3 2 q11EdgeS002G004082P00AtanH4 q11EdgeS002G004082P00AtanH3 q11EdgeS002G004082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_56929920a30ffbba : q11EdgeS002G004082P00AtanH2 = N3.frac (2118540401370764702202377726985659308380696281406854725310473914073025693) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G004082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P00AtanH2_exact : hsum (-q11EdgeS002G004082P00AtanDown ^ 2) 2 4 = q11EdgeS002G004082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G004082P00AtanDown = N3.frac (37920226977) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37920226977 : Int) * (37920226977 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1437943613987198558529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanDown) = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P00AtanDown ^ 2) = (q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanDown) := pow_two q11EdgeS002G004082P00AtanDown
  have hBridge8 : (q11EdgeS002G004082P00AtanDown ^ 2) = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P00AtanDown ^ 2)) = N3.frac (-1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P00AtanH2 = N3.frac (2118540401370764702202377726985659308380696281406854725310473914073025693) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_56929920a30ffbba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P00AtanH3 = N3.frac (1001078675230031735844017029627968368750908555655) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d0622f6522d9ec6b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1437943613987198558529 : Int) * (1001078675230031735844017029627968368750908555655 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1439494688145788865505415719132906194849056404324866735916709371431495 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P00AtanDown ^ 2)) * q11EdgeS002G004082P00AtanH3) = N3.frac (-1439494688145788865505415719132906194849056404324866735916709371431495) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1439494688145788865505415719132906194849056404324866735916709371431495 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2118540401370764702202377726985659308380696281406854725310473914073025693 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082P00AtanDown ^ 2)) * q11EdgeS002G004082P00AtanH3)) = N3.frac (2118540401370764702202377726985659308380696281406854725310473914073025693) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2118540401370764702202377726985659308380696281406854725310473914073025693 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2118540401370764702202377726985659308380696281406854725310473914073025693 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082P00AtanDown ^ 2)) * q11EdgeS002G004082P00AtanH3)) = q11EdgeS002G004082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P00AtanDown ^ 2) 2 3 q11EdgeS002G004082P00AtanH3 q11EdgeS002G004082P00AtanH2 q11EdgeS002G004082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b9c418da46488fad : q11EdgeS002G004082P00AtanH1 = N3.frac (3203185228317056275865258840507165661485333684183944974208608254206633243842412463041856782200169) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G004082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P00AtanH1_exact : hsum (-q11EdgeS002G004082P00AtanDown ^ 2) 1 5 = q11EdgeS002G004082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G004082P00AtanDown = N3.frac (37920226977) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37920226977 : Int) * (37920226977 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1437943613987198558529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanDown) = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P00AtanDown ^ 2) = (q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanDown) := pow_two q11EdgeS002G004082P00AtanDown
  have hBridge8 : (q11EdgeS002G004082P00AtanDown ^ 2) = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P00AtanDown ^ 2)) = N3.frac (-1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P00AtanH1 = N3.frac (3203185228317056275865258840507165661485333684183944974208608254206633243842412463041856782200169) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b9c418da46488fad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P00AtanH2 = N3.frac (2118540401370764702202377726985659308380696281406854725310473914073025693) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_56929920a30ffbba
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1437943613987198558529 : Int) * (2118540401370764702202377726985659308380696281406854725310473914073025693 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-3046341641124967578876424095629107788796637963829951864853262935750630210792996380371181285597 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P00AtanDown ^ 2)) * q11EdgeS002G004082P00AtanH2) = N3.frac (-3046341641124967578876424095629107788796637963829951864853262935750630210792996380371181285597) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-3046341641124967578876424095629107788796637963829951864853262935750630210792996380371181285597 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3203185228317056275865258840507165661485333684183944974208608254206633243842412463041856782200169 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082P00AtanDown ^ 2)) * q11EdgeS002G004082P00AtanH2)) = N3.frac (3203185228317056275865258840507165661485333684183944974208608254206633243842412463041856782200169) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3203185228317056275865258840507165661485333684183944974208608254206633243842412463041856782200169 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3203185228317056275865258840507165661485333684183944974208608254206633243842412463041856782200169 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082P00AtanDown ^ 2)) * q11EdgeS002G004082P00AtanH2)) = q11EdgeS002G004082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P00AtanDown ^ 2) 1 4 q11EdgeS002G004082P00AtanH2 q11EdgeS002G004082P00AtanH1 q11EdgeS002G004082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b4d9868d1b0c2aaf : q11EdgeS002G004082P00AtanH0 = N3.frac (969330099431334421906909548498732703809416807784048675571943390356288284180920366759056174700239571188458558300513215773) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G004082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P00AtanH0_exact : hsum (-q11EdgeS002G004082P00AtanDown ^ 2) 0 6 = q11EdgeS002G004082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G004082P00AtanDown = N3.frac (37920226977) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37920226977 : Int) * (37920226977 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1437943613987198558529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanDown) = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P00AtanDown ^ 2) = (q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanDown) := pow_two q11EdgeS002G004082P00AtanDown
  have hBridge8 : (q11EdgeS002G004082P00AtanDown ^ 2) = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P00AtanDown ^ 2)) = N3.frac (-1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P00AtanH0 = N3.frac (969330099431334421906909548498732703809416807784048675571943390356288284180920366759056174700239571188458558300513215773) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b4d9868d1b0c2aaf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P00AtanH1 = N3.frac (3203185228317056275865258840507165661485333684183944974208608254206633243842412463041856782200169) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b9c418da46488fad
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1437943613987198558529 : Int) * (3203185228317056275865258840507165661485333684183944974208608254206633243842412463041856782200169 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1535333247825545883645999568805940347747967840219930326302559124326300268770902706191345820124750201016755380646730467 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P00AtanDown ^ 2)) * q11EdgeS002G004082P00AtanH1) = N3.frac (-1535333247825545883645999568805940347747967840219930326302559124326300268770902706191345820124750201016755380646730467) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1535333247825545883645999568805940347747967840219930326302559124326300268770902706191345820124750201016755380646730467 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969330099431334421906909548498732703809416807784048675571943390356288284180920366759056174700239571188458558300513215773 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082P00AtanDown ^ 2)) * q11EdgeS002G004082P00AtanH1)) = N3.frac (969330099431334421906909548498732703809416807784048675571943390356288284180920366759056174700239571188458558300513215773) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969330099431334421906909548498732703809416807784048675571943390356288284180920366759056174700239571188458558300513215773 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969330099431334421906909548498732703809416807784048675571943390356288284180920366759056174700239571188458558300513215773 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082P00AtanDown ^ 2)) * q11EdgeS002G004082P00AtanH1)) = q11EdgeS002G004082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P00AtanDown ^ 2) 0 5 q11EdgeS002G004082P00AtanH1 q11EdgeS002G004082P00AtanH0 q11EdgeS002G004082P00AtanH1_exact hBridge33
theorem q11EdgeS002G004082P00AtanP0_exact : (q11EdgeS002G004082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G004082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G004082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e6047d74eac713b0 : q11EdgeS002G004082P00AtanP1 = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G004082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P00AtanP1_exact : (q11EdgeS002G004082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G004082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G004082P00AtanP1 = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e6047d74eac713b0
  have hBridge2 : q11EdgeS002G004082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082P00AtanDown = N3.frac (37920226977) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37920226977 : Int) * (37920226977 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1437943613987198558529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanDown) = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P00AtanDown ^ 2) = (q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanDown) := pow_two q11EdgeS002G004082P00AtanDown
  have hBridge10 : (q11EdgeS002G004082P00AtanDown ^ 2) = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1437943613987198558529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1437943613987198558529 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P00AtanP0 * (q11EdgeS002G004082P00AtanDown ^ 2)) = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1437943613987198558529 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1437943613987198558529 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P00AtanP0 * (q11EdgeS002G004082P00AtanDown ^ 2)) = q11EdgeS002G004082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P00AtanDown ^ 2) 0 q11EdgeS002G004082P00AtanP0 q11EdgeS002G004082P00AtanP1 q11EdgeS002G004082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8f524b634da5e2ea : q11EdgeS002G004082P00AtanP2 = N3.frac (2067681837006565493973725444515735438643841) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G004082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P00AtanP2_exact : (q11EdgeS002G004082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G004082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G004082P00AtanP2 = N3.frac (2067681837006565493973725444515735438643841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8f524b634da5e2ea
  have hBridge2 : q11EdgeS002G004082P00AtanP1 = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e6047d74eac713b0
  have hBridge3 : q11EdgeS002G004082P00AtanDown = N3.frac (37920226977) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37920226977 : Int) * (37920226977 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1437943613987198558529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanDown) = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P00AtanDown ^ 2) = (q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanDown) := pow_two q11EdgeS002G004082P00AtanDown
  have hBridge10 : (q11EdgeS002G004082P00AtanDown ^ 2) = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1437943613987198558529 : Int) * (1437943613987198558529 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2067681837006565493973725444515735438643841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P00AtanP1 * (q11EdgeS002G004082P00AtanDown ^ 2)) = N3.frac (2067681837006565493973725444515735438643841) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2067681837006565493973725444515735438643841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2067681837006565493973725444515735438643841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P00AtanP1 * (q11EdgeS002G004082P00AtanDown ^ 2)) = q11EdgeS002G004082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P00AtanDown ^ 2) 1 q11EdgeS002G004082P00AtanP1 q11EdgeS002G004082P00AtanP2 q11EdgeS002G004082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_eee40f2935a50596 : q11EdgeS002G004082P00AtanP3 = N3.frac (2973209893280910420115184676716880247021608341225054357823869889) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G004082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P00AtanP3_exact : (q11EdgeS002G004082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G004082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G004082P00AtanP3 = N3.frac (2973209893280910420115184676716880247021608341225054357823869889) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_eee40f2935a50596
  have hBridge2 : q11EdgeS002G004082P00AtanP2 = N3.frac (2067681837006565493973725444515735438643841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8f524b634da5e2ea
  have hBridge3 : q11EdgeS002G004082P00AtanDown = N3.frac (37920226977) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37920226977 : Int) * (37920226977 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1437943613987198558529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanDown) = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P00AtanDown ^ 2) = (q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanDown) := pow_two q11EdgeS002G004082P00AtanDown
  have hBridge10 : (q11EdgeS002G004082P00AtanDown ^ 2) = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2067681837006565493973725444515735438643841 : Int) * (1437943613987198558529 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2973209893280910420115184676716880247021608341225054357823869889 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P00AtanP2 * (q11EdgeS002G004082P00AtanDown ^ 2)) = N3.frac (2973209893280910420115184676716880247021608341225054357823869889) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2973209893280910420115184676716880247021608341225054357823869889 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2973209893280910420115184676716880247021608341225054357823869889 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P00AtanP2 * (q11EdgeS002G004082P00AtanDown ^ 2)) = q11EdgeS002G004082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P00AtanDown ^ 2) 2 q11EdgeS002G004082P00AtanP2 q11EdgeS002G004082P00AtanP3 q11EdgeS002G004082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7cf40fd8b7afe62c : q11EdgeS002G004082P00AtanP4 = N3.frac (4275308179086845274280853219410993879490117035353736709383226713853963084689247233281) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G004082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P00AtanP4_exact : (q11EdgeS002G004082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G004082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G004082P00AtanP4 = N3.frac (4275308179086845274280853219410993879490117035353736709383226713853963084689247233281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7cf40fd8b7afe62c
  have hBridge2 : q11EdgeS002G004082P00AtanP3 = N3.frac (2973209893280910420115184676716880247021608341225054357823869889) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_eee40f2935a50596
  have hBridge3 : q11EdgeS002G004082P00AtanDown = N3.frac (37920226977) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37920226977 : Int) * (37920226977 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1437943613987198558529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanDown) = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P00AtanDown ^ 2) = (q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanDown) := pow_two q11EdgeS002G004082P00AtanDown
  have hBridge10 : (q11EdgeS002G004082P00AtanDown ^ 2) = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2973209893280910420115184676716880247021608341225054357823869889 : Int) * (1437943613987198558529 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (4275308179086845274280853219410993879490117035353736709383226713853963084689247233281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P00AtanP3 * (q11EdgeS002G004082P00AtanDown ^ 2)) = N3.frac (4275308179086845274280853219410993879490117035353736709383226713853963084689247233281) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4275308179086845274280853219410993879490117035353736709383226713853963084689247233281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (4275308179086845274280853219410993879490117035353736709383226713853963084689247233281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P00AtanP3 * (q11EdgeS002G004082P00AtanDown ^ 2)) = q11EdgeS002G004082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P00AtanDown ^ 2) 3 q11EdgeS002G004082P00AtanP3 q11EdgeS002G004082P00AtanP4 q11EdgeS002G004082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7abbd86d85a859ab : q11EdgeS002G004082P00AtanP5 = N3.frac (6147652093945167406133163493318640206301667607857285971743963833634198032934119060293538202854104595203649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G004082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P00AtanP5_exact : (q11EdgeS002G004082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G004082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G004082P00AtanP5 = N3.frac (6147652093945167406133163493318640206301667607857285971743963833634198032934119060293538202854104595203649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7abbd86d85a859ab
  have hBridge2 : q11EdgeS002G004082P00AtanP4 = N3.frac (4275308179086845274280853219410993879490117035353736709383226713853963084689247233281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7cf40fd8b7afe62c
  have hBridge3 : q11EdgeS002G004082P00AtanDown = N3.frac (37920226977) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37920226977 : Int) * (37920226977 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1437943613987198558529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanDown) = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P00AtanDown ^ 2) = (q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanDown) := pow_two q11EdgeS002G004082P00AtanDown
  have hBridge10 : (q11EdgeS002G004082P00AtanDown ^ 2) = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4275308179086845274280853219410993879490117035353736709383226713853963084689247233281 : Int) * (1437943613987198558529 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (6147652093945167406133163493318640206301667607857285971743963833634198032934119060293538202854104595203649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P00AtanP4 * (q11EdgeS002G004082P00AtanDown ^ 2)) = N3.frac (6147652093945167406133163493318640206301667607857285971743963833634198032934119060293538202854104595203649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6147652093945167406133163493318640206301667607857285971743963833634198032934119060293538202854104595203649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (6147652093945167406133163493318640206301667607857285971743963833634198032934119060293538202854104595203649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P00AtanP4 * (q11EdgeS002G004082P00AtanDown ^ 2)) = q11EdgeS002G004082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P00AtanDown ^ 2) 4 q11EdgeS002G004082P00AtanP4 q11EdgeS002G004082P00AtanP5 q11EdgeS002G004082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4667e916c16bf9b2 : q11EdgeS002G004082P00AtanP6 = N3.frac (8839977069503482729345417224802559772923333022114762423189335611533063760655169218122144768709803026977802763919874340000872321) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G004082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P00AtanP6_exact : (q11EdgeS002G004082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G004082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G004082P00AtanP6 = N3.frac (8839977069503482729345417224802559772923333022114762423189335611533063760655169218122144768709803026977802763919874340000872321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4667e916c16bf9b2
  have hBridge2 : q11EdgeS002G004082P00AtanP5 = N3.frac (6147652093945167406133163493318640206301667607857285971743963833634198032934119060293538202854104595203649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7abbd86d85a859ab
  have hBridge3 : q11EdgeS002G004082P00AtanDown = N3.frac (37920226977) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37920226977 : Int) * (37920226977 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1437943613987198558529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanDown) = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P00AtanDown ^ 2) = (q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanDown) := pow_two q11EdgeS002G004082P00AtanDown
  have hBridge10 : (q11EdgeS002G004082P00AtanDown ^ 2) = N3.frac (1437943613987198558529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6147652093945167406133163493318640206301667607857285971743963833634198032934119060293538202854104595203649 : Int) * (1437943613987198558529 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (8839977069503482729345417224802559772923333022114762423189335611533063760655169218122144768709803026977802763919874340000872321 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P00AtanP5 * (q11EdgeS002G004082P00AtanDown ^ 2)) = N3.frac (8839977069503482729345417224802559772923333022114762423189335611533063760655169218122144768709803026977802763919874340000872321) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8839977069503482729345417224802559772923333022114762423189335611533063760655169218122144768709803026977802763919874340000872321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (8839977069503482729345417224802559772923333022114762423189335611533063760655169218122144768709803026977802763919874340000872321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P00AtanP5 * (q11EdgeS002G004082P00AtanDown ^ 2)) = q11EdgeS002G004082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P00AtanDown ^ 2) 5 q11EdgeS002G004082P00AtanP5 q11EdgeS002G004082P00AtanP6 q11EdgeS002G004082P00AtanP5_exact hBridge19
def q11EdgeS002G004082P00AtanSeries : QI := ⟨((144419434754441553240904887008702823400201199835274893332641699216980816416904084002599319755807555355710106296292549107256257408739302195722244116851894367 : Rat) / (5005 * 2 ^ 507)), ((144419434756349080825159229438066341781367525816862900844833026258367825317315588228501830671842504076181709183209093546350491754908404123146221580219144097 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G004082P00AtanShifted : QI := ⟨((144419434754441553240904887008702823400201199835274893332641699216980816416904084002599319755807555355710106296292549107256257408739302195722244116851894367 : Rat) / (5005 * 2 ^ 507)), ((144419434756349080825159229438066341781367525816862900844833026258367825317315588228501830671842504076181709183209093546350491754908404123146221580219144097 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G004082P00AtanPositive : QI := ⟨((60074663161430982680721212553925223771916212017231199235901014840477073520025842075946594104786498330894705358353445517069369358474480194542729767504066534319264512077219 : Rat) / (95462799072265625 * 2 ^ 507)), ((60074663161467365882220000762401794664616265713262124473872734102471857952133469622947251123308348959836693228506012057506685386550013152513934566765827814780164283568733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS002G004082P00AtanValue : QI := ⟨((1651388306837 : Rat) / 1099511627776), ((1651388306839 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3e12aeb5d587e0d0 : q11EdgeS002G004082P00AtanSeries.lo = N3.frac (144419434754441553240904887008702823400201199835274893332641699216980816416904084002599319755807555355710106296292549107256257408739302195722244116851894367) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G004082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73b5c85582964c8f : q11EdgeS002G004082P00AtanSeries.hi = N3.frac (144419434756349080825159229438066341781367525816862900844833026258367825317315588228501830671842504076181709183209093546350491754908404123146221580219144097) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G004082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P00AtanSeries_exact : atser q11EdgeS002G004082P00AtanRatio = q11EdgeS002G004082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G004082P00AtanRatio q11EdgeS002G004082P00AtanDown q11EdgeS002G004082P00AtanUp q11EdgeS002G004082P00AtanH0 q11EdgeS002G004082P00AtanP6 q11EdgeS002G004082P00AtanSeries
    q11EdgeS002G004082P00AtanDown_exact q11EdgeS002G004082P00AtanUp_exact q11EdgeS002G004082P00AtanH0_exact q11EdgeS002G004082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P00AtanDown = N3.frac (37920226977) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G004082P00AtanUp = N3.frac (75840453955) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G004082P00AtanH0 = N3.frac (969330099431334421906909548498732703809416807784048675571943390356288284180920366759056174700239571188458558300513215773) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b4d9868d1b0c2aaf
  have hBridge7 : q11EdgeS002G004082P00AtanP6 = N3.frac (8839977069503482729345417224802559772923333022114762423189335611533063760655169218122144768709803026977802763919874340000872321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4667e916c16bf9b2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (37920226977 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37920226977 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G004082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (37920226977 : Int) * (969330099431334421906909548498732703809416807784048675571943390356288284180920366759056174700239571188458558300513215773 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (36757217386074179904703091243680533725305997901169906177704328655305364635386378840265496014926449475743498173513648517700336508221 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanH0) = N3.frac (36757217386074179904703091243680533725305997901169906177704328655305364635386378840265496014926449475743498173513648517700336508221) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (37920226977 : Int) * (8839977069503482729345417224802559772923333022114762423189335611533063760655169218122144768709803026977802763919874340000872321 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (335213936947047369788777679799278500599862367017951151629770134635162876744257218979535351339528898227959935148579581214151148790316803617 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanP6) = N3.frac (335213936947047369788777679799278500599862367017951151629770134635162876744257218979535351339528898227959935148579581214151148790316803617) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (335213936947047369788777679799278500599862367017951151629770134635162876744257218979535351339528898227959935148579581214151148790316803617 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (335213936947047369788777679799278500599862367017951151629770134635162876744257218979535351339528898227959935148579581214151148790316803617 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanP6) / (13 : Rat)) = N3.frac (335213936947047369788777679799278500599862367017951151629770134635162876744257218979535351339528898227959935148579581214151148790316803617) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((36757217386074179904703091243680533725305997901169906177704328655305364635386378840265496014926449475743498173513648517700336508221 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (335213936947047369788777679799278500599862367017951151629770134635162876744257218979535351339528898227959935148579581214151148790316803617 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (144419434754441553240904887008702823400201199835274893332641699216980816416904084002599319755807555355710106296292549107256257408739302195722244116851894367 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanH0) - ((q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanP6) / (13 : Rat))) = N3.frac (144419434754441553240904887008702823400201199835274893332641699216980816416904084002599319755807555355710106296292549107256257408739302195722244116851894367) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((36757217386074179904703091243680533725305997901169906177704328655305364635386378840265496014926449475743498173513648517700336508221 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (335213936947047369788777679799278500599862367017951151629770134635162876744257218979535351339528898227959935148579581214151148790316803617 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (144419434754441811355636336235177560759014645279720355226664303039367571339907753078014412833866169597930637733544184636406321815016837092106812660790679457 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanH0) + ((q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanP6) / (13 : Rat))) = N3.frac (144419434754441811355636336235177560759014645279720355226664303039367571339907753078014412833866169597930637733544184636406321815016837092106812660790679457) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((75840453955 : Int) * 549755813888 - (37920226977 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G004082P00AtanUp - q11EdgeS002G004082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((144419434754441811355636336235177560759014645279720355226664303039367571339907753078014412833866169597930637733544184636406321815016837092106812660790679457 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (144419434756349080825159229438066341781367525816862900844833026258367825317315588228501830671842504076181709183209093546350491754908404123146221580219144097 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanH0) + ((q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G004082P00AtanUp - q11EdgeS002G004082P00AtanDown)) = N3.frac (144419434756349080825159229438066341781367525816862900844833026258367825317315588228501830671842504076181709183209093546350491754908404123146221580219144097) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G004082P00AtanSeries.lo = N3.frac (144419434754441553240904887008702823400201199835274893332641699216980816416904084002599319755807555355710106296292549107256257408739302195722244116851894367) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e12aeb5d587e0d0
  have hBridge52 : q11EdgeS002G004082P00AtanSeries.hi = N3.frac (144419434756349080825159229438066341781367525816862900844833026258367825317315588228501830671842504076181709183209093546350491754908404123146221580219144097) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_73b5c85582964c8f
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (144419434754441553240904887008702823400201199835274893332641699216980816416904084002599319755807555355710106296292549107256257408739302195722244116851894367 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (144419434754441553240904887008702823400201199835274893332641699216980816416904084002599319755807555355710106296292549107256257408739302195722244116851894367 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanH0) - ((q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanP6) / (13 : Rat))) = q11EdgeS002G004082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (144419434756349080825159229438066341781367525816862900844833026258367825317315588228501830671842504076181709183209093546350491754908404123146221580219144097 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (144419434756349080825159229438066341781367525816862900844833026258367825317315588228501830671842504076181709183209093546350491754908404123146221580219144097 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanH0) + ((q11EdgeS002G004082P00AtanDown * q11EdgeS002G004082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G004082P00AtanUp - q11EdgeS002G004082P00AtanDown)) = q11EdgeS002G004082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_029358d51b4a6ce6 : q11EdgeS002G004082P00AtanShifted.lo = N3.frac (144419434754441553240904887008702823400201199835274893332641699216980816416904084002599319755807555355710106296292549107256257408739302195722244116851894367) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G004082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e54a3c1cb8f461b1 : q11EdgeS002G004082P00AtanShifted.hi = N3.frac (144419434756349080825159229438066341781367525816862900844833026258367825317315588228501830671842504076181709183209093546350491754908404123146221580219144097) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G004082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P00AtanShifted_exact : atanS q11EdgeS002G004082P00AtanReduced = q11EdgeS002G004082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G004082P00AtanReduced q11EdgeS002G004082P00AtanRatio q11EdgeS002G004082P00AtanIndex q11EdgeS002G004082P00AtanSeries q11EdgeS002G004082P00AtanShifted
    q11EdgeS002G004082P00AtanIndex_exact q11EdgeS002G004082P00AtanRatio_exact q11EdgeS002G004082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P00AtanSeries.lo = N3.frac (144419434754441553240904887008702823400201199835274893332641699216980816416904084002599319755807555355710106296292549107256257408739302195722244116851894367) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e12aeb5d587e0d0
  have hBridge5 : q11EdgeS002G004082P00AtanSeries.hi = N3.frac (144419434756349080825159229438066341781367525816862900844833026258367825317315588228501830671842504076181709183209093546350491754908404123146221580219144097) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_73b5c85582964c8f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (144419434754441553240904887008702823400201199835274893332641699216980816416904084002599319755807555355710106296292549107256257408739302195722244116851894367 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (144419434754441553240904887008702823400201199835274893332641699216980816416904084002599319755807555355710106296292549107256257408739302195722244116851894367 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G004082P00AtanSeries.lo) = N3.frac (144419434754441553240904887008702823400201199835274893332641699216980816416904084002599319755807555355710106296292549107256257408739302195722244116851894367) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (144419434756349080825159229438066341781367525816862900844833026258367825317315588228501830671842504076181709183209093546350491754908404123146221580219144097 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (144419434756349080825159229438066341781367525816862900844833026258367825317315588228501830671842504076181709183209093546350491754908404123146221580219144097 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G004082P00AtanSeries.hi) = N3.frac (144419434756349080825159229438066341781367525816862900844833026258367825317315588228501830671842504076181709183209093546350491754908404123146221580219144097) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G004082P00AtanShifted.lo = N3.frac (144419434754441553240904887008702823400201199835274893332641699216980816416904084002599319755807555355710106296292549107256257408739302195722244116851894367) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_029358d51b4a6ce6
  have hBridge17 : q11EdgeS002G004082P00AtanShifted.hi = N3.frac (144419434756349080825159229438066341781367525816862900844833026258367825317315588228501830671842504076181709183209093546350491754908404123146221580219144097) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e54a3c1cb8f461b1
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (144419434754441553240904887008702823400201199835274893332641699216980816416904084002599319755807555355710106296292549107256257408739302195722244116851894367 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (144419434754441553240904887008702823400201199835274893332641699216980816416904084002599319755807555355710106296292549107256257408739302195722244116851894367 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G004082P00AtanSeries.lo) = q11EdgeS002G004082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (144419434756349080825159229438066341781367525816862900844833026258367825317315588228501830671842504076181709183209093546350491754908404123146221580219144097 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (144419434756349080825159229438066341781367525816862900844833026258367825317315588228501830671842504076181709183209093546350491754908404123146221580219144097 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G004082P00AtanSeries.hi) = q11EdgeS002G004082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G004082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0ff18297579cc57a : q11EdgeS002G004082P00AtanPositive.lo = N3.frac (60074663161430982680721212553925223771916212017231199235901014840477073520025842075946594104786498330894705358353445517069369358474480194542729767504066534319264512077219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G004082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2e99a695e0feeda5 : q11EdgeS002G004082P00AtanPositive.hi = N3.frac (60074663161467365882220000762401794664616265713262124473872734102471857952133469622947251123308348959836693228506012057506685386550013152513934566765827814780164283568733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G004082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P00AtanPositive_exact : atanP q11EdgeS002G004082P00AtanMagnitude = q11EdgeS002G004082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G004082P00AtanMagnitude q11EdgeS002G004082P00AtanReduced q11EdgeS002G004082P00AtanShifted q11EdgeS002G004082P00AtanPositive
    q11EdgeS002G004082P00AtanReduced_exact q11EdgeS002G004082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P00AtanMagnitude = N3.frac (430942854252529601511) (29724925930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt7 : (1 : Int) * 29724925930000000000 < (430942854252529601511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401217928322529601510 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G004082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G004082P00AtanShifted.lo = N3.frac (144419434754441553240904887008702823400201199835274893332641699216980816416904084002599319755807555355710106296292549107256257408739302195722244116851894367) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_029358d51b4a6ce6
  have hBridge24 : q11EdgeS002G004082P00AtanShifted.hi = N3.frac (144419434756349080825159229438066341781367525816862900844833026258367825317315588228501830671842504076181709183209093546350491754908404123146221580219144097) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e54a3c1cb8f461b1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (144419434756349080825159229438066341781367525816862900844833026258367825317315588228501830671842504076181709183209093546350491754908404123146221580219144097 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60074663161430982680721212553925223771916212017231199235901014840477073520025842075946594104786498330894705358353445517069369358474480194542729767504066534319264512077219 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082P00AtanShifted.hi) = N3.frac (60074663161430982680721212553925223771916212017231199235901014840477073520025842075946594104786498330894705358353445517069369358474480194542729767504066534319264512077219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (144419434754441553240904887008702823400201199835274893332641699216980816416904084002599319755807555355710106296292549107256257408739302195722244116851894367 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60074663161467365882220000762401794664616265713262124473872734102471857952133469622947251123308348959836693228506012057506685386550013152513934566765827814780164283568733 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082P00AtanShifted.lo) = N3.frac (60074663161467365882220000762401794664616265713262124473872734102471857952133469622947251123308348959836693228506012057506685386550013152513934566765827814780164283568733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G004082P00AtanPositive.lo = N3.frac (60074663161430982680721212553925223771916212017231199235901014840477073520025842075946594104786498330894705358353445517069369358474480194542729767504066534319264512077219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0ff18297579cc57a
  have hBridge46 : q11EdgeS002G004082P00AtanPositive.hi = N3.frac (60074663161467365882220000762401794664616265713262124473872734102471857952133469622947251123308348959836693228506012057506685386550013152513934566765827814780164283568733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2e99a695e0feeda5
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (60074663161430982680721212553925223771916212017231199235901014840477073520025842075946594104786498330894705358353445517069369358474480194542729767504066534319264512077219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60074663161430982680721212553925223771916212017231199235901014840477073520025842075946594104786498330894705358353445517069369358474480194542729767504066534319264512077219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082P00AtanShifted.hi) = q11EdgeS002G004082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (60074663161467365882220000762401794664616265713262124473872734102471857952133469622947251123308348959836693228506012057506685386550013152513934566765827814780164283568733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60074663161467365882220000762401794664616265713262124473872734102471857952133469622947251123308348959836693228506012057506685386550013152513934566765827814780164283568733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082P00AtanShifted.lo) = q11EdgeS002G004082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G004082P00AtanValue_exact : atanI q11EdgeS002G004082P00AtanArgument = q11EdgeS002G004082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G004082P00AtanArgument q11EdgeS002G004082P00AtanMagnitude q11EdgeS002G004082P00AtanPositive q11EdgeS002G004082P00AtanValue
    q11EdgeS002G004082P00AtanMagnitude_exact q11EdgeS002G004082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P00AtanArgument = N3.frac (430942854252529601511) (29724925930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29724925930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29724925929999999999 rfl
  have hInt7 : (0 : Int) * 29724925930000000000 ≤ (430942854252529601511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 430942854252529601511 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G004082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082P00AtanPositive.lo = N3.frac (60074663161430982680721212553925223771916212017231199235901014840477073520025842075946594104786498330894705358353445517069369358474480194542729767504066534319264512077219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0ff18297579cc57a
  have hBridge10 : q11EdgeS002G004082P00AtanPositive.hi = N3.frac (60074663161467365882220000762401794664616265713262124473872734102471857952133469622947251123308348959836693228506012057506685386550013152513934566765827814780164283568733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2e99a695e0feeda5
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1651388306837 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (60074663161430982680721212553925223771916212017231199235901014840477073520025842075946594104786498330894705358353445517069369358474480194542729767504066534319264512077219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15076934138804023246004565971696575689885111482620067056811303988380676726426970072708419631287264566376190986674177755867933256322013565130319268787891749133473697234944 rfl
  have hInt13 : (60074663161430982680721212553925223771916212017231199235901014840477073520025842075946594104786498330894705358353445517069369358474480194542729767504066534319264512077219 : Int) * 1099511627776 < ((1651388306837 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24921405686684722016241563014197305552410526799717675304916902303907286288722922864769038406044645361700439516398181021966862566461571376842115498264908250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS002G004082P00AtanPositive.lo) = N3.frac (1651388306837) 1099511627776 := root129_rdn_cert (1651388306837 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1651388306839 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (60074663161467365882220000762401794664616265713262124473872734102471857952133469622947251123308348959836693228506012057506685386550013152513934566765827814780164283568733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15082347416950103977307740377100169493157192037927535104261941464974036339507422111669928045889814422995322823988091899897296731194011995320353094029063023354471207927807 rfl
  have hInt17 : (60074663161467365882220000762401794664616265713262124473872734102471857952133469622947251123308348959836693228506012057506685386550013152513934566765827814780164283568733 : Int) * 1099511627776 ≤ (1651388306839 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24915992408538641284938388608793711749138446244410207257466264827313926675642470825807529991442095505081307679084266877937499091589572946652081673023736976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS002G004082P00AtanPositive.hi) = N3.frac (1651388306839) 1099511627776 := root129_rup_cert (1651388306839 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G004082P00AtanValue.lo = N3.frac (1651388306837) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G004082P00AtanValue.hi = N3.frac (1651388306839) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1651388306837 : Int) * 1099511627776 = (1651388306837 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G004082P00AtanPositive.lo) = q11EdgeS002G004082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1651388306839 : Int) * 1099511627776 = (1651388306839 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G004082P00AtanPositive.hi) = q11EdgeS002G004082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G004082P00 : EV := ⟨⟨((-308050170915 : Rat) / 1099511627776), ((-9626567841 : Rat) / 34359738368)⟩, ⟨((1684073568159 : Rat) / 2199023255552), ((1684073568161 : Rat) / 2199023255552)⟩, ⟨((1651388306837 : Rat) / 1099511627776), ((1651388306839 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G004082P00AtU_exact : edge q11EdgeS002G004082P00U q11EdgeS002G004082Y = q11EdgeS002G004082P00 := by
  refine q11Edge082_exact q11EdgeS002G004082P00U q11EdgeS002G004082Y q11EdgeS002G004082P00LogArgument q11EdgeS002G004082P00AtanArgument q11EdgeS002G004082P00LogValue q11EdgeS002G004082P00AtanValue q11EdgeS002G004082P00
    q11EdgeS002G004082P00LogArgument_exact q11EdgeS002G004082P00AtanArgument_exact q11EdgeS002G004082P00LogValue_exact q11EdgeS002G004082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P00U = N3.frac (430942854252529601511) (200842443147102445000) := rfl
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
  have hInt18 : (0 : Int) * 200842443147102445000 ≤ (430942854252529601511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 430942854252529601511 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G004082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40168488629420489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40168488629420488 rfl
  have hInt22 : (0 : Int) * 40168488629420489 ≤ (5944985186000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5944985186000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G004082P00LogValue.lo = N3.frac (1684073568159) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G004082P00LogValue.hi = N3.frac (1684073568161) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1684073568159 : Int) * (2199023255552 : Int) = (1684073568159 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P00LogValue.lo) = N3.frac (1684073568159) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1684073568161 : Int) * (2199023255552 : Int) = (1684073568161 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P00LogValue.hi) = N3.frac (1684073568161) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G004082P00AtanValue.lo = N3.frac (1651388306837) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G004082P00AtanValue.hi = N3.frac (1651388306839) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1684073568159 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-514949687393 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P00LogValue.lo) - (1 : Rat)) = N3.frac (-514949687393) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (441657203182358691039559024640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (430942854252529601511 : Int) * (-514949687393 : Int) * (441657203182358691039559024640000 : Int) = (-221913888081587278977568310450823 : Int) * 200842443147102445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P00LogValue.lo) - (1 : Rat))) = N3.frac (-221913888081587278977568310450823) (441657203182358691039559024640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5944985186000000 : Int) * (1651388306837 : Int) * (345044689986217727374655488 : Int) = (76699054847496777474078125 : Int) * 40168488629420489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G004082Y * q11EdgeS002G004082P00AtanValue.lo) = N3.frac (76699054847496777474078125) (345044689986217727374655488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (441657203182358691039559024640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (441657203182358691039559024640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-221913888081587278977568310450823 : Int) * 345044689986217727374655488 + (76699054847496777474078125 : Int) * 441657203182358691039559024640000) * (441657203182358691039559024640000 : Int) = (-123739097876791403810748310450823 : Int) * 441657203182358691039559024640000 * 345044689986217727374655488 := rfl
  have hBridge57 : ((q11EdgeS002G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P00AtanValue.lo)) = N3.frac (-123739097876791403810748310450823) (441657203182358691039559024640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1684073568161 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-514949687391 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P00LogValue.hi) - (1 : Rat)) = N3.frac (-514949687391) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441657203182358691039559024640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (430942854252529601511 : Int) * (-514949687391 : Int) * (441657203182358691039559024640000 : Int) = (-221913888080725393269063251247801 : Int) * 200842443147102445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P00LogValue.hi) - (1 : Rat))) = N3.frac (-221913888080725393269063251247801) (441657203182358691039559024640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5944985186000000 : Int) * (1651388306839 : Int) * (345044689986217727374655488 : Int) = (76699054847589667867609375 : Int) * 40168488629420489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G004082Y * q11EdgeS002G004082P00AtanValue.hi) = N3.frac (76699054847589667867609375) (345044689986217727374655488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441657203182358691039559024640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441657203182358691039559024640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-221913888080725393269063251247801 : Int) * 345044689986217727374655488 + (76699054847589667867609375 : Int) * 441657203182358691039559024640000) * (441657203182358691039559024640000 : Int) = (-123739097875810618398523251247801 : Int) * 441657203182358691039559024640000 * 345044689986217727374655488 := rfl
  have hBridge77 : ((q11EdgeS002G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P00AtanValue.hi)) = N3.frac (-123739097875810618398523251247801) (441657203182358691039559024640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (441657203182358691039559024640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-308050170915 : Int) * 441657203182358691039559024640000 ≤ (-123739097876791403810748310450823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121774791611832298156507216740352 rfl
  have hInt80 : (-123739097876791403810748310450823 : Int) * 1099511627776 < ((-308050170915 : Int)+1) * 441657203182358691039559024640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 319882411570526392883051807899647 rfl
  have hBridge81 : (rdn ((q11EdgeS002G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P00AtanValue.lo))) = N3.frac (-308050170915) 1099511627776 := root129_rdn_cert (-308050170915 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441657203182358691039559024640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-308050170912 : Int)-1) * 441657203182358691039559024640000 < (-123739097875810618398523251247801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316845350341644930450077645799423 rfl
  have hInt84 : (-123739097875810618398523251247801 : Int) * 1099511627776 ≤ (-308050170912 : Int) * 441657203182358691039559024640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124811852840713760589481378840576 rfl
  have hBridge85 : (rup ((q11EdgeS002G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P00AtanValue.hi))) = N3.frac (-308050170912) 1099511627776 := root129_rup_cert (-308050170912 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G004082P00.g.lo = N3.frac (-308050170915) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-308050170915 : Int) * 1099511627776 = (-308050170915 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P00AtanValue.lo))) = q11EdgeS002G004082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G004082P00.g.hi = N3.frac (-9626567841) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-308050170912 : Int) * 34359738368 = (-9626567841 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P00AtanValue.hi))) = q11EdgeS002G004082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G004082P00.l.lo = N3.frac (1684073568159) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1684073568159 : Int) * 2199023255552 = (1684073568159 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P00LogValue.lo) = q11EdgeS002G004082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G004082P00.l.hi = N3.frac (1684073568161) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1684073568161 : Int) * 2199023255552 = (1684073568161 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P00LogValue.hi) = q11EdgeS002G004082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G004082P00.a.lo = N3.frac (1651388306837) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1651388306837 : Int) * 1099511627776 = (1651388306837 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G004082P00AtanValue.lo = q11EdgeS002G004082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G004082P00.a.hi = N3.frac (1651388306839) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1651388306839 : Int) * 1099511627776 = (1651388306839 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G004082P00AtanValue.hi = q11EdgeS002G004082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G004082P00_exact : edge (q11EdgeS002G004082X - pinnedEdge 0) q11EdgeS002G004082Y = q11EdgeS002G004082P00 := by
  rw [q11EdgeS002G004082P00U_exact]
  exact q11EdgeS002G004082P00AtU_exact

end Li2Lean.P0.Q11Data
end
