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
def q11EdgeS002G004082P01U : Rat := ((202918774429570897943 : Rat) / 100421221573551222500)
def q11EdgeS002G004082P01LogArgument : Rat := ((41396921821385072689101520123555321631249 : Rat) / 10084421742324269467946349831244506250000)
def q11EdgeS002G004082P01AtanArgument : Rat := ((28988396347081556849 : Rat) / 2123208995000000000)
theorem q11EdgeS002G004082P01U_exact : q11EdgeS002G004082X - pinnedEdge 1 = q11EdgeS002G004082P01U := by
  have hBridge1 : q11EdgeS002G004082X = N3.frac (481153465039305212761) (200842443147102445000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200842443147102445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (100421221573551222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481153465039305212761 : Int) * 32 - (12 : Int) * 200842443147102445000) * (100421221573551222500 : Int) = (202918774429570897943 : Int) * 200842443147102445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G004082X - pinnedEdge 1) = N3.frac (202918774429570897943) (100421221573551222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G004082P01U = N3.frac (202918774429570897943) (100421221573551222500) := rfl
  have hInt9 : (100421221573551222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (100421221573551222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (202918774429570897943 : Int) * 100421221573551222500 = (202918774429570897943 : Int) * 100421221573551222500 := rfl
  have hBridge12 : (q11EdgeS002G004082X - pinnedEdge 1) = q11EdgeS002G004082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G004082P01LogArgument_exact : q11EdgeS002G004082P01U ^ 2 + q11EdgeS002G004082Y ^ 2 = q11EdgeS002G004082P01LogArgument := by
  have hBridge1 : q11EdgeS002G004082P01U = N3.frac (202918774429570897943) (100421221573551222500) := rfl
  have hInt2 : (100421221573551222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (100421221573551222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10084421742324269467946349831244506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (202918774429570897943 : Int) * (202918774429570897943 : Int) * (10084421742324269467946349831244506250000 : Int) = (41176029015999076097876520123555321631249 : Int) * 100421221573551222500 * 100421221573551222500 := rfl
  have hBridge6 : (q11EdgeS002G004082P01U * q11EdgeS002G004082P01U) = N3.frac (41176029015999076097876520123555321631249) (10084421742324269467946349831244506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P01U ^ 2) = (q11EdgeS002G004082P01U * q11EdgeS002G004082P01U) := pow_two q11EdgeS002G004082P01U
  have hBridge8 : (q11EdgeS002G004082P01U ^ 2) = N3.frac (41176029015999076097876520123555321631249) (10084421742324269467946349831244506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082Y = N3.frac (5944985186000000) (40168488629420489) := rfl
  have hInt10 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1613507478771883114871415972999121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5944985186000000 : Int) * (5944985186000000 : Int) * (1613507478771883114871415972999121 : Int) = (35342848861759454596000000000000 : Int) * 40168488629420489 * 40168488629420489 := rfl
  have hBridge14 : (q11EdgeS002G004082Y * q11EdgeS002G004082Y) = N3.frac (35342848861759454596000000000000) (1613507478771883114871415972999121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G004082Y ^ 2) = (q11EdgeS002G004082Y * q11EdgeS002G004082Y) := pow_two q11EdgeS002G004082Y
  have hBridge16 : (q11EdgeS002G004082Y ^ 2) = N3.frac (35342848861759454596000000000000) (1613507478771883114871415972999121) := hBridge15.trans hBridge14
  have hInt17 : (10084421742324269467946349831244506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1613507478771883114871415972999121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10084421742324269467946349831244506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((41176029015999076097876520123555321631249 : Int) * 1613507478771883114871415972999121 + (35342848861759454596000000000000 : Int) * 10084421742324269467946349831244506250000) * (10084421742324269467946349831244506250000 : Int) = (41396921821385072689101520123555321631249 : Int) * 10084421742324269467946349831244506250000 * 1613507478771883114871415972999121 := rfl
  have hBridge21 : ((q11EdgeS002G004082P01U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = N3.frac (41396921821385072689101520123555321631249) (10084421742324269467946349831244506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G004082P01LogArgument = N3.frac (41396921821385072689101520123555321631249) (10084421742324269467946349831244506250000) := rfl
  have hInt23 : (10084421742324269467946349831244506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10084421742324269467946349831244506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41396921821385072689101520123555321631249 : Int) * 10084421742324269467946349831244506250000 = (41396921821385072689101520123555321631249 : Int) * 10084421742324269467946349831244506250000 := rfl
  have hBridge26 : ((q11EdgeS002G004082P01U ^ 2) + (q11EdgeS002G004082Y ^ 2)) = q11EdgeS002G004082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G004082P01AtanArgument_exact : q11EdgeS002G004082P01U / q11EdgeS002G004082Y = q11EdgeS002G004082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G004082P01U = N3.frac (202918774429570897943) (100421221573551222500) := rfl
  have hBridge2 : q11EdgeS002G004082Y = N3.frac (5944985186000000) (40168488629420489) := rfl
  have hInt3 : (100421221573551222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2123208995000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5944985186000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (202918774429570897943 : Int) * 40168488629420489 * (2123208995000000000 : Int) = (28988396347081556849 : Int) * 100421221573551222500 * (5944985186000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G004082P01U / q11EdgeS002G004082Y) = N3.frac (28988396347081556849) (2123208995000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G004082P01AtanArgument = N3.frac (28988396347081556849) (2123208995000000000) := rfl
  have hInt10 : (2123208995000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2123208995000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (28988396347081556849 : Int) * 2123208995000000000 = (28988396347081556849 : Int) * 2123208995000000000 := rfl
  have hBridge13 : (q11EdgeS002G004082P01U / q11EdgeS002G004082Y) = q11EdgeS002G004082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G004082P01LogK : Int := 2
def q11EdgeS002G004082P01LogDown : Rat := ((1128383908859 : Rat) / 1099511627776)
def q11EdgeS002G004082P01LogUp : Rat := ((282095977215 : Rat) / 274877906944)
def q11EdgeS002G004082P01LogY : Rat := ((28872281083 : Rat) / 2227895536635)
theorem q11EdgeS002G004082P01LogK_exact : logRed q11EdgeS002G004082P01LogArgument = q11EdgeS002G004082P01LogK := by
  have hBridge1 : q11EdgeS002G004082P01LogArgument = N3.frac (41396921821385072689101520123555321631249) (10084421742324269467946349831244506250000) := rfl
  have hInt2 : (10084421742324269467946349831244506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3333922596550781884768282430815682568751 : Int) * 41396921821385072689101520123555321631249 + (13685874769469149909915540305009844870866 : Int) * 10084421742324269467946349831244506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G004082P01LogArgument.num = (41396921821385072689101520123555321631249 : Int) ∧ q11EdgeS002G004082P01LogArgument.den = (10084421742324269467946349831244506250000 : Nat) := N3.canonical hInt2 (-3333922596550781884768282430815682568751) (13685874769469149909915540305009844870866) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 41396921821385072689101520123555321631249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (41396921821385072689101520123555321631249 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 41396921821385072689101520123555321631249 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 10084421742324269467946349831244506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (10084421742324269467946349831244506250000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 10084421742324269467946349831244506250000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (10084421742324269467946349831244506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41396921821385072689101520123555321631249 : Int) * 1 * (40337686969297077871785399324978025000000 : Int) = (41396921821385072689101520123555321631249 : Int) * 10084421742324269467946349831244506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G004082P01LogArgument / pow2z (2 : Int)) = N3.frac (41396921821385072689101520123555321631249) (40337686969297077871785399324978025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (40337686969297077871785399324978025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40337686969297077871785399324978024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (41396921821385072689101520123555321631249 : Int) * 3 ≤ (4 : Int) * 40337686969297077871785399324978025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37159982413033093419837036929246135106253 rfl
  have hBridge42 : (q11EdgeS002G004082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (40337686969297077871785399324978025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40337686969297077871785399324978024999999 rfl
  have hInt45 : (2 : Int) * 40337686969297077871785399324978025000000 ≤ (41396921821385072689101520123555321631249 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43515391525561062323733761720709914893747 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G004082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G004082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G004082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 41396921821385072689101520123555321631249 : Int) - (Nat.log2 10084421742324269467946349831244506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G004082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G004082P01LogDown_exact : rdn (q11EdgeS002G004082P01LogArgument / pow2z q11EdgeS002G004082P01LogK) = q11EdgeS002G004082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G004082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G004082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P01LogArgument = N3.frac (41396921821385072689101520123555321631249) (10084421742324269467946349831244506250000) := rfl
  have hInt10 : (10084421742324269467946349831244506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41396921821385072689101520123555321631249 : Int) * 1 * (40337686969297077871785399324978025000000 : Int) = (41396921821385072689101520123555321631249 : Int) * 10084421742324269467946349831244506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P01LogArgument / pow2z q11EdgeS002G004082P01LogK) = N3.frac (41396921821385072689101520123555321631249) (40337686969297077871785399324978025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40337686969297077871785399324978025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1128383908859 : Int) * 40337686969297077871785399324978025000000 ≤ (41396921821385072689101520123555321631249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 730150730372246443408443383988142972224 rfl
  have hInt18 : (41396921821385072689101520123555321631249 : Int) * 1099511627776 < ((1128383908859 : Int)+1) * 40337686969297077871785399324978025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39607536238924831428376955940989882027775 rfl
  have hBridge19 : (rdn (q11EdgeS002G004082P01LogArgument / pow2z q11EdgeS002G004082P01LogK)) = N3.frac (1128383908859) 1099511627776 := root129_rdn_cert (1128383908859 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082P01LogDown = N3.frac (1128383908859) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1128383908859 : Int) * 1099511627776 = (1128383908859 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G004082P01LogArgument / pow2z q11EdgeS002G004082P01LogK)) = q11EdgeS002G004082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082P01LogUp_exact : rup (q11EdgeS002G004082P01LogArgument / pow2z q11EdgeS002G004082P01LogK) = q11EdgeS002G004082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G004082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G004082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G004082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P01LogArgument = N3.frac (41396921821385072689101520123555321631249) (10084421742324269467946349831244506250000) := rfl
  have hInt10 : (10084421742324269467946349831244506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40337686969297077871785399324978025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41396921821385072689101520123555321631249 : Int) * 1 * (40337686969297077871785399324978025000000 : Int) = (41396921821385072689101520123555321631249 : Int) * 10084421742324269467946349831244506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P01LogArgument / pow2z q11EdgeS002G004082P01LogK) = N3.frac (41396921821385072689101520123555321631249) (40337686969297077871785399324978025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40337686969297077871785399324978025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1128383908860 : Int)-1) * 40337686969297077871785399324978025000000 < (41396921821385072689101520123555321631249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 730150730372246443408443383988142972223 rfl
  have hInt18 : (41396921821385072689101520123555321631249 : Int) * 1099511627776 ≤ (1128383908860 : Int) * 40337686969297077871785399324978025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39607536238924831428376955940989882027776 rfl
  have hBridge19 : (rup (q11EdgeS002G004082P01LogArgument / pow2z q11EdgeS002G004082P01LogK)) = N3.frac (1128383908860) 1099511627776 := root129_rup_cert (1128383908860 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G004082P01LogUp = N3.frac (282095977215) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1128383908860 : Int) * 274877906944 = (282095977215 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G004082P01LogArgument / pow2z q11EdgeS002G004082P01LogK)) = q11EdgeS002G004082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G004082P01LogY_exact : logCoordinate q11EdgeS002G004082P01LogDown = q11EdgeS002G004082P01LogY := by
  have hBridge1 : q11EdgeS002G004082P01LogDown = N3.frac (1128383908859) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1128383908859 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (28872281083 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G004082P01LogDown - (1 : Rat)) = N3.frac (28872281083) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1128383908859 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2227895536635 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G004082P01LogDown + (1 : Rat)) = N3.frac (2227895536635) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28872281083 : Int) * 1099511627776 * (2227895536635 : Int) = (28872281083 : Int) * 1099511627776 * (2227895536635 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G004082P01LogDown - (1 : Rat)) / (q11EdgeS002G004082P01LogDown + (1 : Rat))) = N3.frac (28872281083) (2227895536635) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G004082P01LogDown = ((q11EdgeS002G004082P01LogDown - (1 : Rat)) / (q11EdgeS002G004082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G004082P01LogDown = N3.frac (28872281083) (2227895536635) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G004082P01LogY = N3.frac (28872281083) (2227895536635) := rfl
  have hInt23 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28872281083 : Int) * 2227895536635 = (28872281083 : Int) * 2227895536635 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G004082P01LogDown = q11EdgeS002G004082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G004082P01LogH0 : Rat := ((231986799858366017185431849041484907861528411904709128555639131210153563550971388021319054573940005897055325839567977002907068 : Rat) / 231973812105438584343157941298920949102212849187829810338393665384725396432636354375370627280939820046184493425879540751953125)
def q11EdgeS002G004082P01LogH1 : Rat := ((15580156796284689253775138488457254942360818576355159823554579930112821667033620728246881735351973487 : Rat) / 46735760342156552869799840999974762350009711161853198567077511850306933874766923860617584656030078125)
def q11EdgeS002G004082P01LogH2 : Rat := ((1883396521710955712104595162112905629140825011606228378756787910448738519008 : Rat) / 9415852914322496843316511165553372424820903128089152877347292966601185203125)
def q11EdgeS002G004082P01LogH3 : Rat := ((271037081920938350085888477171620028279969321733447 : Rat) / 1897011741225144492114110145264708747936628748848125)
def q11EdgeS002G004082P01LogH4 : Rat := ((6067356246808235859470164 : Rat) / 54598703743739700898355475)
def q11EdgeS002G004082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082P01LogP1 : Rat := ((833608614935759652889 : Rat) / 4963518522158154627123225)
def q11EdgeS002G004082P01LogP2 : Rat := ((694903322895115611439486899666941766046321 : Rat) / 24636516119807071326157274613827386336839334400625)
def q11EdgeS002G004082P01LogP3 : Rat := ((579277396512854284445579290416655646073186105312775984855471369 : Rat) / 122283804082110348614500145007186654867803936728430556848666142423392015625)
def q11EdgeS002G004082P01LogP4 : Rat := ((482890628170673308727953254950763544249159823367527891025635532594143575087917635041 : Rat) / 606957926521513673633764168830841069480645599504586994377630024029960180191778231956072528000390625)
def q11EdgeS002G004082P01LogP5 : Rat := ((402541787714813898935843636340981308347414005973998926288505525175130774326964385431185156997787943283449 : Rat) / 3012646910460241355105947289596375962366400638802984549849268381619810343280991615264553601051166494106292122414020009765625)
def q11EdgeS002G004082P01LogP6 : Rat := ((335562302110710605105176467202363227474210635148986173431855462595573499363886588486034037006449439574565545177435455178734161 : Rat) / 14953328740791947559436523929655528873331910696811583280381723387003564719275530989869758043532356736089113448624487991159976087405736395000244140625)
theorem q11EdgeS002G004082P01LogH6_exact : hsum (q11EdgeS002G004082P01LogY ^ 2) 6 0 = q11EdgeS002G004082P01LogH6 := by
  have hBridge1 : q11EdgeS002G004082P01LogY = N3.frac (28872281083) (2227895536635) := rfl
  have hInt2 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28872281083 : Int) * (28872281083 : Int) * (4963518522158154627123225 : Int) = (833608614935759652889 : Int) * 2227895536635 * 2227895536635 := rfl
  have hBridge6 : (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogY) = N3.frac (833608614935759652889) (4963518522158154627123225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P01LogY ^ 2) = (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogY) := pow_two q11EdgeS002G004082P01LogY
  have hBridge8 : (q11EdgeS002G004082P01LogY ^ 2) = N3.frac (833608614935759652889) (4963518522158154627123225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G004082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G004082P01LogH5_exact : hsum (q11EdgeS002G004082P01LogY ^ 2) 5 1 = q11EdgeS002G004082P01LogH5 := by
  have hBridge1 : q11EdgeS002G004082P01LogY = N3.frac (28872281083) (2227895536635) := rfl
  have hInt2 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28872281083 : Int) * (28872281083 : Int) * (4963518522158154627123225 : Int) = (833608614935759652889 : Int) * 2227895536635 * 2227895536635 := rfl
  have hBridge6 : (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogY) = N3.frac (833608614935759652889) (4963518522158154627123225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P01LogY ^ 2) = (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogY) := pow_two q11EdgeS002G004082P01LogY
  have hBridge8 : (q11EdgeS002G004082P01LogY ^ 2) = N3.frac (833608614935759652889) (4963518522158154627123225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (833608614935759652889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4963518522158154627123225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G004082P01LogY ^ 2) * q11EdgeS002G004082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082P01LogY ^ 2) * q11EdgeS002G004082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G004082P01LogY ^ 2) * q11EdgeS002G004082P01LogH6)) = q11EdgeS002G004082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P01LogY ^ 2) 5 0 q11EdgeS002G004082P01LogH6 q11EdgeS002G004082P01LogH5 q11EdgeS002G004082P01LogH6_exact hBridge32
theorem q11EdgeS002G004082P01LogH4_exact : hsum (q11EdgeS002G004082P01LogY ^ 2) 4 2 = q11EdgeS002G004082P01LogH4 := by
  have hBridge1 : q11EdgeS002G004082P01LogY = N3.frac (28872281083) (2227895536635) := rfl
  have hInt2 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28872281083 : Int) * (28872281083 : Int) * (4963518522158154627123225 : Int) = (833608614935759652889 : Int) * 2227895536635 * 2227895536635 := rfl
  have hBridge6 : (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogY) = N3.frac (833608614935759652889) (4963518522158154627123225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P01LogY ^ 2) = (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogY) := pow_two q11EdgeS002G004082P01LogY
  have hBridge8 : (q11EdgeS002G004082P01LogY ^ 2) = N3.frac (833608614935759652889) (4963518522158154627123225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P01LogH4 = N3.frac (6067356246808235859470164) (54598703743739700898355475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54598703743739700898355475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (833608614935759652889 : Int) * (1 : Int) * (54598703743739700898355475 : Int) = (833608614935759652889 : Int) * 4963518522158154627123225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G004082P01LogY ^ 2) * q11EdgeS002G004082P01LogH5) = N3.frac (833608614935759652889) (54598703743739700898355475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54598703743739700898355475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54598703743739700898355475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54598703743739700898355475 + (833608614935759652889 : Int) * 9) * (54598703743739700898355475 : Int) = (6067356246808235859470164 : Int) * 9 * 54598703743739700898355475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082P01LogY ^ 2) * q11EdgeS002G004082P01LogH5)) = N3.frac (6067356246808235859470164) (54598703743739700898355475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54598703743739700898355475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54598703743739700898355475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6067356246808235859470164 : Int) * 54598703743739700898355475 = (6067356246808235859470164 : Int) * 54598703743739700898355475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G004082P01LogY ^ 2) * q11EdgeS002G004082P01LogH5)) = q11EdgeS002G004082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P01LogY ^ 2) 4 1 q11EdgeS002G004082P01LogH5 q11EdgeS002G004082P01LogH4 q11EdgeS002G004082P01LogH5_exact hBridge32
theorem q11EdgeS002G004082P01LogH3_exact : hsum (q11EdgeS002G004082P01LogY ^ 2) 3 3 = q11EdgeS002G004082P01LogH3 := by
  have hBridge1 : q11EdgeS002G004082P01LogY = N3.frac (28872281083) (2227895536635) := rfl
  have hInt2 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28872281083 : Int) * (28872281083 : Int) * (4963518522158154627123225 : Int) = (833608614935759652889 : Int) * 2227895536635 * 2227895536635 := rfl
  have hBridge6 : (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogY) = N3.frac (833608614935759652889) (4963518522158154627123225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P01LogY ^ 2) = (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogY) := pow_two q11EdgeS002G004082P01LogY
  have hBridge8 : (q11EdgeS002G004082P01LogY ^ 2) = N3.frac (833608614935759652889) (4963518522158154627123225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P01LogH3 = N3.frac (271037081920938350085888477171620028279969321733447) (1897011741225144492114110145264708747936628748848125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P01LogH4 = N3.frac (6067356246808235859470164) (54598703743739700898355475) := rfl
  have hInt19 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54598703743739700898355475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (271001677317877784587730020752101249705232678406875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (833608614935759652889 : Int) * (6067356246808235859470164 : Int) * (271001677317877784587730020752101249705232678406875 : Int) = (5057800437223642594065202788396939248091903796 : Int) * 4963518522158154627123225 * 54598703743739700898355475 := rfl
  have hBridge23 : ((q11EdgeS002G004082P01LogY ^ 2) * q11EdgeS002G004082P01LogH4) = N3.frac (5057800437223642594065202788396939248091903796) (271001677317877784587730020752101249705232678406875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (271001677317877784587730020752101249705232678406875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1897011741225144492114110145264708747936628748848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 271001677317877784587730020752101249705232678406875 + (5057800437223642594065202788396939248091903796 : Int) * 7) * (1897011741225144492114110145264708747936628748848125 : Int) = (271037081920938350085888477171620028279969321733447 : Int) * 7 * 271001677317877784587730020752101249705232678406875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082P01LogY ^ 2) * q11EdgeS002G004082P01LogH4)) = N3.frac (271037081920938350085888477171620028279969321733447) (1897011741225144492114110145264708747936628748848125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1897011741225144492114110145264708747936628748848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1897011741225144492114110145264708747936628748848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (271037081920938350085888477171620028279969321733447 : Int) * 1897011741225144492114110145264708747936628748848125 = (271037081920938350085888477171620028279969321733447 : Int) * 1897011741225144492114110145264708747936628748848125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G004082P01LogY ^ 2) * q11EdgeS002G004082P01LogH4)) = q11EdgeS002G004082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P01LogY ^ 2) 3 2 q11EdgeS002G004082P01LogH4 q11EdgeS002G004082P01LogH3 q11EdgeS002G004082P01LogH4_exact hBridge32
theorem q11EdgeS002G004082P01LogH2_exact : hsum (q11EdgeS002G004082P01LogY ^ 2) 2 4 = q11EdgeS002G004082P01LogH2 := by
  have hBridge1 : q11EdgeS002G004082P01LogY = N3.frac (28872281083) (2227895536635) := rfl
  have hInt2 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28872281083 : Int) * (28872281083 : Int) * (4963518522158154627123225 : Int) = (833608614935759652889 : Int) * 2227895536635 * 2227895536635 := rfl
  have hBridge6 : (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogY) = N3.frac (833608614935759652889) (4963518522158154627123225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P01LogY ^ 2) = (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogY) := pow_two q11EdgeS002G004082P01LogY
  have hBridge8 : (q11EdgeS002G004082P01LogY ^ 2) = N3.frac (833608614935759652889) (4963518522158154627123225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P01LogH2 = N3.frac (1883396521710955712104595162112905629140825011606228378756787910448738519008) (9415852914322496843316511165553372424820903128089152877347292966601185203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P01LogH3 = N3.frac (271037081920938350085888477171620028279969321733447) (1897011741225144492114110145264708747936628748848125) := rfl
  have hInt19 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1897011741225144492114110145264708747936628748848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9415852914322496843316511165553372424820903128089152877347292966601185203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (833608614935759652889 : Int) * (271037081920938350085888477171620028279969321733447 : Int) * (9415852914322496843316511165553372424820903128089152877347292966601185203125 : Int) = (225938846456343441292929002231144176644385988397803287329317128501478383 : Int) * 4963518522158154627123225 * 1897011741225144492114110145264708747936628748848125 := rfl
  have hBridge23 : ((q11EdgeS002G004082P01LogY ^ 2) * q11EdgeS002G004082P01LogH3) = N3.frac (225938846456343441292929002231144176644385988397803287329317128501478383) (9415852914322496843316511165553372424820903128089152877347292966601185203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9415852914322496843316511165553372424820903128089152877347292966601185203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9415852914322496843316511165553372424820903128089152877347292966601185203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9415852914322496843316511165553372424820903128089152877347292966601185203125 + (225938846456343441292929002231144176644385988397803287329317128501478383 : Int) * 5) * (9415852914322496843316511165553372424820903128089152877347292966601185203125 : Int) = (1883396521710955712104595162112905629140825011606228378756787910448738519008 : Int) * 5 * 9415852914322496843316511165553372424820903128089152877347292966601185203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082P01LogY ^ 2) * q11EdgeS002G004082P01LogH3)) = N3.frac (1883396521710955712104595162112905629140825011606228378756787910448738519008) (9415852914322496843316511165553372424820903128089152877347292966601185203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9415852914322496843316511165553372424820903128089152877347292966601185203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9415852914322496843316511165553372424820903128089152877347292966601185203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1883396521710955712104595162112905629140825011606228378756787910448738519008 : Int) * 9415852914322496843316511165553372424820903128089152877347292966601185203125 = (1883396521710955712104595162112905629140825011606228378756787910448738519008 : Int) * 9415852914322496843316511165553372424820903128089152877347292966601185203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G004082P01LogY ^ 2) * q11EdgeS002G004082P01LogH3)) = q11EdgeS002G004082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P01LogY ^ 2) 2 3 q11EdgeS002G004082P01LogH3 q11EdgeS002G004082P01LogH2 q11EdgeS002G004082P01LogH3_exact hBridge32
theorem q11EdgeS002G004082P01LogH1_exact : hsum (q11EdgeS002G004082P01LogY ^ 2) 1 5 = q11EdgeS002G004082P01LogH1 := by
  have hBridge1 : q11EdgeS002G004082P01LogY = N3.frac (28872281083) (2227895536635) := rfl
  have hInt2 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28872281083 : Int) * (28872281083 : Int) * (4963518522158154627123225 : Int) = (833608614935759652889 : Int) * 2227895536635 * 2227895536635 := rfl
  have hBridge6 : (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogY) = N3.frac (833608614935759652889) (4963518522158154627123225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P01LogY ^ 2) = (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogY) := pow_two q11EdgeS002G004082P01LogY
  have hBridge8 : (q11EdgeS002G004082P01LogY ^ 2) = N3.frac (833608614935759652889) (4963518522158154627123225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P01LogH1 = N3.frac (15580156796284689253775138488457254942360818576355159823554579930112821667033620728246881735351973487) (46735760342156552869799840999974762350009711161853198567077511850306933874766923860617584656030078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P01LogH2 = N3.frac (1883396521710955712104595162112905629140825011606228378756787910448738519008) (9415852914322496843316511165553372424820903128089152877347292966601185203125) := rfl
  have hInt19 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9415852914322496843316511165553372424820903128089152877347292966601185203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46735760342156552869799840999974762350009711161853198567077511850306933874766923860617584656030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (833608614935759652889 : Int) * (1883396521710955712104595162112905629140825011606228378756787910448738519008 : Int) * (46735760342156552869799840999974762350009711161853198567077511850306933874766923860617584656030078125 : Int) = (1570015565838297175191488465667492357581522404093634528742646677177042111312774707686850008614112 : Int) * 4963518522158154627123225 * 9415852914322496843316511165553372424820903128089152877347292966601185203125 := rfl
  have hBridge23 : ((q11EdgeS002G004082P01LogY ^ 2) * q11EdgeS002G004082P01LogH2) = N3.frac (1570015565838297175191488465667492357581522404093634528742646677177042111312774707686850008614112) (46735760342156552869799840999974762350009711161853198567077511850306933874766923860617584656030078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46735760342156552869799840999974762350009711161853198567077511850306933874766923860617584656030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46735760342156552869799840999974762350009711161853198567077511850306933874766923860617584656030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46735760342156552869799840999974762350009711161853198567077511850306933874766923860617584656030078125 + (1570015565838297175191488465667492357581522404093634528742646677177042111312774707686850008614112 : Int) * 3) * (46735760342156552869799840999974762350009711161853198567077511850306933874766923860617584656030078125 : Int) = (15580156796284689253775138488457254942360818576355159823554579930112821667033620728246881735351973487 : Int) * 3 * 46735760342156552869799840999974762350009711161853198567077511850306933874766923860617584656030078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082P01LogY ^ 2) * q11EdgeS002G004082P01LogH2)) = N3.frac (15580156796284689253775138488457254942360818576355159823554579930112821667033620728246881735351973487) (46735760342156552869799840999974762350009711161853198567077511850306933874766923860617584656030078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46735760342156552869799840999974762350009711161853198567077511850306933874766923860617584656030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46735760342156552869799840999974762350009711161853198567077511850306933874766923860617584656030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15580156796284689253775138488457254942360818576355159823554579930112821667033620728246881735351973487 : Int) * 46735760342156552869799840999974762350009711161853198567077511850306933874766923860617584656030078125 = (15580156796284689253775138488457254942360818576355159823554579930112821667033620728246881735351973487 : Int) * 46735760342156552869799840999974762350009711161853198567077511850306933874766923860617584656030078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G004082P01LogY ^ 2) * q11EdgeS002G004082P01LogH2)) = q11EdgeS002G004082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P01LogY ^ 2) 1 4 q11EdgeS002G004082P01LogH2 q11EdgeS002G004082P01LogH1 q11EdgeS002G004082P01LogH2_exact hBridge32
theorem q11EdgeS002G004082P01LogH0_exact : hsum (q11EdgeS002G004082P01LogY ^ 2) 0 6 = q11EdgeS002G004082P01LogH0 := by
  have hBridge1 : q11EdgeS002G004082P01LogY = N3.frac (28872281083) (2227895536635) := rfl
  have hInt2 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28872281083 : Int) * (28872281083 : Int) * (4963518522158154627123225 : Int) = (833608614935759652889 : Int) * 2227895536635 * 2227895536635 := rfl
  have hBridge6 : (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogY) = N3.frac (833608614935759652889) (4963518522158154627123225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P01LogY ^ 2) = (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogY) := pow_two q11EdgeS002G004082P01LogY
  have hBridge8 : (q11EdgeS002G004082P01LogY ^ 2) = N3.frac (833608614935759652889) (4963518522158154627123225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G004082P01LogH0 = N3.frac (231986799858366017185431849041484907861528411904709128555639131210153563550971388021319054573940005897055325839567977002907068) (231973812105438584343157941298920949102212849187829810338393665384725396432636354375370627280939820046184493425879540751953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G004082P01LogH1 = N3.frac (15580156796284689253775138488457254942360818576355159823554579930112821667033620728246881735351973487) (46735760342156552869799840999974762350009711161853198567077511850306933874766923860617584656030078125) := rfl
  have hInt19 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46735760342156552869799840999974762350009711161853198567077511850306933874766923860617584656030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (231973812105438584343157941298920949102212849187829810338393665384725396432636354375370627280939820046184493425879540751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (833608614935759652889 : Int) * (15580156796284689253775138488457254942360818576355159823554579930112821667033620728246881735351973487 : Int) * (231973812105438584343157941298920949102212849187829810338393665384725396432636354375370627280939820046184493425879540751953125 : Int) = (12987752927432842273907742563958759315562716879318217245465825428167118335033645948427293000185850870832413688436250953943 : Int) * 4963518522158154627123225 * 46735760342156552869799840999974762350009711161853198567077511850306933874766923860617584656030078125 := rfl
  have hBridge23 : ((q11EdgeS002G004082P01LogY ^ 2) * q11EdgeS002G004082P01LogH1) = N3.frac (12987752927432842273907742563958759315562716879318217245465825428167118335033645948427293000185850870832413688436250953943) (231973812105438584343157941298920949102212849187829810338393665384725396432636354375370627280939820046184493425879540751953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (231973812105438584343157941298920949102212849187829810338393665384725396432636354375370627280939820046184493425879540751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (231973812105438584343157941298920949102212849187829810338393665384725396432636354375370627280939820046184493425879540751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 231973812105438584343157941298920949102212849187829810338393665384725396432636354375370627280939820046184493425879540751953125 + (12987752927432842273907742563958759315562716879318217245465825428167118335033645948427293000185850870832413688436250953943 : Int) * 1) * (231973812105438584343157941298920949102212849187829810338393665384725396432636354375370627280939820046184493425879540751953125 : Int) = (231986799858366017185431849041484907861528411904709128555639131210153563550971388021319054573940005897055325839567977002907068 : Int) * 1 * 231973812105438584343157941298920949102212849187829810338393665384725396432636354375370627280939820046184493425879540751953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082P01LogY ^ 2) * q11EdgeS002G004082P01LogH1)) = N3.frac (231986799858366017185431849041484907861528411904709128555639131210153563550971388021319054573940005897055325839567977002907068) (231973812105438584343157941298920949102212849187829810338393665384725396432636354375370627280939820046184493425879540751953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (231973812105438584343157941298920949102212849187829810338393665384725396432636354375370627280939820046184493425879540751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (231973812105438584343157941298920949102212849187829810338393665384725396432636354375370627280939820046184493425879540751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (231986799858366017185431849041484907861528411904709128555639131210153563550971388021319054573940005897055325839567977002907068 : Int) * 231973812105438584343157941298920949102212849187829810338393665384725396432636354375370627280939820046184493425879540751953125 = (231986799858366017185431849041484907861528411904709128555639131210153563550971388021319054573940005897055325839567977002907068 : Int) * 231973812105438584343157941298920949102212849187829810338393665384725396432636354375370627280939820046184493425879540751953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G004082P01LogY ^ 2) * q11EdgeS002G004082P01LogH1)) = q11EdgeS002G004082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G004082P01LogY ^ 2) 0 5 q11EdgeS002G004082P01LogH1 q11EdgeS002G004082P01LogH0 q11EdgeS002G004082P01LogH1_exact hBridge32
theorem q11EdgeS002G004082P01LogP0_exact : (q11EdgeS002G004082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G004082P01LogP0 := by
  have hBridge1 : q11EdgeS002G004082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G004082P01LogP1_exact : (q11EdgeS002G004082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G004082P01LogP1 := by
  have hBridge1 : q11EdgeS002G004082P01LogP1 = N3.frac (833608614935759652889) (4963518522158154627123225) := rfl
  have hBridge2 : q11EdgeS002G004082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082P01LogY = N3.frac (28872281083) (2227895536635) := rfl
  have hInt4 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28872281083 : Int) * (28872281083 : Int) * (4963518522158154627123225 : Int) = (833608614935759652889 : Int) * 2227895536635 * 2227895536635 := rfl
  have hBridge8 : (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogY) = N3.frac (833608614935759652889) (4963518522158154627123225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P01LogY ^ 2) = (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogY) := pow_two q11EdgeS002G004082P01LogY
  have hBridge10 : (q11EdgeS002G004082P01LogY ^ 2) = N3.frac (833608614935759652889) (4963518522158154627123225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (833608614935759652889 : Int) * (4963518522158154627123225 : Int) = (833608614935759652889 : Int) * 1 * 4963518522158154627123225 := rfl
  have hBridge15 : (q11EdgeS002G004082P01LogP0 * (q11EdgeS002G004082P01LogY ^ 2)) = N3.frac (833608614935759652889) (4963518522158154627123225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (833608614935759652889 : Int) * 4963518522158154627123225 = (833608614935759652889 : Int) * 4963518522158154627123225 := rfl
  have hBridge19 : (q11EdgeS002G004082P01LogP0 * (q11EdgeS002G004082P01LogY ^ 2)) = q11EdgeS002G004082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P01LogY ^ 2) 0 q11EdgeS002G004082P01LogP0 q11EdgeS002G004082P01LogP1 q11EdgeS002G004082P01LogP0_exact hBridge19
theorem q11EdgeS002G004082P01LogP2_exact : (q11EdgeS002G004082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G004082P01LogP2 := by
  have hBridge1 : q11EdgeS002G004082P01LogP2 = N3.frac (694903322895115611439486899666941766046321) (24636516119807071326157274613827386336839334400625) := rfl
  have hBridge2 : q11EdgeS002G004082P01LogP1 = N3.frac (833608614935759652889) (4963518522158154627123225) := rfl
  have hBridge3 : q11EdgeS002G004082P01LogY = N3.frac (28872281083) (2227895536635) := rfl
  have hInt4 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28872281083 : Int) * (28872281083 : Int) * (4963518522158154627123225 : Int) = (833608614935759652889 : Int) * 2227895536635 * 2227895536635 := rfl
  have hBridge8 : (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogY) = N3.frac (833608614935759652889) (4963518522158154627123225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P01LogY ^ 2) = (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogY) := pow_two q11EdgeS002G004082P01LogY
  have hBridge10 : (q11EdgeS002G004082P01LogY ^ 2) = N3.frac (833608614935759652889) (4963518522158154627123225) := hBridge9.trans hBridge8
  have hInt11 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24636516119807071326157274613827386336839334400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (833608614935759652889 : Int) * (833608614935759652889 : Int) * (24636516119807071326157274613827386336839334400625 : Int) = (694903322895115611439486899666941766046321 : Int) * 4963518522158154627123225 * 4963518522158154627123225 := rfl
  have hBridge15 : (q11EdgeS002G004082P01LogP1 * (q11EdgeS002G004082P01LogY ^ 2)) = N3.frac (694903322895115611439486899666941766046321) (24636516119807071326157274613827386336839334400625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24636516119807071326157274613827386336839334400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24636516119807071326157274613827386336839334400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (694903322895115611439486899666941766046321 : Int) * 24636516119807071326157274613827386336839334400625 = (694903322895115611439486899666941766046321 : Int) * 24636516119807071326157274613827386336839334400625 := rfl
  have hBridge19 : (q11EdgeS002G004082P01LogP1 * (q11EdgeS002G004082P01LogY ^ 2)) = q11EdgeS002G004082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P01LogY ^ 2) 1 q11EdgeS002G004082P01LogP1 q11EdgeS002G004082P01LogP2 q11EdgeS002G004082P01LogP1_exact hBridge19
theorem q11EdgeS002G004082P01LogP3_exact : (q11EdgeS002G004082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G004082P01LogP3 := by
  have hBridge1 : q11EdgeS002G004082P01LogP3 = N3.frac (579277396512854284445579290416655646073186105312775984855471369) (122283804082110348614500145007186654867803936728430556848666142423392015625) := rfl
  have hBridge2 : q11EdgeS002G004082P01LogP2 = N3.frac (694903322895115611439486899666941766046321) (24636516119807071326157274613827386336839334400625) := rfl
  have hBridge3 : q11EdgeS002G004082P01LogY = N3.frac (28872281083) (2227895536635) := rfl
  have hInt4 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28872281083 : Int) * (28872281083 : Int) * (4963518522158154627123225 : Int) = (833608614935759652889 : Int) * 2227895536635 * 2227895536635 := rfl
  have hBridge8 : (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogY) = N3.frac (833608614935759652889) (4963518522158154627123225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P01LogY ^ 2) = (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogY) := pow_two q11EdgeS002G004082P01LogY
  have hBridge10 : (q11EdgeS002G004082P01LogY ^ 2) = N3.frac (833608614935759652889) (4963518522158154627123225) := hBridge9.trans hBridge8
  have hInt11 : (24636516119807071326157274613827386336839334400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (122283804082110348614500145007186654867803936728430556848666142423392015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (694903322895115611439486899666941766046321 : Int) * (833608614935759652889 : Int) * (122283804082110348614500145007186654867803936728430556848666142423392015625 : Int) = (579277396512854284445579290416655646073186105312775984855471369 : Int) * 24636516119807071326157274613827386336839334400625 * 4963518522158154627123225 := rfl
  have hBridge15 : (q11EdgeS002G004082P01LogP2 * (q11EdgeS002G004082P01LogY ^ 2)) = N3.frac (579277396512854284445579290416655646073186105312775984855471369) (122283804082110348614500145007186654867803936728430556848666142423392015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (122283804082110348614500145007186654867803936728430556848666142423392015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122283804082110348614500145007186654867803936728430556848666142423392015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (579277396512854284445579290416655646073186105312775984855471369 : Int) * 122283804082110348614500145007186654867803936728430556848666142423392015625 = (579277396512854284445579290416655646073186105312775984855471369 : Int) * 122283804082110348614500145007186654867803936728430556848666142423392015625 := rfl
  have hBridge19 : (q11EdgeS002G004082P01LogP2 * (q11EdgeS002G004082P01LogY ^ 2)) = q11EdgeS002G004082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P01LogY ^ 2) 2 q11EdgeS002G004082P01LogP2 q11EdgeS002G004082P01LogP3 q11EdgeS002G004082P01LogP2_exact hBridge19
theorem q11EdgeS002G004082P01LogP4_exact : (q11EdgeS002G004082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G004082P01LogP4 := by
  have hBridge1 : q11EdgeS002G004082P01LogP4 = N3.frac (482890628170673308727953254950763544249159823367527891025635532594143575087917635041) (606957926521513673633764168830841069480645599504586994377630024029960180191778231956072528000390625) := rfl
  have hBridge2 : q11EdgeS002G004082P01LogP3 = N3.frac (579277396512854284445579290416655646073186105312775984855471369) (122283804082110348614500145007186654867803936728430556848666142423392015625) := rfl
  have hBridge3 : q11EdgeS002G004082P01LogY = N3.frac (28872281083) (2227895536635) := rfl
  have hInt4 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28872281083 : Int) * (28872281083 : Int) * (4963518522158154627123225 : Int) = (833608614935759652889 : Int) * 2227895536635 * 2227895536635 := rfl
  have hBridge8 : (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogY) = N3.frac (833608614935759652889) (4963518522158154627123225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P01LogY ^ 2) = (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogY) := pow_two q11EdgeS002G004082P01LogY
  have hBridge10 : (q11EdgeS002G004082P01LogY ^ 2) = N3.frac (833608614935759652889) (4963518522158154627123225) := hBridge9.trans hBridge8
  have hInt11 : (122283804082110348614500145007186654867803936728430556848666142423392015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (606957926521513673633764168830841069480645599504586994377630024029960180191778231956072528000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (579277396512854284445579290416655646073186105312775984855471369 : Int) * (833608614935759652889 : Int) * (606957926521513673633764168830841069480645599504586994377630024029960180191778231956072528000390625 : Int) = (482890628170673308727953254950763544249159823367527891025635532594143575087917635041 : Int) * 122283804082110348614500145007186654867803936728430556848666142423392015625 * 4963518522158154627123225 := rfl
  have hBridge15 : (q11EdgeS002G004082P01LogP3 * (q11EdgeS002G004082P01LogY ^ 2)) = N3.frac (482890628170673308727953254950763544249159823367527891025635532594143575087917635041) (606957926521513673633764168830841069480645599504586994377630024029960180191778231956072528000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (606957926521513673633764168830841069480645599504586994377630024029960180191778231956072528000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (606957926521513673633764168830841069480645599504586994377630024029960180191778231956072528000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (482890628170673308727953254950763544249159823367527891025635532594143575087917635041 : Int) * 606957926521513673633764168830841069480645599504586994377630024029960180191778231956072528000390625 = (482890628170673308727953254950763544249159823367527891025635532594143575087917635041 : Int) * 606957926521513673633764168830841069480645599504586994377630024029960180191778231956072528000390625 := rfl
  have hBridge19 : (q11EdgeS002G004082P01LogP3 * (q11EdgeS002G004082P01LogY ^ 2)) = q11EdgeS002G004082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P01LogY ^ 2) 3 q11EdgeS002G004082P01LogP3 q11EdgeS002G004082P01LogP4 q11EdgeS002G004082P01LogP3_exact hBridge19
theorem q11EdgeS002G004082P01LogP5_exact : (q11EdgeS002G004082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G004082P01LogP5 := by
  have hBridge1 : q11EdgeS002G004082P01LogP5 = N3.frac (402541787714813898935843636340981308347414005973998926288505525175130774326964385431185156997787943283449) (3012646910460241355105947289596375962366400638802984549849268381619810343280991615264553601051166494106292122414020009765625) := rfl
  have hBridge2 : q11EdgeS002G004082P01LogP4 = N3.frac (482890628170673308727953254950763544249159823367527891025635532594143575087917635041) (606957926521513673633764168830841069480645599504586994377630024029960180191778231956072528000390625) := rfl
  have hBridge3 : q11EdgeS002G004082P01LogY = N3.frac (28872281083) (2227895536635) := rfl
  have hInt4 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28872281083 : Int) * (28872281083 : Int) * (4963518522158154627123225 : Int) = (833608614935759652889 : Int) * 2227895536635 * 2227895536635 := rfl
  have hBridge8 : (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogY) = N3.frac (833608614935759652889) (4963518522158154627123225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P01LogY ^ 2) = (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogY) := pow_two q11EdgeS002G004082P01LogY
  have hBridge10 : (q11EdgeS002G004082P01LogY ^ 2) = N3.frac (833608614935759652889) (4963518522158154627123225) := hBridge9.trans hBridge8
  have hInt11 : (606957926521513673633764168830841069480645599504586994377630024029960180191778231956072528000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3012646910460241355105947289596375962366400638802984549849268381619810343280991615264553601051166494106292122414020009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (482890628170673308727953254950763544249159823367527891025635532594143575087917635041 : Int) * (833608614935759652889 : Int) * (3012646910460241355105947289596375962366400638802984549849268381619810343280991615264553601051166494106292122414020009765625 : Int) = (402541787714813898935843636340981308347414005973998926288505525175130774326964385431185156997787943283449 : Int) * 606957926521513673633764168830841069480645599504586994377630024029960180191778231956072528000390625 * 4963518522158154627123225 := rfl
  have hBridge15 : (q11EdgeS002G004082P01LogP4 * (q11EdgeS002G004082P01LogY ^ 2)) = N3.frac (402541787714813898935843636340981308347414005973998926288505525175130774326964385431185156997787943283449) (3012646910460241355105947289596375962366400638802984549849268381619810343280991615264553601051166494106292122414020009765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3012646910460241355105947289596375962366400638802984549849268381619810343280991615264553601051166494106292122414020009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3012646910460241355105947289596375962366400638802984549849268381619810343280991615264553601051166494106292122414020009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (402541787714813898935843636340981308347414005973998926288505525175130774326964385431185156997787943283449 : Int) * 3012646910460241355105947289596375962366400638802984549849268381619810343280991615264553601051166494106292122414020009765625 = (402541787714813898935843636340981308347414005973998926288505525175130774326964385431185156997787943283449 : Int) * 3012646910460241355105947289596375962366400638802984549849268381619810343280991615264553601051166494106292122414020009765625 := rfl
  have hBridge19 : (q11EdgeS002G004082P01LogP4 * (q11EdgeS002G004082P01LogY ^ 2)) = q11EdgeS002G004082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P01LogY ^ 2) 4 q11EdgeS002G004082P01LogP4 q11EdgeS002G004082P01LogP5 q11EdgeS002G004082P01LogP4_exact hBridge19
theorem q11EdgeS002G004082P01LogP6_exact : (q11EdgeS002G004082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G004082P01LogP6 := by
  have hBridge1 : q11EdgeS002G004082P01LogP6 = N3.frac (335562302110710605105176467202363227474210635148986173431855462595573499363886588486034037006449439574565545177435455178734161) (14953328740791947559436523929655528873331910696811583280381723387003564719275530989869758043532356736089113448624487991159976087405736395000244140625) := rfl
  have hBridge2 : q11EdgeS002G004082P01LogP5 = N3.frac (402541787714813898935843636340981308347414005973998926288505525175130774326964385431185156997787943283449) (3012646910460241355105947289596375962366400638802984549849268381619810343280991615264553601051166494106292122414020009765625) := rfl
  have hBridge3 : q11EdgeS002G004082P01LogY = N3.frac (28872281083) (2227895536635) := rfl
  have hInt4 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28872281083 : Int) * (28872281083 : Int) * (4963518522158154627123225 : Int) = (833608614935759652889 : Int) * 2227895536635 * 2227895536635 := rfl
  have hBridge8 : (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogY) = N3.frac (833608614935759652889) (4963518522158154627123225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P01LogY ^ 2) = (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogY) := pow_two q11EdgeS002G004082P01LogY
  have hBridge10 : (q11EdgeS002G004082P01LogY ^ 2) = N3.frac (833608614935759652889) (4963518522158154627123225) := hBridge9.trans hBridge8
  have hInt11 : (3012646910460241355105947289596375962366400638802984549849268381619810343280991615264553601051166494106292122414020009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14953328740791947559436523929655528873331910696811583280381723387003564719275530989869758043532356736089113448624487991159976087405736395000244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (402541787714813898935843636340981308347414005973998926288505525175130774326964385431185156997787943283449 : Int) * (833608614935759652889 : Int) * (14953328740791947559436523929655528873331910696811583280381723387003564719275530989869758043532356736089113448624487991159976087405736395000244140625 : Int) = (335562302110710605105176467202363227474210635148986173431855462595573499363886588486034037006449439574565545177435455178734161 : Int) * 3012646910460241355105947289596375962366400638802984549849268381619810343280991615264553601051166494106292122414020009765625 * 4963518522158154627123225 := rfl
  have hBridge15 : (q11EdgeS002G004082P01LogP5 * (q11EdgeS002G004082P01LogY ^ 2)) = N3.frac (335562302110710605105176467202363227474210635148986173431855462595573499363886588486034037006449439574565545177435455178734161) (14953328740791947559436523929655528873331910696811583280381723387003564719275530989869758043532356736089113448624487991159976087405736395000244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14953328740791947559436523929655528873331910696811583280381723387003564719275530989869758043532356736089113448624487991159976087405736395000244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14953328740791947559436523929655528873331910696811583280381723387003564719275530989869758043532356736089113448624487991159976087405736395000244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (335562302110710605105176467202363227474210635148986173431855462595573499363886588486034037006449439574565545177435455178734161 : Int) * 14953328740791947559436523929655528873331910696811583280381723387003564719275530989869758043532356736089113448624487991159976087405736395000244140625 = (335562302110710605105176467202363227474210635148986173431855462595573499363886588486034037006449439574565545177435455178734161 : Int) * 14953328740791947559436523929655528873331910696811583280381723387003564719275530989869758043532356736089113448624487991159976087405736395000244140625 := rfl
  have hBridge19 : (q11EdgeS002G004082P01LogP5 * (q11EdgeS002G004082P01LogY ^ 2)) = q11EdgeS002G004082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P01LogY ^ 2) 5 q11EdgeS002G004082P01LogP5 q11EdgeS002G004082P01LogP6 q11EdgeS002G004082P01LogP5_exact hBridge19
def q11EdgeS002G004082P01LogPositive : QI := ⟨((1552746477579 : Rat) / 1099511627776), ((1552746477581 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G004082P01LogPositive_exact : logPos q11EdgeS002G004082P01LogArgument q11EdgeS002G004082P01LogK = q11EdgeS002G004082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G004082P01LogArgument q11EdgeS002G004082P01LogK q11EdgeS002G004082P01LogDown q11EdgeS002G004082P01LogUp q11EdgeS002G004082P01LogY q11EdgeS002G004082P01LogH0 q11EdgeS002G004082P01LogP6 q11EdgeS002G004082P01LogPositive
    q11EdgeS002G004082P01LogDown_exact q11EdgeS002G004082P01LogUp_exact q11EdgeS002G004082P01LogY_exact q11EdgeS002G004082P01LogH0_exact q11EdgeS002G004082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P01LogDown = N3.frac (1128383908859) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G004082P01LogUp = N3.frac (282095977215) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G004082P01LogY = N3.frac (28872281083) (2227895536635) := rfl
  have hBridge7 : q11EdgeS002G004082P01LogH0 = N3.frac (231986799858366017185431849041484907861528411904709128555639131210153563550971388021319054573940005897055325839567977002907068) (231973812105438584343157941298920949102212849187829810338393665384725396432636354375370627280939820046184493425879540751953125) := rfl
  have hBridge8 : q11EdgeS002G004082P01LogP6 = N3.frac (335562302110710605105176467202363227474210635148986173431855462595573499363886588486034037006449439574565545177435455178734161) (14953328740791947559436523929655528873331910696811583280381723387003564719275530989869758043532356736089113448624487991159976087405736395000244140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1128383908859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1128383908858 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G004082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2227895536635 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2227895536634 rfl
  have hInt15 : (0 : Int) * 2227895536635 ≤ (28872281083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28872281083 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G004082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (231973812105438584343157941298920949102212849187829810338393665384725396432636354375370627280939820046184493425879540751953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (516813420605912754067234570620721316846518017107312419214905826086187410817401485358926373893085991288934532465265529040439958846240234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28872281083 : Int) * (231986799858366017185431849041484907861528411904709128555639131210153563550971388021319054573940005897055325839567977002907068 : Int) * (516813420605912754067234570620721316846518017107312419214905826086187410817401485358926373893085991288934532465265529040439958846240234375 : Int) = (6697988093056408237272996878266176387480404750503365371014394801013471630437749512642182940082612657038458929642159595313612775423394644 : Int) * 2227895536635 * 231973812105438584343157941298920949102212849187829810338393665384725396432636354375370627280939820046184493425879540751953125 := rfl
  have hBridge21 : (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogH0) = N3.frac (6697988093056408237272996878266176387480404750503365371014394801013471630437749512642182940082612657038458929642159595313612775423394644) (516813420605912754067234570620721316846518017107312419214905826086187410817401485358926373893085991288934532465265529040439958846240234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (516813420605912754067234570620721316846518017107312419214905826086187410817401485358926373893085991288934532465265529040439958846240234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (516813420605912754067234570620721316846518017107312419214905826086187410817401485358926373893085991288934532465265529040439958846240234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (6697988093056408237272996878266176387480404750503365371014394801013471630437749512642182940082612657038458929642159595313612775423394644 : Int) * (516813420605912754067234570620721316846518017107312419214905826086187410817401485358926373893085991288934532465265529040439958846240234375 : Int) = (13395976186112816474545993756532352774960809501006730742028789602026943260875499025284365880165225314076917859284319190627225550846789288 : Int) * 1 * 516813420605912754067234570620721316846518017107312419214905826086187410817401485358926373893085991288934532465265529040439958846240234375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogH0)) = N3.frac (13395976186112816474545993756532352774960809501006730742028789602026943260875499025284365880165225314076917859284319190627225550846789288) (516813420605912754067234570620721316846518017107312419214905826086187410817401485358926373893085991288934532465265529040439958846240234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14953328740791947559436523929655528873331910696811583280381723387003564719275530989869758043532356736089113448624487991159976087405736395000244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33314454359446244822817613038478923489946534122342939115930033292934436604908312243100457345153127601535512477804649175667468061384570750716419250633748779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28872281083 : Int) * (335562302110710605105176467202363227474210635148986173431855462595573499363886588486034037006449439574565545177435455178734161 : Int) * (33314454359446244822817613038478923489946534122342939115930033292934436604908312243100457345153127601535512477804649175667468061384570750716419250633748779296875 : Int) = (9688449107399000775465669739383561745498477591569488381805117662288390825220055282102726136355432103224680357970051571010460700526176363 : Int) * 2227895536635 * 14953328740791947559436523929655528873331910696811583280381723387003564719275530989869758043532356736089113448624487991159976087405736395000244140625 := rfl
  have hBridge31 : (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogP6) = N3.frac (9688449107399000775465669739383561745498477591569488381805117662288390825220055282102726136355432103224680357970051571010460700526176363) (33314454359446244822817613038478923489946534122342939115930033292934436604908312243100457345153127601535512477804649175667468061384570750716419250633748779296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2227895536635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (28872281083 : Int) * (28872281083 : Int) * (4963518522158154627123225 : Int) = (833608614935759652889 : Int) * 2227895536635 * 2227895536635 := rfl
  have hBridge36 : (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogY) = N3.frac (833608614935759652889) (4963518522158154627123225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G004082P01LogY ^ 2) = (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogY) := pow_two q11EdgeS002G004082P01LogY
  have hBridge38 : (q11EdgeS002G004082P01LogY ^ 2) = N3.frac (833608614935759652889) (4963518522158154627123225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4963518522158154627123225 - (833608614935759652889 : Int) * 1) * (4963518522158154627123225 : Int) = (4962684913543218867470336 : Int) * 1 * 4963518522158154627123225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G004082P01LogY ^ 2)) = N3.frac (4962684913543218867470336) (4963518522158154627123225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33314454359446244822817613038478923489946534122342939115930033292934436604908312243100457345153127601535512477804649175667468061384570750716419250633748779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4963518522158154627123225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33308859292956225249854009454686261177460964409723589042127132671543625554755208643201295148208069378722615252246848268438744421424205420768079223193600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4962684913543218867470336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (9688449107399000775465669739383561745498477591569488381805117662288390825220055282102726136355432103224680357970051571010460700526176363 : Int) * 4963518522158154627123225 * (33308859292956225249854009454686261177460964409723589042127132671543625554755208643201295148208069378722615252246848268438744421424205420768079223193600000000000 : Int) = (9688449107399000775465669739383561745498477591569488381805117662288390825220055282102726136355432103224680357970051571010460700526176363 : Int) * 33314454359446244822817613038478923489946534122342939115930033292934436604908312243100457345153127601535512477804649175667468061384570750716419250633748779296875 * (4962684913543218867470336 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogP6) / ((1 : Rat) - (q11EdgeS002G004082P01LogY ^ 2))) = N3.frac (9688449107399000775465669739383561745498477591569488381805117662288390825220055282102726136355432103224680357970051571010460700526176363) (33308859292956225249854009454686261177460964409723589042127132671543625554755208643201295148208069378722615252246848268438744421424205420768079223193600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (33308859292956225249854009454686261177460964409723589042127132671543625554755208643201295148208069378722615252246848268438744421424205420768079223193600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16654429646478112624927004727343130588730482204861794521063566335771812777377604321600647574104034689361307626123424134219372210712102710384039611596800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (9688449107399000775465669739383561745498477591569488381805117662288390825220055282102726136355432103224680357970051571010460700526176363 : Int) * (16654429646478112624927004727343130588730482204861794521063566335771812777377604321600647574104034689361307626123424134219372210712102710384039611596800000000000 : Int) = (9688449107399000775465669739383561745498477591569488381805117662288390825220055282102726136355432103224680357970051571010460700526176363 : Int) * 1 * 33308859292956225249854009454686261177460964409723589042127132671543625554755208643201295148208069378722615252246848268438744421424205420768079223193600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogP6) / ((1 : Rat) - (q11EdgeS002G004082P01LogY ^ 2)))) = N3.frac (9688449107399000775465669739383561745498477591569488381805117662288390825220055282102726136355432103224680357970051571010460700526176363) (16654429646478112624927004727343130588730482204861794521063566335771812777377604321600647574104034689361307626123424134219372210712102710384039611596800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G004082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G004082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G004082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G004082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((282095977215 : Int) * 1099511627776 - (1128383908859 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G004082P01LogUp - q11EdgeS002G004082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1128383908859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1128383908859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1128383908859 : Int) = (1 : Int) * 1099511627776 * (1128383908859 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G004082P01LogUp - q11EdgeS002G004082P01LogDown) / q11EdgeS002G004082P01LogDown) = N3.frac (1) (1128383908859) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (516813420605912754067234570620721316846518017107312419214905826086187410817401485358926373893085991288934532465265529040439958846240234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16654429646478112624927004727343130588730482204861794521063566335771812777377604321600647574104034689361307626123424134219372210712102710384039611596800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (427463694259604890706459788001807018444082376591452726040631535951476527952691844254416621068670223693606895737167886111630553408277302899857016697651200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((13395976186112816474545993756532352774960809501006730742028789602026943260875499025284365880165225314076917859284319190627225550846789288 : Int) * 16654429646478112624927004727343130588730482204861794521063566335771812777377604321600647574104034689361307626123424134219372210712102710384039611596800000000000 - (9688449107399000775465669739383561745498477591569488381805117662288390825220055282102726136355432103224680357970051571010460700526176363 : Int) * 516813420605912754067234570620721316846518017107312419214905826086187410817401485358926373893085991288934532465265529040439958846240234375) * (427463694259604890706459788001807018444082376591452726040631535951476527952691844254416621068670223693606895737167886111630553408277302899857016697651200000000000 : Int) = (11080001486834383574440925812321021597292819134417368912952406889100955653053395667318325678367093670115786990085253828658730197887262703338827809558381858566811 : Int) * 516813420605912754067234570620721316846518017107312419214905826086187410817401485358926373893085991288934532465265529040439958846240234375 * 16654429646478112624927004727343130588730482204861794521063566335771812777377604321600647574104034689361307626123424134219372210712102710384039611596800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogP6) / ((1 : Rat) - (q11EdgeS002G004082P01LogY ^ 2))))) = N3.frac (11080001486834383574440925812321021597292819134417368912952406889100955653053395667318325678367093670115786990085253828658730197887262703338827809558381858566811) (427463694259604890706459788001807018444082376591452726040631535951476527952691844254416621068670223693606895737167886111630553408277302899857016697651200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G004082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (427463694259604890706459788001807018444082376591452726040631535951476527952691844254416621068670223693606895737167886111630553408277302899857016697651200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4174450139253954010805271367205146664492991958900905527740542343276137968288006291547037315123732653257879841183280137808892123127708036131416178688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((11080001486834383574440925812321021597292819134417368912952406889100955653053395667318325678367093670115786990085253828658730197887262703338827809558381858566811 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 427463694259604890706459788001807018444082376591452726040631535951476527952691844254416621068670223693606895737167886111630553408277302899857016697651200000000000) * (4174450139253954010805271367205146664492991958900905527740542343276137968288006291547037315123732653257879841183280137808892123127708036131416178688000000000000000000000 : Int) = (5895219828343765629713664453004022934584182650138009489999809228295597826671166152931447862249073970534665760052068089794542552573891010650388783850931668217270355881667 : Int) * 427463694259604890706459788001807018444082376591452726040631535951476527952691844254416621068670223693606895737167886111630553408277302899857016697651200000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogP6) / ((1 : Rat) - (q11EdgeS002G004082P01LogY ^ 2))))) + ((q11EdgeS002G004082P01LogK : Rat) * L2.lo)) = N3.frac (5895219828343765629713664453004022934584182650138009489999809228295597826671166152931447862249073970534665760052068089794542552573891010650388783850931668217270355881667) (4174450139253954010805271367205146664492991958900905527740542343276137968288006291547037315123732653257879841183280137808892123127708036131416178688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (516813420605912754067234570620721316846518017107312419214905826086187410817401485358926373893085991288934532465265529040439958846240234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16654429646478112624927004727343130588730482204861794521063566335771812777377604321600647574104034689361307626123424134219372210712102710384039611596800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (256478216555762934423875872801084211066449425954871635624378921570885916771615106552649972641202134216164137442300731666978332044966381739914210018590720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((13395976186112816474545993756532352774960809501006730742028789602026943260875499025284365880165225314076917859284319190627225550846789288 : Int) * 16654429646478112624927004727343130588730482204861794521063566335771812777377604321600647574104034689361307626123424134219372210712102710384039611596800000000000 + (9688449107399000775465669739383561745498477591569488381805117662288390825220055282102726136355432103224680357970051571010460700526176363 : Int) * 516813420605912754067234570620721316846518017107312419214905826086187410817401485358926373893085991288934532465265529040439958846240234375) * (256478216555762934423875872801084211066449425954871635624378921570885916771615106552649972641202134216164137442300731666978332044966381739914210018590720000000000 : Int) = (6648000892100630144664853891625120847599575823278394361473205486570393732074196998014993889457672979772160958016152044504017438887383099591683807924605321372067 : Int) * 516813420605912754067234570620721316846518017107312419214905826086187410817401485358926373893085991288934532465265529040439958846240234375 * 16654429646478112624927004727343130588730482204861794521063566335771812777377604321600647574104034689361307626123424134219372210712102710384039611596800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogP6) / ((1 : Rat) - (q11EdgeS002G004082P01LogY ^ 2))))) = N3.frac (6648000892100630144664853891625120847599575823278394361473205486570393732074196998014993889457672979772160958016152044504017438887383099591683807924605321372067) (256478216555762934423875872801084211066449425954871635624378921570885916771615106552649972641202134216164137442300731666978332044966381739914210018590720000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (256478216555762934423875872801084211066449425954871635624378921570885916771615106552649972641202134216164137442300731666978332044966381739914210018590720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1128383908859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (256478216555762934423875872801084211066449425954871635624378921570885916771615106552649972641202134216164137442300731666978332044966381739914210018590720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((6648000892100630144664853891625120847599575823278394361473205486570393732074196998014993889457672979772160958016152044504017438887383099591683807924605321372067 : Int) * 1128383908859 + (1 : Int) * 256478216555762934423875872801084211066449425954871635624378921570885916771615106552649972641202134216164137442300731666978332044966381739914210018590720000000000) * (256478216555762934423875872801084211066449425954871635624378921570885916771615106552649972641202134216164137442300731666978332044966381739914210018590720000000000 : Int) = (6648000892327927090803609760599002546515579711998865271932154643739818373995224951350049864607078327360530625405767630155050086893509474984573428322685321372067 : Int) * 256478216555762934423875872801084211066449425954871635624378921570885916771615106552649972641202134216164137442300731666978332044966381739914210018590720000000000 * 1128383908859 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogP6) / ((1 : Rat) - (q11EdgeS002G004082P01LogY ^ 2))))) + ((q11EdgeS002G004082P01LogUp - q11EdgeS002G004082P01LogDown) / q11EdgeS002G004082P01LogDown)) = N3.frac (6648000892327927090803609760599002546515579711998865271932154643739818373995224951350049864607078327360530625405767630155050086893509474984573428322685321372067) (256478216555762934423875872801084211066449425954871635624378921570885916771615106552649972641202134216164137442300731666978332044966381739914210018590720000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G004082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (256478216555762934423875872801084211066449425954871635624378921570885916771615106552649972641202134216164137442300731666978332044966381739914210018590720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (12523350417761862032415814101615439993478975876702716583221627029828413904864018874641111945371197959773639523549840413426676369383124108394248536064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((6648000892327927090803609760599002546515579711998865271932154643739818373995224951350049864607078327360530625405767630155050086893509474984573428322685321372067 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 256478216555762934423875872801084211066449425954871635624378921570885916771615106552649972641202134216164137442300731666978332044966381739914210018590720000000000) * (12523350417761862032415814101615439993478975876702716583221627029828413904864018874641111945371197959773639523549840413426676369383124108394248536064000000000000000000000 : Int) = (17685659485042395372864236069281498269425772558663570088470795329524927672074628604990672995493806498439756966515433742107853255526641455599371107738224153563520482685879 : Int) * 256478216555762934423875872801084211066449425954871635624378921570885916771615106552649972641202134216164137442300731666978332044966381739914210018590720000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogP6) / ((1 : Rat) - (q11EdgeS002G004082P01LogY ^ 2))))) + ((q11EdgeS002G004082P01LogUp - q11EdgeS002G004082P01LogDown) / q11EdgeS002G004082P01LogDown)) + ((q11EdgeS002G004082P01LogK : Rat) * L2.hi)) = N3.frac (17685659485042395372864236069281498269425772558663570088470795329524927672074628604990672995493806498439756966515433742107853255526641455599371107738224153563520482685879) (12523350417761862032415814101615439993478975876702716583221627029828413904864018874641111945371197959773639523549840413426676369383124108394248536064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4174450139253954010805271367205146664492991958900905527740542343276137968288006291547037315123732653257879841183280137808892123127708036131416178688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1552746477579 : Int) * 4174450139253954010805271367205146664492991958900905527740542343276137968288006291547037315123732653257879841183280137808892123127708036131416178688000000000000000000000 ≤ (5895219828343765629713664453004022934584182650138009489999809228295597826671166152931447862249073970534665760052068089794542552573891010650388783850931668217270355881667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3861920401968454799304968709516857241588130885648644379637279316238430101559279510305439798525108747971446593233472130869550159634590780506450619366093030922498806382592 rfl
  have hInt114 : (5895219828343765629713664453004022934584182650138009489999809228295597826671166152931447862249073970534665760052068089794542552573891010650388783850931668217270355881667 : Int) * 1099511627776 < ((1552746477579 : Int)+1) * 4174450139253954010805271367205146664492991958900905527740542343276137968288006291547037315123732653257879841183280137808892123127708036131416178688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312529737285499211500302657688289422904861073252261148103263027037707866728726781241597516598623905286433247949808006939341963493117255624965559321906969077501193617407 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogP6) / ((1 : Rat) - (q11EdgeS002G004082P01LogY ^ 2))))) + ((q11EdgeS002G004082P01LogK : Rat) * L2.lo))) = N3.frac (1552746477579) 1099511627776 := root129_rdn_cert (1552746477579 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (12523350417761862032415814101615439993478975876702716583221627029828413904864018874641111945371197959773639523549840413426676369383124108394248536064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1552746477581 : Int)-1) * 12523350417761862032415814101615439993478975876702716583221627029828413904864018874641111945371197959773639523549840413426676369383124108394248536064000000000000000000000 < (17685659485042395372864236069281498269425772558663570088470795329524927672074628604990672995493806498439756966515433742107853255526641455599371107738224153563520482685879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11265322692531535818965435360120236446598839711554204360704254915542699942324822743532078402462682198536320892278056170769498175239032086711511335066196931068043779375103 rfl
  have hInt118 : (17685659485042395372864236069281498269425772558663570088470795329524927672074628604990672995493806498439756966515433742107853255526641455599371107738224153563520482685879 : Int) * 1099511627776 ≤ (1552746477581 : Int) * 12523350417761862032415814101615439993478975876702716583221627029828413904864018874641111945371197959773639523549840413426676369383124108394248536064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1258027725230326213450378741495203546880136165148512222517372114285713962539196131109033542908515761237318631271784242657178194144092021682737200997803068931956220624896 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogP6) / ((1 : Rat) - (q11EdgeS002G004082P01LogY ^ 2))))) + ((q11EdgeS002G004082P01LogUp - q11EdgeS002G004082P01LogDown) / q11EdgeS002G004082P01LogDown)) + ((q11EdgeS002G004082P01LogK : Rat) * L2.hi))) = N3.frac (1552746477581) 1099511627776 := root129_rup_cert (1552746477581 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G004082P01LogPositive.lo = N3.frac (1552746477579) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G004082P01LogPositive.hi = N3.frac (1552746477581) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1552746477579 : Int) * 1099511627776 = (1552746477579 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogP6) / ((1 : Rat) - (q11EdgeS002G004082P01LogY ^ 2))))) + ((q11EdgeS002G004082P01LogK : Rat) * L2.lo))) = q11EdgeS002G004082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1552746477581 : Int) * 1099511627776 = (1552746477581 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G004082P01LogY * q11EdgeS002G004082P01LogP6) / ((1 : Rat) - (q11EdgeS002G004082P01LogY ^ 2))))) + ((q11EdgeS002G004082P01LogUp - q11EdgeS002G004082P01LogDown) / q11EdgeS002G004082P01LogDown)) + ((q11EdgeS002G004082P01LogK : Rat) * L2.hi))) = q11EdgeS002G004082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G004082P01LogValue : QI := ⟨((1552746477579 : Rat) / 1099511627776), ((1552746477581 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G004082P01LogValue_exact : logI q11EdgeS002G004082P01LogArgument = q11EdgeS002G004082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G004082P01LogArgument q11EdgeS002G004082P01LogK q11EdgeS002G004082P01LogPositive q11EdgeS002G004082P01LogValue q11EdgeS002G004082P01LogK_exact q11EdgeS002G004082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P01LogArgument = N3.frac (41396921821385072689101520123555321631249) (10084421742324269467946349831244506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10084421742324269467946349831244506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10084421742324269467946349831244506249999 rfl
  have hInt7 : (0 : Int) * 10084421742324269467946349831244506250000 < (41396921821385072689101520123555321631249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41396921821385072689101520123555321631248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G004082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082P01LogPositive.lo = N3.frac (1552746477579) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G004082P01LogPositive.hi = N3.frac (1552746477581) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G004082P01LogValue.lo = N3.frac (1552746477579) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G004082P01LogValue.hi = N3.frac (1552746477581) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1552746477579 : Int) * 1099511627776 = (1552746477579 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G004082P01LogPositive.lo = q11EdgeS002G004082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1552746477581 : Int) * 1099511627776 = (1552746477581 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G004082P01LogPositive.hi = q11EdgeS002G004082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G004082P01AtanMagnitude : Rat := ((28988396347081556849 : Rat) / 2123208995000000000)
def q11EdgeS002G004082P01AtanReduced : Rat := ((2123208995000000000 : Rat) / 28988396347081556849)
def q11EdgeS002G004082P01AtanRatio : Rat := ((2123208995000000000 : Rat) / 28988396347081556849)
def q11EdgeS002G004082P01AtanDown : Rat := ((80531980805 : Rat) / 1099511627776)
def q11EdgeS002G004082P01AtanUp : Rat := ((40265990403 : Rat) / 549755813888)
def q11EdgeS002G004082P01AtanIndex : Nat := 0
theorem q11EdgeS002G004082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G004082P01AtanArgument = q11EdgeS002G004082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G004082P01AtanArgument = N3.frac (28988396347081556849) (2123208995000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2123208995000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2123208994999999999 rfl
  have hInt5 : (0 : Int) * 2123208995000000000 ≤ (28988396347081556849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28988396347081556849 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G004082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G004082P01AtanMagnitude = N3.frac (28988396347081556849) (2123208995000000000) := rfl
  have hInt8 : (2123208995000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2123208995000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (28988396347081556849 : Int) * 2123208995000000000 = (28988396347081556849 : Int) * 2123208995000000000 := rfl
  have hBridge11 : q11EdgeS002G004082P01AtanArgument = q11EdgeS002G004082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G004082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G004082P01AtanMagnitude = q11EdgeS002G004082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G004082P01AtanMagnitude = N3.frac (28988396347081556849) (2123208995000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2123208995000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2123208994999999999 rfl
  have hInt5 : (1 : Int) * 2123208995000000000 < (28988396347081556849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26865187352081556848 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G004082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2123208995000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28988396347081556849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (28988396347081556849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2123208995000000000 * (28988396347081556849 : Int) = (2123208995000000000 : Int) * 1 * (28988396347081556849 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G004082P01AtanMagnitude) = N3.frac (2123208995000000000) (28988396347081556849) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G004082P01AtanReduced = N3.frac (2123208995000000000) (28988396347081556849) := rfl
  have hInt14 : (28988396347081556849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (28988396347081556849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2123208995000000000 : Int) * 28988396347081556849 = (2123208995000000000 : Int) * 28988396347081556849 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G004082P01AtanMagnitude) = q11EdgeS002G004082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G004082P01AtanIndex_exact : atIdx q11EdgeS002G004082P01AtanReduced = q11EdgeS002G004082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G004082P01AtanReduced = N3.frac (2123208995000000000) (28988396347081556849) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (28988396347081556849 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28988396347081556848 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2123208995000000000 : Int) * 8 < (1 : Int) * 28988396347081556849 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12002724387081556848 rfl
  have hBridge13 : q11EdgeS002G004082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G004082P01AtanIndex]
theorem q11EdgeS002G004082P01AtanRatio_exact : (q11EdgeS002G004082P01AtanReduced - (q11EdgeS002G004082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G004082P01AtanReduced * ((q11EdgeS002G004082P01AtanIndex : Rat) / 4)) = q11EdgeS002G004082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G004082P01AtanReduced = N3.frac (2123208995000000000) (28988396347081556849) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G004082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G004082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G004082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G004082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (28988396347081556849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28988396347081556849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2123208995000000000 : Int) * 1 - (0 : Int) * 28988396347081556849) * (28988396347081556849 : Int) = (2123208995000000000 : Int) * 28988396347081556849 * 1 := rfl
  have hBridge16 : (q11EdgeS002G004082P01AtanReduced - ((q11EdgeS002G004082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (2123208995000000000) (28988396347081556849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (28988396347081556849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2123208995000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 28988396347081556849 * 1 := rfl
  have hBridge22 : (q11EdgeS002G004082P01AtanReduced * ((q11EdgeS002G004082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G004082P01AtanReduced * ((q11EdgeS002G004082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (28988396347081556849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28988396347081556849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2123208995000000000 : Int) * 1 * (28988396347081556849 : Int) = (2123208995000000000 : Int) * 28988396347081556849 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082P01AtanReduced - ((q11EdgeS002G004082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082P01AtanReduced * ((q11EdgeS002G004082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2123208995000000000) (28988396347081556849) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G004082P01AtanRatio = N3.frac (2123208995000000000) (28988396347081556849) := rfl
  have hInt35 : (28988396347081556849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (28988396347081556849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2123208995000000000 : Int) * 28988396347081556849 = (2123208995000000000 : Int) * 28988396347081556849 := rfl
  have hBridge38 : ((q11EdgeS002G004082P01AtanReduced - ((q11EdgeS002G004082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G004082P01AtanReduced * ((q11EdgeS002G004082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G004082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G004082P01AtanDown_exact : rdn q11EdgeS002G004082P01AtanRatio = q11EdgeS002G004082P01AtanDown := by
  have hBridge1 : q11EdgeS002G004082P01AtanRatio = N3.frac (2123208995000000000) (28988396347081556849) := rfl
  have hInt2 : 0 < (28988396347081556849 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (80531980805 : Int) * 28988396347081556849 ≤ (2123208995000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10190991186815716555 rfl
  have hInt4 : (2123208995000000000 : Int) * 1099511627776 < ((80531980805 : Int)+1) * 28988396347081556849 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18797405160265840293 rfl
  have hBridge5 : (rdn q11EdgeS002G004082P01AtanRatio) = N3.frac (80531980805) 1099511627776 := root129_rdn_cert (80531980805 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082P01AtanDown = N3.frac (80531980805) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80531980805 : Int) * 1099511627776 = (80531980805 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G004082P01AtanRatio) = q11EdgeS002G004082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G004082P01AtanUp_exact : rup q11EdgeS002G004082P01AtanRatio = q11EdgeS002G004082P01AtanUp := by
  have hBridge1 : q11EdgeS002G004082P01AtanRatio = N3.frac (2123208995000000000) (28988396347081556849) := rfl
  have hInt2 : 0 < (28988396347081556849 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((80531980806 : Int)-1) * 28988396347081556849 < (2123208995000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10190991186815716554 rfl
  have hInt4 : (2123208995000000000 : Int) * 1099511627776 ≤ (80531980806 : Int) * 28988396347081556849 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18797405160265840294 rfl
  have hBridge5 : (rup q11EdgeS002G004082P01AtanRatio) = N3.frac (80531980806) 1099511627776 := root129_rup_cert (80531980806 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G004082P01AtanUp = N3.frac (40265990403) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80531980806 : Int) * 549755813888 = (40265990403 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G004082P01AtanRatio) = q11EdgeS002G004082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G004082P01AtanH0 : Rat := ((1786309445503217381289641436146990101503726196174423852868842065118884602708309045568701072844728709328680295333123180996793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G004082P01AtanH1 : Rat := ((491830888498690347482725113734638250085141986655920317628046919897383391854313787418218116477661791 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G004082P01AtanH2 : Rat := ((1219752687217886296324189360940540212455581418930892432335592491290581094893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G004082P01AtanH3 : Rat := ((144087603609717350905701038680169371238736552309199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G004082P01AtanH4 : Rat := ((13239815416369528925735711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G004082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G004082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G004082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G004082P01AtanP1 : Rat := ((6485399932376888448025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G004082P01AtanP2 : Rat := ((42060412282874149254527885970854693126400625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G004082P01AtanP3 : Rat := ((272778594975096055848457087766416006431479076454954266710640015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G004082P01AtanP4 : Rat := ((1769078281405350603607655815319256116393521707480861770018662653413778974743368000390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G004082P01AtanP5 : Rat := ((11473180166595682836986846784275594541793170224541947971077044436072549973394816173125738986766170250009765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G004082P01AtanP6 : Rat := ((74408161876587499209387521071732461262469088133049363029242857489795418809736687304119195160292598919217294902810044307500244140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G004082P01AtanH6_exact : hsum (-q11EdgeS002G004082P01AtanDown ^ 2) 6 0 = q11EdgeS002G004082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G004082P01AtanDown = N3.frac (80531980805) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80531980805 : Int) * (80531980805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6485399932376888448025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanDown) = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P01AtanDown ^ 2) = (q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanDown) := pow_two q11EdgeS002G004082P01AtanDown
  have hBridge8 : (q11EdgeS002G004082P01AtanDown ^ 2) = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P01AtanDown ^ 2)) = N3.frac (-6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G004082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G004082P01AtanH5_exact : hsum (-q11EdgeS002G004082P01AtanDown ^ 2) 5 1 = q11EdgeS002G004082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G004082P01AtanDown = N3.frac (80531980805) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80531980805 : Int) * (80531980805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6485399932376888448025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanDown) = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P01AtanDown ^ 2) = (q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanDown) := pow_two q11EdgeS002G004082P01AtanDown
  have hBridge8 : (q11EdgeS002G004082P01AtanDown ^ 2) = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P01AtanDown ^ 2)) = N3.frac (-6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6485399932376888448025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P01AtanDown ^ 2)) * q11EdgeS002G004082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082P01AtanDown ^ 2)) * q11EdgeS002G004082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G004082P01AtanDown ^ 2)) * q11EdgeS002G004082P01AtanH6)) = q11EdgeS002G004082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P01AtanDown ^ 2) 5 0 q11EdgeS002G004082P01AtanH6 q11EdgeS002G004082P01AtanH5 q11EdgeS002G004082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7f50ab6fa5fd7499 : q11EdgeS002G004082P01AtanH4 = N3.frac (13239815416369528925735711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G004082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P01AtanH4_exact : hsum (-q11EdgeS002G004082P01AtanDown ^ 2) 4 2 = q11EdgeS002G004082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G004082P01AtanDown = N3.frac (80531980805) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80531980805 : Int) * (80531980805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6485399932376888448025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanDown) = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P01AtanDown ^ 2) = (q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanDown) := pow_two q11EdgeS002G004082P01AtanDown
  have hBridge8 : (q11EdgeS002G004082P01AtanDown ^ 2) = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P01AtanDown ^ 2)) = N3.frac (-6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P01AtanH4 = N3.frac (13239815416369528925735711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7f50ab6fa5fd7499
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6485399932376888448025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6485399932376888448025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P01AtanDown ^ 2)) * q11EdgeS002G004082P01AtanH5) = N3.frac (-6485399932376888448025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6485399932376888448025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13239815416369528925735711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082P01AtanDown ^ 2)) * q11EdgeS002G004082P01AtanH5)) = N3.frac (13239815416369528925735711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13239815416369528925735711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13239815416369528925735711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G004082P01AtanDown ^ 2)) * q11EdgeS002G004082P01AtanH5)) = q11EdgeS002G004082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P01AtanDown ^ 2) 4 1 q11EdgeS002G004082P01AtanH5 q11EdgeS002G004082P01AtanH4 q11EdgeS002G004082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_442b3a67df930c09 : q11EdgeS002G004082P01AtanH3 = N3.frac (144087603609717350905701038680169371238736552309199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G004082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P01AtanH3_exact : hsum (-q11EdgeS002G004082P01AtanDown ^ 2) 3 3 = q11EdgeS002G004082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G004082P01AtanDown = N3.frac (80531980805) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80531980805 : Int) * (80531980805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6485399932376888448025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanDown) = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P01AtanDown ^ 2) = (q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanDown) := pow_two q11EdgeS002G004082P01AtanDown
  have hBridge8 : (q11EdgeS002G004082P01AtanDown ^ 2) = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P01AtanDown ^ 2)) = N3.frac (-6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P01AtanH3 = N3.frac (144087603609717350905701038680169371238736552309199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_442b3a67df930c09
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P01AtanH4 = N3.frac (13239815416369528925735711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7f50ab6fa5fd7499
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6485399932376888448025 : Int) * (13239815416369528925735711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-85865498006005428066251394106092529600109920775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P01AtanDown ^ 2)) * q11EdgeS002G004082P01AtanH4) = N3.frac (-85865498006005428066251394106092529600109920775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-85865498006005428066251394106092529600109920775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144087603609717350905701038680169371238736552309199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082P01AtanDown ^ 2)) * q11EdgeS002G004082P01AtanH4)) = N3.frac (144087603609717350905701038680169371238736552309199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144087603609717350905701038680169371238736552309199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144087603609717350905701038680169371238736552309199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G004082P01AtanDown ^ 2)) * q11EdgeS002G004082P01AtanH4)) = q11EdgeS002G004082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P01AtanDown ^ 2) 3 2 q11EdgeS002G004082P01AtanH4 q11EdgeS002G004082P01AtanH3 q11EdgeS002G004082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cf34e511bd00ca2a : q11EdgeS002G004082P01AtanH2 = N3.frac (1219752687217886296324189360940540212455581418930892432335592491290581094893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G004082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P01AtanH2_exact : hsum (-q11EdgeS002G004082P01AtanDown ^ 2) 2 4 = q11EdgeS002G004082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G004082P01AtanDown = N3.frac (80531980805) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80531980805 : Int) * (80531980805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6485399932376888448025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanDown) = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P01AtanDown ^ 2) = (q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanDown) := pow_two q11EdgeS002G004082P01AtanDown
  have hBridge8 : (q11EdgeS002G004082P01AtanDown ^ 2) = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P01AtanDown ^ 2)) = N3.frac (-6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P01AtanH2 = N3.frac (1219752687217886296324189360940540212455581418930892432335592491290581094893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf34e511bd00ca2a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P01AtanH3 = N3.frac (144087603609717350905701038680169371238736552309199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_442b3a67df930c09
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6485399932376888448025 : Int) * (144087603609717350905701038680169371238736552309199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-934465734706808815407161414860463802572984320782301128536121241040881975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P01AtanDown ^ 2)) * q11EdgeS002G004082P01AtanH3) = N3.frac (-934465734706808815407161414860463802572984320782301128536121241040881975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-934465734706808815407161414860463802572984320782301128536121241040881975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219752687217886296324189360940540212455581418930892432335592491290581094893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082P01AtanDown ^ 2)) * q11EdgeS002G004082P01AtanH3)) = N3.frac (1219752687217886296324189360940540212455581418930892432335592491290581094893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219752687217886296324189360940540212455581418930892432335592491290581094893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219752687217886296324189360940540212455581418930892432335592491290581094893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G004082P01AtanDown ^ 2)) * q11EdgeS002G004082P01AtanH3)) = q11EdgeS002G004082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P01AtanDown ^ 2) 2 3 q11EdgeS002G004082P01AtanH3 q11EdgeS002G004082P01AtanH2 q11EdgeS002G004082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c0efec7a49bfb998 : q11EdgeS002G004082P01AtanH1 = N3.frac (491830888498690347482725113734638250085141986655920317628046919897383391854313787418218116477661791) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G004082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P01AtanH1_exact : hsum (-q11EdgeS002G004082P01AtanDown ^ 2) 1 5 = q11EdgeS002G004082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G004082P01AtanDown = N3.frac (80531980805) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80531980805 : Int) * (80531980805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6485399932376888448025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanDown) = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P01AtanDown ^ 2) = (q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanDown) := pow_two q11EdgeS002G004082P01AtanDown
  have hBridge8 : (q11EdgeS002G004082P01AtanDown ^ 2) = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P01AtanDown ^ 2)) = N3.frac (-6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P01AtanH1 = N3.frac (491830888498690347482725113734638250085141986655920317628046919897383391854313787418218116477661791) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c0efec7a49bfb998
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P01AtanH2 = N3.frac (1219752687217886296324189360940540212455581418930892432335592491290581094893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf34e511bd00ca2a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6485399932376888448025 : Int) * (1219752687217886296324189360940540212455581418930892432335592491290581094893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1582116799039881550524900390528288388082758008466472229719691509549364801014179637086125604687265 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P01AtanDown ^ 2)) * q11EdgeS002G004082P01AtanH2) = N3.frac (-1582116799039881550524900390528288388082758008466472229719691509549364801014179637086125604687265) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1582116799039881550524900390528288388082758008466472229719691509549364801014179637086125604687265 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491830888498690347482725113734638250085141986655920317628046919897383391854313787418218116477661791 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082P01AtanDown ^ 2)) * q11EdgeS002G004082P01AtanH2)) = N3.frac (491830888498690347482725113734638250085141986655920317628046919897383391854313787418218116477661791) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491830888498690347482725113734638250085141986655920317628046919897383391854313787418218116477661791 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491830888498690347482725113734638250085141986655920317628046919897383391854313787418218116477661791 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G004082P01AtanDown ^ 2)) * q11EdgeS002G004082P01AtanH2)) = q11EdgeS002G004082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P01AtanDown ^ 2) 1 4 q11EdgeS002G004082P01AtanH2 q11EdgeS002G004082P01AtanH1 q11EdgeS002G004082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1ad2936cddf3e5b0 : q11EdgeS002G004082P01AtanH0 = N3.frac (1786309445503217381289641436146990101503726196174423852868842065118884602708309045568701072844728709328680295333123180996793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G004082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P01AtanH0_exact : hsum (-q11EdgeS002G004082P01AtanDown ^ 2) 0 6 = q11EdgeS002G004082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G004082P01AtanDown = N3.frac (80531980805) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80531980805 : Int) * (80531980805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6485399932376888448025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanDown) = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G004082P01AtanDown ^ 2) = (q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanDown) := pow_two q11EdgeS002G004082P01AtanDown
  have hBridge8 : (q11EdgeS002G004082P01AtanDown ^ 2) = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G004082P01AtanDown ^ 2)) = N3.frac (-6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G004082P01AtanH0 = N3.frac (1786309445503217381289641436146990101503726196174423852868842065118884602708309045568701072844728709328680295333123180996793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1ad2936cddf3e5b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G004082P01AtanH1 = N3.frac (491830888498690347482725113734638250085141986655920317628046919897383391854313787418218116477661791) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c0efec7a49bfb998
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6485399932376888448025 : Int) * (491830888498690347482725113734638250085141986655920317628046919897383391854313787418218116477661791 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-3189720011010271341910550051097127406759918256228041522804868963784199349361902309643156978406807856400602843990831912775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G004082P01AtanDown ^ 2)) * q11EdgeS002G004082P01AtanH1) = N3.frac (-3189720011010271341910550051097127406759918256228041522804868963784199349361902309643156978406807856400602843990831912775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-3189720011010271341910550051097127406759918256228041522804868963784199349361902309643156978406807856400602843990831912775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1786309445503217381289641436146990101503726196174423852868842065118884602708309045568701072844728709328680295333123180996793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082P01AtanDown ^ 2)) * q11EdgeS002G004082P01AtanH1)) = N3.frac (1786309445503217381289641436146990101503726196174423852868842065118884602708309045568701072844728709328680295333123180996793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1786309445503217381289641436146990101503726196174423852868842065118884602708309045568701072844728709328680295333123180996793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1786309445503217381289641436146990101503726196174423852868842065118884602708309045568701072844728709328680295333123180996793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G004082P01AtanDown ^ 2)) * q11EdgeS002G004082P01AtanH1)) = q11EdgeS002G004082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G004082P01AtanDown ^ 2) 0 5 q11EdgeS002G004082P01AtanH1 q11EdgeS002G004082P01AtanH0 q11EdgeS002G004082P01AtanH1_exact hBridge33
theorem q11EdgeS002G004082P01AtanP0_exact : (q11EdgeS002G004082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G004082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G004082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G004082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_08be4df9456b4072 : q11EdgeS002G004082P01AtanP1 = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G004082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P01AtanP1_exact : (q11EdgeS002G004082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G004082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G004082P01AtanP1 = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_08be4df9456b4072
  have hBridge2 : q11EdgeS002G004082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G004082P01AtanDown = N3.frac (80531980805) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80531980805 : Int) * (80531980805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6485399932376888448025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanDown) = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P01AtanDown ^ 2) = (q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanDown) := pow_two q11EdgeS002G004082P01AtanDown
  have hBridge10 : (q11EdgeS002G004082P01AtanDown ^ 2) = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6485399932376888448025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6485399932376888448025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P01AtanP0 * (q11EdgeS002G004082P01AtanDown ^ 2)) = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6485399932376888448025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6485399932376888448025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P01AtanP0 * (q11EdgeS002G004082P01AtanDown ^ 2)) = q11EdgeS002G004082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P01AtanDown ^ 2) 0 q11EdgeS002G004082P01AtanP0 q11EdgeS002G004082P01AtanP1 q11EdgeS002G004082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_71b399e2e3e0349a : q11EdgeS002G004082P01AtanP2 = N3.frac (42060412282874149254527885970854693126400625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G004082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P01AtanP2_exact : (q11EdgeS002G004082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G004082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G004082P01AtanP2 = N3.frac (42060412282874149254527885970854693126400625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_71b399e2e3e0349a
  have hBridge2 : q11EdgeS002G004082P01AtanP1 = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_08be4df9456b4072
  have hBridge3 : q11EdgeS002G004082P01AtanDown = N3.frac (80531980805) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80531980805 : Int) * (80531980805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6485399932376888448025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanDown) = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P01AtanDown ^ 2) = (q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanDown) := pow_two q11EdgeS002G004082P01AtanDown
  have hBridge10 : (q11EdgeS002G004082P01AtanDown ^ 2) = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6485399932376888448025 : Int) * (6485399932376888448025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (42060412282874149254527885970854693126400625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P01AtanP1 * (q11EdgeS002G004082P01AtanDown ^ 2)) = N3.frac (42060412282874149254527885970854693126400625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42060412282874149254527885970854693126400625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (42060412282874149254527885970854693126400625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P01AtanP1 * (q11EdgeS002G004082P01AtanDown ^ 2)) = q11EdgeS002G004082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P01AtanDown ^ 2) 1 q11EdgeS002G004082P01AtanP1 q11EdgeS002G004082P01AtanP2 q11EdgeS002G004082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_983a05ce3c4c5f5f : q11EdgeS002G004082P01AtanP3 = N3.frac (272778594975096055848457087766416006431479076454954266710640015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G004082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P01AtanP3_exact : (q11EdgeS002G004082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G004082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G004082P01AtanP3 = N3.frac (272778594975096055848457087766416006431479076454954266710640015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_983a05ce3c4c5f5f
  have hBridge2 : q11EdgeS002G004082P01AtanP2 = N3.frac (42060412282874149254527885970854693126400625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_71b399e2e3e0349a
  have hBridge3 : q11EdgeS002G004082P01AtanDown = N3.frac (80531980805) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80531980805 : Int) * (80531980805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6485399932376888448025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanDown) = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P01AtanDown ^ 2) = (q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanDown) := pow_two q11EdgeS002G004082P01AtanDown
  have hBridge10 : (q11EdgeS002G004082P01AtanDown ^ 2) = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42060412282874149254527885970854693126400625 : Int) * (6485399932376888448025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (272778594975096055848457087766416006431479076454954266710640015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P01AtanP2 * (q11EdgeS002G004082P01AtanDown ^ 2)) = N3.frac (272778594975096055848457087766416006431479076454954266710640015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (272778594975096055848457087766416006431479076454954266710640015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (272778594975096055848457087766416006431479076454954266710640015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P01AtanP2 * (q11EdgeS002G004082P01AtanDown ^ 2)) = q11EdgeS002G004082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P01AtanDown ^ 2) 2 q11EdgeS002G004082P01AtanP2 q11EdgeS002G004082P01AtanP3 q11EdgeS002G004082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d4eb741ebe734807 : q11EdgeS002G004082P01AtanP4 = N3.frac (1769078281405350603607655815319256116393521707480861770018662653413778974743368000390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G004082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P01AtanP4_exact : (q11EdgeS002G004082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G004082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G004082P01AtanP4 = N3.frac (1769078281405350603607655815319256116393521707480861770018662653413778974743368000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d4eb741ebe734807
  have hBridge2 : q11EdgeS002G004082P01AtanP3 = N3.frac (272778594975096055848457087766416006431479076454954266710640015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_983a05ce3c4c5f5f
  have hBridge3 : q11EdgeS002G004082P01AtanDown = N3.frac (80531980805) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80531980805 : Int) * (80531980805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6485399932376888448025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanDown) = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P01AtanDown ^ 2) = (q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanDown) := pow_two q11EdgeS002G004082P01AtanDown
  have hBridge10 : (q11EdgeS002G004082P01AtanDown ^ 2) = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (272778594975096055848457087766416006431479076454954266710640015625 : Int) * (6485399932376888448025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1769078281405350603607655815319256116393521707480861770018662653413778974743368000390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P01AtanP3 * (q11EdgeS002G004082P01AtanDown ^ 2)) = N3.frac (1769078281405350603607655815319256116393521707480861770018662653413778974743368000390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1769078281405350603607655815319256116393521707480861770018662653413778974743368000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1769078281405350603607655815319256116393521707480861770018662653413778974743368000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P01AtanP3 * (q11EdgeS002G004082P01AtanDown ^ 2)) = q11EdgeS002G004082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P01AtanDown ^ 2) 3 q11EdgeS002G004082P01AtanP3 q11EdgeS002G004082P01AtanP4 q11EdgeS002G004082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a0d6d0adb912e34a : q11EdgeS002G004082P01AtanP5 = N3.frac (11473180166595682836986846784275594541793170224541947971077044436072549973394816173125738986766170250009765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G004082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P01AtanP5_exact : (q11EdgeS002G004082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G004082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G004082P01AtanP5 = N3.frac (11473180166595682836986846784275594541793170224541947971077044436072549973394816173125738986766170250009765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a0d6d0adb912e34a
  have hBridge2 : q11EdgeS002G004082P01AtanP4 = N3.frac (1769078281405350603607655815319256116393521707480861770018662653413778974743368000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d4eb741ebe734807
  have hBridge3 : q11EdgeS002G004082P01AtanDown = N3.frac (80531980805) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80531980805 : Int) * (80531980805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6485399932376888448025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanDown) = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P01AtanDown ^ 2) = (q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanDown) := pow_two q11EdgeS002G004082P01AtanDown
  have hBridge10 : (q11EdgeS002G004082P01AtanDown ^ 2) = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1769078281405350603607655815319256116393521707480861770018662653413778974743368000390625 : Int) * (6485399932376888448025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (11473180166595682836986846784275594541793170224541947971077044436072549973394816173125738986766170250009765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P01AtanP4 * (q11EdgeS002G004082P01AtanDown ^ 2)) = N3.frac (11473180166595682836986846784275594541793170224541947971077044436072549973394816173125738986766170250009765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11473180166595682836986846784275594541793170224541947971077044436072549973394816173125738986766170250009765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (11473180166595682836986846784275594541793170224541947971077044436072549973394816173125738986766170250009765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P01AtanP4 * (q11EdgeS002G004082P01AtanDown ^ 2)) = q11EdgeS002G004082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P01AtanDown ^ 2) 4 q11EdgeS002G004082P01AtanP4 q11EdgeS002G004082P01AtanP5 q11EdgeS002G004082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_554a0f5a26032d63 : q11EdgeS002G004082P01AtanP6 = N3.frac (74408161876587499209387521071732461262469088133049363029242857489795418809736687304119195160292598919217294902810044307500244140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G004082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P01AtanP6_exact : (q11EdgeS002G004082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G004082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G004082P01AtanP6 = N3.frac (74408161876587499209387521071732461262469088133049363029242857489795418809736687304119195160292598919217294902810044307500244140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_554a0f5a26032d63
  have hBridge2 : q11EdgeS002G004082P01AtanP5 = N3.frac (11473180166595682836986846784275594541793170224541947971077044436072549973394816173125738986766170250009765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a0d6d0adb912e34a
  have hBridge3 : q11EdgeS002G004082P01AtanDown = N3.frac (80531980805) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80531980805 : Int) * (80531980805 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6485399932376888448025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanDown) = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G004082P01AtanDown ^ 2) = (q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanDown) := pow_two q11EdgeS002G004082P01AtanDown
  have hBridge10 : (q11EdgeS002G004082P01AtanDown ^ 2) = N3.frac (6485399932376888448025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11473180166595682836986846784275594541793170224541947971077044436072549973394816173125738986766170250009765625 : Int) * (6485399932376888448025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (74408161876587499209387521071732461262469088133049363029242857489795418809736687304119195160292598919217294902810044307500244140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G004082P01AtanP5 * (q11EdgeS002G004082P01AtanDown ^ 2)) = N3.frac (74408161876587499209387521071732461262469088133049363029242857489795418809736687304119195160292598919217294902810044307500244140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74408161876587499209387521071732461262469088133049363029242857489795418809736687304119195160292598919217294902810044307500244140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (74408161876587499209387521071732461262469088133049363029242857489795418809736687304119195160292598919217294902810044307500244140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G004082P01AtanP5 * (q11EdgeS002G004082P01AtanDown ^ 2)) = q11EdgeS002G004082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G004082P01AtanDown ^ 2) 5 q11EdgeS002G004082P01AtanP5 q11EdgeS002G004082P01AtanP6 q11EdgeS002G004082P01AtanP5_exact hBridge19
def q11EdgeS002G004082P01AtanSeries : QI := ⟨((2260830905997363185438119125352946554958307651918859848712156978969493950566298384018537076004199746497868093966001743046427107286035264674601999058438530243495 : Rat) / (9009 * 2 ^ 520)), ((2260830906025495323367932176584152977822566826001504468988833701173825265224523287469003578709940408525678897029390067384620949203940979161018337778704792970329 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G004082P01AtanShifted : QI := ⟨((2260830905997363185438119125352946554958307651918859848712156978969493950566298384018537076004199746497868093966001743046427107286035264674601999058438530243495 : Rat) / (9009 * 2 ^ 520)), ((2260830906025495323367932176584152977822566826001504468988833701173825265224523287469003578709940408525678897029390067384620949203940979161018337778704792970329 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G004082P01AtanPositive : QI := ⟨((4416664958810700677329896824577429115955725389347215955327858427121382441035102095861667595073773741762095297047201113249204642339312277239435210402850293576247089995013186807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4416664958813383567085567892438175316533455476134435508227469669296657186093286882344475984647234737480263665631851718885102278570851082448743588497999322434155596250371562249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G004082P01AtanValue : QI := ⟨((1646720390827 : Rat) / 1099511627776), ((1646720390829 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d85d39e950a3334c : q11EdgeS002G004082P01AtanSeries.lo = N3.frac (2260830905997363185438119125352946554958307651918859848712156978969493950566298384018537076004199746497868093966001743046427107286035264674601999058438530243495) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f0fc351163ce4adb : q11EdgeS002G004082P01AtanSeries.hi = N3.frac (2260830906025495323367932176584152977822566826001504468988833701173825265224523287469003578709940408525678897029390067384620949203940979161018337778704792970329) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P01AtanSeries_exact : atser q11EdgeS002G004082P01AtanRatio = q11EdgeS002G004082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G004082P01AtanRatio q11EdgeS002G004082P01AtanDown q11EdgeS002G004082P01AtanUp q11EdgeS002G004082P01AtanH0 q11EdgeS002G004082P01AtanP6 q11EdgeS002G004082P01AtanSeries
    q11EdgeS002G004082P01AtanDown_exact q11EdgeS002G004082P01AtanUp_exact q11EdgeS002G004082P01AtanH0_exact q11EdgeS002G004082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P01AtanDown = N3.frac (80531980805) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G004082P01AtanUp = N3.frac (40265990403) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G004082P01AtanH0 = N3.frac (1786309445503217381289641436146990101503726196174423852868842065118884602708309045568701072844728709328680295333123180996793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1ad2936cddf3e5b0
  have hBridge7 : q11EdgeS002G004082P01AtanP6 = N3.frac (74408161876587499209387521071732461262469088133049363029242857489795418809736687304119195160292598919217294902810044307500244140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_554a0f5a26032d63
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (80531980805 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80531980805 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G004082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (80531980805 : Int) * (1786309445503217381289641436146990101503726196174423852868842065118884602708309045568701072844728709328680295333123180996793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (143855037977055295715759770281122040012823079666294366151167733370730574868315595071746505107114599165089705979748807092734274642558365 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanH0) = N3.frac (143855037977055295715759770281122040012823079666294366151167733370730574868315595071746505107114599165089705979748807092734274642558365) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (80531980805 : Int) * (74408161876587499209387521071732461262469088133049363029242857489795418809736687304119195160292598919217294902810044307500244140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5992236663980677265233348522755291598484566672436584589588462453051555150962650849079614222080732474345970938737122828732809178665626220703125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanP6) = N3.frac (5992236663980677265233348522755291598484566672436584589588462453051555150962650849079614222080732474345970938737122828732809178665626220703125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5992236663980677265233348522755291598484566672436584589588462453051555150962650849079614222080732474345970938737122828732809178665626220703125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5992236663980677265233348522755291598484566672436584589588462453051555150962650849079614222080732474345970938737122828732809178665626220703125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanP6) / (13 : Rat)) = N3.frac (5992236663980677265233348522755291598484566672436584589588462453051555150962650849079614222080732474345970938737122828732809178665626220703125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((143855037977055295715759770281122040012823079666294366151167733370730574868315595071746505107114599165089705979748807092734274642558365 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5992236663980677265233348522755291598484566672436584589588462453051555150962650849079614222080732474345970938737122828732809178665626220703125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2260830905997363185438119125352946554958307651918859848712156978969493950566298384018537076004199746497868093966001743046427107286035264674601999058438530243495 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanH0) - ((q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanP6) / (13 : Rat))) = N3.frac (2260830905997363185438119125352946554958307651918859848712156978969493950566298384018537076004199746497868093966001743046427107286035264674601999058438530243495) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((143855037977055295715759770281122040012823079666294366151167733370730574868315595071746505107114599165089705979748807092734274642558365 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5992236663980677265233348522755291598484566672436584589588462453051555150962650849079614222080732474345970938737122828732809178665626220703125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2260830905997371490678135402571636168379360190753015348321564976075735120175258313473976310238276570843179897861211186562148196938275888348123629616380424774745 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanH0) + ((q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanP6) / (13 : Rat))) = N3.frac (2260830905997371490678135402571636168379360190753015348321564976075735120175258313473976310238276570843179897861211186562148196938275888348123629616380424774745) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((40265990403 : Int) * 1099511627776 - (80531980805 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G004082P01AtanUp - q11EdgeS002G004082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2260830905997371490678135402571636168379360190753015348321564976075735120175258313473976310238276570843179897861211186562148196938275888348123629616380424774745 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2260830906025495323367932176584152977822566826001504468988833701173825265224523287469003578709940408525678897029390067384620949203940979161018337778704792970329 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanH0) + ((q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G004082P01AtanUp - q11EdgeS002G004082P01AtanDown)) = N3.frac (2260830906025495323367932176584152977822566826001504468988833701173825265224523287469003578709940408525678897029390067384620949203940979161018337778704792970329) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G004082P01AtanSeries.lo = N3.frac (2260830905997363185438119125352946554958307651918859848712156978969493950566298384018537076004199746497868093966001743046427107286035264674601999058438530243495) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d85d39e950a3334c
  have hBridge52 : q11EdgeS002G004082P01AtanSeries.hi = N3.frac (2260830906025495323367932176584152977822566826001504468988833701173825265224523287469003578709940408525678897029390067384620949203940979161018337778704792970329) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0fc351163ce4adb
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2260830905997363185438119125352946554958307651918859848712156978969493950566298384018537076004199746497868093966001743046427107286035264674601999058438530243495 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2260830905997363185438119125352946554958307651918859848712156978969493950566298384018537076004199746497868093966001743046427107286035264674601999058438530243495 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanH0) - ((q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanP6) / (13 : Rat))) = q11EdgeS002G004082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2260830906025495323367932176584152977822566826001504468988833701173825265224523287469003578709940408525678897029390067384620949203940979161018337778704792970329 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2260830906025495323367932176584152977822566826001504468988833701173825265224523287469003578709940408525678897029390067384620949203940979161018337778704792970329 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanH0) + ((q11EdgeS002G004082P01AtanDown * q11EdgeS002G004082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G004082P01AtanUp - q11EdgeS002G004082P01AtanDown)) = q11EdgeS002G004082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_462f397645f28198 : q11EdgeS002G004082P01AtanShifted.lo = N3.frac (2260830905997363185438119125352946554958307651918859848712156978969493950566298384018537076004199746497868093966001743046427107286035264674601999058438530243495) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_58c5bd9dd0dbc4ae : q11EdgeS002G004082P01AtanShifted.hi = N3.frac (2260830906025495323367932176584152977822566826001504468988833701173825265224523287469003578709940408525678897029390067384620949203940979161018337778704792970329) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P01AtanShifted_exact : atanS q11EdgeS002G004082P01AtanReduced = q11EdgeS002G004082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G004082P01AtanReduced q11EdgeS002G004082P01AtanRatio q11EdgeS002G004082P01AtanIndex q11EdgeS002G004082P01AtanSeries q11EdgeS002G004082P01AtanShifted
    q11EdgeS002G004082P01AtanIndex_exact q11EdgeS002G004082P01AtanRatio_exact q11EdgeS002G004082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P01AtanSeries.lo = N3.frac (2260830905997363185438119125352946554958307651918859848712156978969493950566298384018537076004199746497868093966001743046427107286035264674601999058438530243495) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d85d39e950a3334c
  have hBridge5 : q11EdgeS002G004082P01AtanSeries.hi = N3.frac (2260830906025495323367932176584152977822566826001504468988833701173825265224523287469003578709940408525678897029390067384620949203940979161018337778704792970329) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0fc351163ce4adb
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2260830905997363185438119125352946554958307651918859848712156978969493950566298384018537076004199746497868093966001743046427107286035264674601999058438530243495 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2260830905997363185438119125352946554958307651918859848712156978969493950566298384018537076004199746497868093966001743046427107286035264674601999058438530243495 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G004082P01AtanSeries.lo) = N3.frac (2260830905997363185438119125352946554958307651918859848712156978969493950566298384018537076004199746497868093966001743046427107286035264674601999058438530243495) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2260830906025495323367932176584152977822566826001504468988833701173825265224523287469003578709940408525678897029390067384620949203940979161018337778704792970329 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2260830906025495323367932176584152977822566826001504468988833701173825265224523287469003578709940408525678897029390067384620949203940979161018337778704792970329 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G004082P01AtanSeries.hi) = N3.frac (2260830906025495323367932176584152977822566826001504468988833701173825265224523287469003578709940408525678897029390067384620949203940979161018337778704792970329) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G004082P01AtanShifted.lo = N3.frac (2260830905997363185438119125352946554958307651918859848712156978969493950566298384018537076004199746497868093966001743046427107286035264674601999058438530243495) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_462f397645f28198
  have hBridge17 : q11EdgeS002G004082P01AtanShifted.hi = N3.frac (2260830906025495323367932176584152977822566826001504468988833701173825265224523287469003578709940408525678897029390067384620949203940979161018337778704792970329) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58c5bd9dd0dbc4ae
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (2260830905997363185438119125352946554958307651918859848712156978969493950566298384018537076004199746497868093966001743046427107286035264674601999058438530243495 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2260830905997363185438119125352946554958307651918859848712156978969493950566298384018537076004199746497868093966001743046427107286035264674601999058438530243495 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G004082P01AtanSeries.lo) = q11EdgeS002G004082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (2260830906025495323367932176584152977822566826001504468988833701173825265224523287469003578709940408525678897029390067384620949203940979161018337778704792970329 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2260830906025495323367932176584152977822566826001504468988833701173825265224523287469003578709940408525678897029390067384620949203940979161018337778704792970329 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G004082P01AtanSeries.hi) = q11EdgeS002G004082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G004082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f4a53381728175fd : q11EdgeS002G004082P01AtanPositive.lo = N3.frac (4416664958810700677329896824577429115955725389347215955327858427121382441035102095861667595073773741762095297047201113249204642339312277239435210402850293576247089995013186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9db54c4d7881678b : q11EdgeS002G004082P01AtanPositive.hi = N3.frac (4416664958813383567085567892438175316533455476134435508227469669296657186093286882344475984647234737480263665631851718885102278570851082448743588497999322434155596250371562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G004082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G004082P01AtanPositive_exact : atanP q11EdgeS002G004082P01AtanMagnitude = q11EdgeS002G004082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G004082P01AtanMagnitude q11EdgeS002G004082P01AtanReduced q11EdgeS002G004082P01AtanShifted q11EdgeS002G004082P01AtanPositive
    q11EdgeS002G004082P01AtanReduced_exact q11EdgeS002G004082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P01AtanMagnitude = N3.frac (28988396347081556849) (2123208995000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2123208995000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2123208994999999999 rfl
  have hInt7 : (1 : Int) * 2123208995000000000 < (28988396347081556849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26865187352081556848 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G004082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G004082P01AtanShifted.lo = N3.frac (2260830905997363185438119125352946554958307651918859848712156978969493950566298384018537076004199746497868093966001743046427107286035264674601999058438530243495) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_462f397645f28198
  have hBridge24 : q11EdgeS002G004082P01AtanShifted.hi = N3.frac (2260830906025495323367932176584152977822566826001504468988833701173825265224523287469003578709940408525678897029390067384620949203940979161018337778704792970329) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58c5bd9dd0dbc4ae
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2260830906025495323367932176584152977822566826001504468988833701173825265224523287469003578709940408525678897029390067384620949203940979161018337778704792970329 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4416664958810700677329896824577429115955725389347215955327858427121382441035102095861667595073773741762095297047201113249204642339312277239435210402850293576247089995013186807 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082P01AtanShifted.hi) = N3.frac (4416664958810700677329896824577429115955725389347215955327858427121382441035102095861667595073773741762095297047201113249204642339312277239435210402850293576247089995013186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2260830905997363185438119125352946554958307651918859848712156978969493950566298384018537076004199746497868093966001743046427107286035264674601999058438530243495 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4416664958813383567085567892438175316533455476134435508227469669296657186093286882344475984647234737480263665631851718885102278570851082448743588497999322434155596250371562249 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082P01AtanShifted.lo) = N3.frac (4416664958813383567085567892438175316533455476134435508227469669296657186093286882344475984647234737480263665631851718885102278570851082448743588497999322434155596250371562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G004082P01AtanPositive.lo = N3.frac (4416664958810700677329896824577429115955725389347215955327858427121382441035102095861667595073773741762095297047201113249204642339312277239435210402850293576247089995013186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4a53381728175fd
  have hBridge46 : q11EdgeS002G004082P01AtanPositive.hi = N3.frac (4416664958813383567085567892438175316533455476134435508227469669296657186093286882344475984647234737480263665631851718885102278570851082448743588497999322434155596250371562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9db54c4d7881678b
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4416664958810700677329896824577429115955725389347215955327858427121382441035102095861667595073773741762095297047201113249204642339312277239435210402850293576247089995013186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4416664958810700677329896824577429115955725389347215955327858427121382441035102095861667595073773741762095297047201113249204642339312277239435210402850293576247089995013186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G004082P01AtanShifted.hi) = q11EdgeS002G004082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4416664958813383567085567892438175316533455476134435508227469669296657186093286882344475984647234737480263665631851718885102278570851082448743588497999322434155596250371562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4416664958813383567085567892438175316533455476134435508227469669296657186093286882344475984647234737480263665631851718885102278570851082448743588497999322434155596250371562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G004082P01AtanShifted.lo) = q11EdgeS002G004082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G004082P01AtanValue_exact : atanI q11EdgeS002G004082P01AtanArgument = q11EdgeS002G004082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G004082P01AtanArgument q11EdgeS002G004082P01AtanMagnitude q11EdgeS002G004082P01AtanPositive q11EdgeS002G004082P01AtanValue
    q11EdgeS002G004082P01AtanMagnitude_exact q11EdgeS002G004082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P01AtanArgument = N3.frac (28988396347081556849) (2123208995000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2123208995000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2123208994999999999 rfl
  have hInt7 : (0 : Int) * 2123208995000000000 ≤ (28988396347081556849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28988396347081556849 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G004082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G004082P01AtanPositive.lo = N3.frac (4416664958810700677329896824577429115955725389347215955327858427121382441035102095861667595073773741762095297047201113249204642339312277239435210402850293576247089995013186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4a53381728175fd
  have hBridge10 : q11EdgeS002G004082P01AtanPositive.hi = N3.frac (4416664958813383567085567892438175316533455476134435508227469669296657186093286882344475984647234737480263665631851718885102278570851082448743588497999322434155596250371562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9db54c4d7881678b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1646720390827 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4416664958810700677329896824577429115955725389347215955327858427121382441035102095861667595073773741762095297047201113249204642339312277239435210402850293576247089995013186807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 376478338725864124627914107101434309681627065495554775535583099348536317382213053535423263873051093722593208787218617382590000481131566817160867306608932800112748749737951232 rfl
  have hInt13 : (4416664958810700677329896824577429115955725389347215955327858427121382441035102095861667595073773741762095297047201113249204642339312277239435210402850293576247089995013186807 : Int) * 1099511627776 < ((1646720390827 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2572519259927770086066968490770549766550345753784642293309914094169270619798758252958914762303355961454640604943300250589613825941056583784582803198659905599887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G004082P01AtanPositive.lo) = N3.frac (1646720390827) 1099511627776 := root129_rdn_cert (1646720390827 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1646720390829 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4416664958813383567085567892438175316533455476134435508227469669296657186093286882344475984647234737480263665631851718885102278570851082448743588497999322434155596250371562249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 377349222473680664730244600456849572035175007961855308415763944778895797712896006866330969825713118288888046006749341260332319055786602767188125665920018105878453218101428223 rfl
  have hInt17 : (4416664958813383567085567892438175316533455476134435508227469669296657186093286882344475984647234737480263665631851718885102278570851082448743588497999322434155596250371562249 : Int) * 1099511627776 ≤ (1646720390829 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2571648376179953545964637997415134504196797811318341760429733248738911139468075299628007056350693936888345767723769526711871507366401547834555544839348820294121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G004082P01AtanPositive.hi) = N3.frac (1646720390829) 1099511627776 := root129_rup_cert (1646720390829 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G004082P01AtanValue.lo = N3.frac (1646720390827) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G004082P01AtanValue.hi = N3.frac (1646720390829) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1646720390827 : Int) * 1099511627776 = (1646720390827 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G004082P01AtanPositive.lo) = q11EdgeS002G004082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1646720390829 : Int) * 1099511627776 = (1646720390829 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G004082P01AtanPositive.hi) = q11EdgeS002G004082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G004082P01 : EV := ⟨⟨((-204620718599 : Rat) / 549755813888), ((-409241437195 : Rat) / 1099511627776)⟩, ⟨((1552746477579 : Rat) / 2199023255552), ((1552746477581 : Rat) / 2199023255552)⟩, ⟨((1646720390827 : Rat) / 1099511627776), ((1646720390829 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G004082P01AtU_exact : edge q11EdgeS002G004082P01U q11EdgeS002G004082Y = q11EdgeS002G004082P01 := by
  refine q11Edge082_exact q11EdgeS002G004082P01U q11EdgeS002G004082Y q11EdgeS002G004082P01LogArgument q11EdgeS002G004082P01AtanArgument q11EdgeS002G004082P01LogValue q11EdgeS002G004082P01AtanValue q11EdgeS002G004082P01
    q11EdgeS002G004082P01LogArgument_exact q11EdgeS002G004082P01AtanArgument_exact q11EdgeS002G004082P01LogValue_exact q11EdgeS002G004082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G004082P01U = N3.frac (202918774429570897943) (100421221573551222500) := rfl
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
  have hInt17 : 0 < (100421221573551222500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100421221573551222499 rfl
  have hInt18 : (0 : Int) * 100421221573551222500 ≤ (202918774429570897943 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202918774429570897943 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G004082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40168488629420489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40168488629420488 rfl
  have hInt22 : (0 : Int) * 40168488629420489 ≤ (5944985186000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5944985186000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G004082P01LogValue.lo = N3.frac (1552746477579) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G004082P01LogValue.hi = N3.frac (1552746477581) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1552746477579 : Int) * (2199023255552 : Int) = (1552746477579 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P01LogValue.lo) = N3.frac (1552746477579) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1552746477581 : Int) * (2199023255552 : Int) = (1552746477581 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P01LogValue.hi) = N3.frac (1552746477581) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G004082P01AtanValue.lo = N3.frac (1646720390827) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G004082P01AtanValue.hi = N3.frac (1646720390829) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1552746477579 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-646276777973 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P01LogValue.lo) - (1 : Rat)) = N3.frac (-646276777973) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (100421221573551222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220828601591179345519779512320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (202918774429570897943 : Int) * (-646276777973 : Int) * (220828601591179345519779512320000 : Int) = (-131141691728573060935570453409539 : Int) * 100421221573551222500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P01LogValue.lo) - (1 : Rat))) = N3.frac (-131141691728573060935570453409539) (220828601591179345519779512320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5944985186000000 : Int) * (1646720390827 : Int) * (345044689986217727374655488 : Int) = (76482252569926916318921875 : Int) * 40168488629420489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G004082Y * q11EdgeS002G004082P01AtanValue.lo) = N3.frac (76482252569926916318921875) (345044689986217727374655488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220828601591179345519779512320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (16986815507013795809213808640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-131141691728573060935570453409539 : Int) * 345044689986217727374655488 + (76482252569926916318921875 : Int) * 220828601591179345519779512320000) * (16986815507013795809213808640000 : Int) = (-6322542314139987268573881031503 : Int) * 220828601591179345519779512320000 * 345044689986217727374655488 := rfl
  have hBridge57 : ((q11EdgeS002G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P01AtanValue.lo)) = N3.frac (-6322542314139987268573881031503) (16986815507013795809213808640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1552746477581 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-646276777971 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P01LogValue.hi) - (1 : Rat)) = N3.frac (-646276777971) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (100421221573551222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (220828601591179345519779512320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (202918774429570897943 : Int) * (-646276777971 : Int) * (220828601591179345519779512320000 : Int) = (-131141691728167223386711311613653 : Int) * 100421221573551222500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P01LogValue.hi) - (1 : Rat))) = N3.frac (-131141691728167223386711311613653) (220828601591179345519779512320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40168488629420489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5944985186000000 : Int) * (1646720390829 : Int) * (345044689986217727374655488 : Int) = (76482252570019806712453125 : Int) * 40168488629420489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G004082Y * q11EdgeS002G004082P01AtanValue.hi) = N3.frac (76482252570019806712453125) (345044689986217727374655488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (220828601591179345519779512320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (345044689986217727374655488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (16986815507013795809213808640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-131141691728167223386711311613653 : Int) * 345044689986217727374655488 + (76482252570019806712453125 : Int) * 220828601591179345519779512320000) * (16986815507013795809213808640000 : Int) = (-6322542314104195930057023970281 : Int) * 220828601591179345519779512320000 * 345044689986217727374655488 := rfl
  have hBridge77 : ((q11EdgeS002G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P01AtanValue.hi)) = N3.frac (-6322542314104195930057023970281) (16986815507013795809213808640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (16986815507013795809213808640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-409241437198 : Int) * 16986815507013795809213808640000 ≤ (-6322542314139987268573881031503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4903502974384435235316324892672 rfl
  have hInt80 : (-6322542314139987268573881031503 : Int) * 1099511627776 < ((-409241437198 : Int)+1) * 16986815507013795809213808640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12083312532629360573897483747327 rfl
  have hBridge81 : (rdn ((q11EdgeS002G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P01AtanValue.lo))) = N3.frac (-409241437198) 1099511627776 := root129_rdn_cert (-409241437198 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (16986815507013795809213808640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-409241437195 : Int)-1) * 16986815507013795809213808640000 < (-6322542314104195930057023970281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10282864833308196616609615314943 rfl
  have hInt84 : (-6322542314104195930057023970281 : Int) * 1099511627776 ≤ (-409241437195 : Int) * 16986815507013795809213808640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6703950673705599192604193325056 rfl
  have hBridge85 : (rup ((q11EdgeS002G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P01AtanValue.hi))) = N3.frac (-409241437195) 1099511627776 := root129_rup_cert (-409241437195 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G004082P01.g.lo = N3.frac (-204620718599) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-409241437198 : Int) * 549755813888 = (-204620718599 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P01AtanValue.lo))) = q11EdgeS002G004082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G004082P01.g.hi = N3.frac (-409241437195) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-409241437195 : Int) * 1099511627776 = (-409241437195 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G004082Y * q11EdgeS002G004082P01AtanValue.hi))) = q11EdgeS002G004082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G004082P01.l.lo = N3.frac (1552746477579) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1552746477579 : Int) * 2199023255552 = (1552746477579 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P01LogValue.lo) = q11EdgeS002G004082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G004082P01.l.hi = N3.frac (1552746477581) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1552746477581 : Int) * 2199023255552 = (1552746477581 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G004082P01LogValue.hi) = q11EdgeS002G004082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G004082P01.a.lo = N3.frac (1646720390827) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1646720390827 : Int) * 1099511627776 = (1646720390827 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G004082P01AtanValue.lo = q11EdgeS002G004082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G004082P01.a.hi = N3.frac (1646720390829) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1646720390829 : Int) * 1099511627776 = (1646720390829 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G004082P01AtanValue.hi = q11EdgeS002G004082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G004082P01_exact : edge (q11EdgeS002G004082X - pinnedEdge 1) q11EdgeS002G004082Y = q11EdgeS002G004082P01 := by
  rw [q11EdgeS002G004082P01U_exact]
  exact q11EdgeS002G004082P01AtU_exact

end Li2Lean.P0.Q11Data
end
