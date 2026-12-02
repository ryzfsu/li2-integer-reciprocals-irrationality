/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G021.Coordinates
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
def q11EdgeS002G021082F01U : Rat := ((19573068472609024461421 : Rat) / 5030425598317546645000)
def q11EdgeS002G021082F01LogArgument : Rat := ((383902783834126601558625721632033139117339241 : Rat) / 25305181700208447147234873291750756025000000)
def q11EdgeS002G021082F01AtanArgument : Rat := ((19573068472609024461421 : Rat) / 893182176650000000000)
theorem q11EdgeS002G021082F01U_exact : q11EdgeS002G021082X + frequencyEdge 1 = q11EdgeS002G021082F01U := by
  have hBridge1 : q11EdgeS002G021082X = N3.frac (12027430075132704493921) (5030425598317546645000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027430075132704493921 : Int) * 2 + (3 : Int) * 5030425598317546645000) * (5030425598317546645000 : Int) = (19573068472609024461421 : Int) * 5030425598317546645000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G021082X + frequencyEdge 1) = N3.frac (19573068472609024461421) (5030425598317546645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G021082F01U = N3.frac (19573068472609024461421) (5030425598317546645000) := rfl
  have hInt9 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19573068472609024461421 : Int) * 5030425598317546645000 = (19573068472609024461421 : Int) * 5030425598317546645000 := rfl
  have hBridge12 : (q11EdgeS002G021082X + frequencyEdge 1) = q11EdgeS002G021082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G021082F01LogArgument_exact : q11EdgeS002G021082F01U ^ 2 + q11EdgeS002G021082Y ^ 2 = q11EdgeS002G021082F01LogArgument := by
  have hBridge1 : q11EdgeS002G021082F01U = N3.frac (19573068472609024461421) (5030425598317546645000) := rfl
  have hInt2 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19573068472609024461421 : Int) * (19573068472609024461421 : Int) * (25305181700208447147234873291750756025000000 : Int) = (383105009433441369753403221632033139117339241 : Int) * 5030425598317546645000 * 5030425598317546645000 := rfl
  have hBridge6 : (q11EdgeS002G021082F01U * q11EdgeS002G021082F01U) = N3.frac (383105009433441369753403221632033139117339241) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F01U ^ 2) = (q11EdgeS002G021082F01U * q11EdgeS002G021082F01U) := pow_two q11EdgeS002G021082F01U
  have hBridge8 : (q11EdgeS002G021082F01U ^ 2) = N3.frac (383105009433441369753403221632033139117339241) (25305181700208447147234873291750756025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
  have hInt10 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012207268008337885889394931670030241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (178636435330000000 : Int) * (178636435330000000 : Int) * (1012207268008337885889394931670030241 : Int) = (31910976027409272208900000000000000 : Int) * 1006085119663509329 * 1006085119663509329 := rfl
  have hBridge14 : (q11EdgeS002G021082Y * q11EdgeS002G021082Y) = N3.frac (31910976027409272208900000000000000) (1012207268008337885889394931670030241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G021082Y ^ 2) = (q11EdgeS002G021082Y * q11EdgeS002G021082Y) := pow_two q11EdgeS002G021082Y
  have hBridge16 : (q11EdgeS002G021082Y ^ 2) = N3.frac (31910976027409272208900000000000000) (1012207268008337885889394931670030241) := hBridge15.trans hBridge14
  have hInt17 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012207268008337885889394931670030241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((383105009433441369753403221632033139117339241 : Int) * 1012207268008337885889394931670030241 + (31910976027409272208900000000000000 : Int) * 25305181700208447147234873291750756025000000) * (25305181700208447147234873291750756025000000 : Int) = (383902783834126601558625721632033139117339241 : Int) * 25305181700208447147234873291750756025000000 * 1012207268008337885889394931670030241 := rfl
  have hBridge21 : ((q11EdgeS002G021082F01U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = N3.frac (383902783834126601558625721632033139117339241) (25305181700208447147234873291750756025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G021082F01LogArgument = N3.frac (383902783834126601558625721632033139117339241) (25305181700208447147234873291750756025000000) := rfl
  have hInt23 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (383902783834126601558625721632033139117339241 : Int) * 25305181700208447147234873291750756025000000 = (383902783834126601558625721632033139117339241 : Int) * 25305181700208447147234873291750756025000000 := rfl
  have hBridge26 : ((q11EdgeS002G021082F01U ^ 2) + (q11EdgeS002G021082Y ^ 2)) = q11EdgeS002G021082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G021082F01AtanArgument_exact : q11EdgeS002G021082F01U / q11EdgeS002G021082Y = q11EdgeS002G021082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G021082F01U = N3.frac (19573068472609024461421) (5030425598317546645000) := rfl
  have hBridge2 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
  have hInt3 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (178636435330000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19573068472609024461421 : Int) * 1006085119663509329 * (893182176650000000000 : Int) = (19573068472609024461421 : Int) * 5030425598317546645000 * (178636435330000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G021082F01U / q11EdgeS002G021082Y) = N3.frac (19573068472609024461421) (893182176650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G021082F01AtanArgument = N3.frac (19573068472609024461421) (893182176650000000000) := rfl
  have hInt10 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19573068472609024461421 : Int) * 893182176650000000000 = (19573068472609024461421 : Int) * 893182176650000000000 := rfl
  have hBridge13 : (q11EdgeS002G021082F01U / q11EdgeS002G021082Y) = q11EdgeS002G021082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G021082F01LogK : Int := 4
def q11EdgeS002G021082F01LogDown : Rat := ((521268701705 : Rat) / 549755813888)
def q11EdgeS002G021082F01LogUp : Rat := ((1042537403411 : Rat) / 1099511627776)
def q11EdgeS002G021082F01LogY : Rat := ((-28487112183 : Rat) / 1071024515593)
theorem q11EdgeS002G021082F01LogK_exact : logRed q11EdgeS002G021082F01LogArgument = q11EdgeS002G021082F01LogK := by
  have hBridge1 : q11EdgeS002G021082F01LogArgument = N3.frac (383902783834126601558625721632033139117339241) (25305181700208447147234873291750756025000000) := rfl
  have hInt2 : (25305181700208447147234873291750756025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10290313372575426095513653798007390501225639 : Int) * 383902783834126601558625721632033139117339241 + (156113478933237798825589587328839633916133402 : Int) * 25305181700208447147234873291750756025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G021082F01LogArgument.num = (383902783834126601558625721632033139117339241 : Int) ∧ q11EdgeS002G021082F01LogArgument.den = (25305181700208447147234873291750756025000000 : Nat) := N3.canonical hInt2 (-10290313372575426095513653798007390501225639) (156113478933237798825589587328839633916133402) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 383902783834126601558625721632033139117339241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (383902783834126601558625721632033139117339241 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 383902783834126601558625721632033139117339241 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25305181700208447147234873291750756025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25305181700208447147234873291750756025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25305181700208447147234873291750756025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (404882907203335154355757972668012096400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (383902783834126601558625721632033139117339241 : Int) * 1 * (404882907203335154355757972668012096400000000 : Int) = (383902783834126601558625721632033139117339241 : Int) * 25305181700208447147234873291750756025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G021082F01LogArgument / pow2z (4 : Int)) = N3.frac (383902783834126601558625721632033139117339241) (404882907203335154355757972668012096400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (404882907203335154355757972668012096400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404882907203335154355757972668012096399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (383902783834126601558625721632033139117339241 : Int) * 3 ≤ (4 : Int) * 404882907203335154355757972668012096400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 467823277310960812747154725775948968247982277 rfl
  have hBridge42 : (q11EdgeS002G021082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (404882907203335154355757972668012096400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404882907203335154355757972668012096399999999 rfl
  have hInt45 : (2 : Int) * 404882907203335154355757972668012096400000000 ≤ (383902783834126601558625721632033139117339241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 341942537095709495964361219560075224552017723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G021082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G021082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G021082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 383902783834126601558625721632033139117339241 : Int) - (Nat.log2 25305181700208447147234873291750756025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G021082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G021082F01LogDown_exact : rdn (q11EdgeS002G021082F01LogArgument / pow2z q11EdgeS002G021082F01LogK) = q11EdgeS002G021082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G021082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G021082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F01LogArgument = N3.frac (383902783834126601558625721632033139117339241) (25305181700208447147234873291750756025000000) := rfl
  have hInt10 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (404882907203335154355757972668012096400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (383902783834126601558625721632033139117339241 : Int) * 1 * (404882907203335154355757972668012096400000000 : Int) = (383902783834126601558625721632033139117339241 : Int) * 25305181700208447147234873291750756025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F01LogArgument / pow2z q11EdgeS002G021082F01LogK) = N3.frac (383902783834126601558625721632033139117339241) (404882907203335154355757972668012096400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (404882907203335154355757972668012096400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1042537403410 : Int) * 404882907203335154355757972668012096400000000 ≤ (383902783834126601558625721632033139117339241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 341381344964077677464331147954120013910358016 rfl
  have hInt18 : (383902783834126601558625721632033139117339241 : Int) * 1099511627776 < ((1042537403410 : Int)+1) * 404882907203335154355757972668012096400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63501562239257476891426824713892082489641983 rfl
  have hBridge19 : (rdn (q11EdgeS002G021082F01LogArgument / pow2z q11EdgeS002G021082F01LogK)) = N3.frac (1042537403410) 1099511627776 := root129_rdn_cert (1042537403410 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082F01LogDown = N3.frac (521268701705) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1042537403410 : Int) * 549755813888 = (521268701705 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G021082F01LogArgument / pow2z q11EdgeS002G021082F01LogK)) = q11EdgeS002G021082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082F01LogUp_exact : rup (q11EdgeS002G021082F01LogArgument / pow2z q11EdgeS002G021082F01LogK) = q11EdgeS002G021082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G021082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G021082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G021082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F01LogArgument = N3.frac (383902783834126601558625721632033139117339241) (25305181700208447147234873291750756025000000) := rfl
  have hInt10 : (25305181700208447147234873291750756025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (404882907203335154355757972668012096400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (383902783834126601558625721632033139117339241 : Int) * 1 * (404882907203335154355757972668012096400000000 : Int) = (383902783834126601558625721632033139117339241 : Int) * 25305181700208447147234873291750756025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F01LogArgument / pow2z q11EdgeS002G021082F01LogK) = N3.frac (383902783834126601558625721632033139117339241) (404882907203335154355757972668012096400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (404882907203335154355757972668012096400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1042537403411 : Int)-1) * 404882907203335154355757972668012096400000000 < (383902783834126601558625721632033139117339241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341381344964077677464331147954120013910358015 rfl
  have hInt18 : (383902783834126601558625721632033139117339241 : Int) * 1099511627776 ≤ (1042537403411 : Int) * 404882907203335154355757972668012096400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63501562239257476891426824713892082489641984 rfl
  have hBridge19 : (rup (q11EdgeS002G021082F01LogArgument / pow2z q11EdgeS002G021082F01LogK)) = N3.frac (1042537403411) 1099511627776 := root129_rup_cert (1042537403411 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G021082F01LogUp = N3.frac (1042537403411) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1042537403411 : Int) * 1099511627776 = (1042537403411 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G021082F01LogArgument / pow2z q11EdgeS002G021082F01LogK)) = q11EdgeS002G021082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G021082F01LogY_exact : logCoordinate q11EdgeS002G021082F01LogDown = q11EdgeS002G021082F01LogY := by
  have hBridge1 : q11EdgeS002G021082F01LogDown = N3.frac (521268701705) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((521268701705 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-28487112183 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G021082F01LogDown - (1 : Rat)) = N3.frac (-28487112183) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((521268701705 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1071024515593 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G021082F01LogDown + (1 : Rat)) = N3.frac (1071024515593) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-28487112183 : Int) * 549755813888 * (1071024515593 : Int) = (-28487112183 : Int) * 549755813888 * (1071024515593 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G021082F01LogDown - (1 : Rat)) / (q11EdgeS002G021082F01LogDown + (1 : Rat))) = N3.frac (-28487112183) (1071024515593) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G021082F01LogDown = ((q11EdgeS002G021082F01LogDown - (1 : Rat)) / (q11EdgeS002G021082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G021082F01LogDown = N3.frac (-28487112183) (1071024515593) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G021082F01LogY = N3.frac (-28487112183) (1071024515593) := rfl
  have hInt23 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-28487112183 : Int) * 1071024515593 = (-28487112183 : Int) * 1071024515593 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G021082F01LogDown = q11EdgeS002G021082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G021082F01LogH0 : Rat := ((764816579955608603700935702288398340900329431419297426898341197486841996922035712209142052626113976609428599095160135654348 : Rat) / 764636188475677304139388238996895738713370720038788177056739287373019962598939573356605604125741676317393469226889053550865)
def q11EdgeS002G021082F01LogH1 : Rat := ((666868839141635383708600349368053360888232862138555119095552943789172283947641504904538151395548641 : Rat) / 1999757246839727885695560186464215763343506479029218214707151044523118160534950144620738386473753155)
def q11EdgeS002G021082F01LogH2 : Rat := ((116280454674068008383780098968736781577470057117838434549083151541204393568 : Rat) / 581108463600793490981998588895432501411966935204131519303765523729627242865)
def q11EdgeS002G021082F01LogH3 : Rat := ((14482027644956695505424731800236402241553918525591 : Rat) / 101318411622850018962965491212729847559848761818477)
def q11EdgeS002G021082F01LogH4 : Rat := ((12625332283058164744787540 : Rat) / 113562257787120809714023251)
def q11EdgeS002G021082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082F01LogP1 : Rat := ((811515560526827025489 : Rat) / 1147093513001220300141649)
def q11EdgeS002G021082F01LogP2 : Rat := ((658557504977170257503226932465587455689121 : Rat) / 1315823527569480765752798587178309708569464439201)
def q11EdgeS002G021082F01LogP3 : Rat := ((534429662790697000193655325519638613482331538356451207127005169 : Rat) / 1509372632729333742810385945182941562109005026504237712477313048648382449)
def q11EdgeS002G021082F01LogP4 : Rat := ((433697987361755628483586513329150512531353072450121877373210292108613210628997752641 : Rat) / 1731391555705392108827324836765554773457581367124864255157706532054647758038917874130509425518401)
def q11EdgeS002G021082F01LogP5 : Rat := ((351952665313231862074369292523664688976961021459153786396110901170337621373450570945687718713123824066449 : Rat) / 1986068022014746244517891529862066853800962909191657602744777369800051850906336554173001569157770587837385634355555983249)
def q11EdgeS002G021082F01LogP6 : Rat := ((285615064470578105741020046439166247013327944662951903479381407583425969379279927199355973764088586057738984586708278952718561 : Rat) / 2278205744432280206516174330434974646591009443782483732637804290423560144833863804815091726845788495227356486766615211579446486424188904171237601)
theorem q11EdgeS002G021082F01LogH6_exact : hsum (q11EdgeS002G021082F01LogY ^ 2) 6 0 = q11EdgeS002G021082F01LogH6 := by
  have hBridge1 : q11EdgeS002G021082F01LogY = N3.frac (-28487112183) (1071024515593) := rfl
  have hInt2 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28487112183 : Int) * (-28487112183 : Int) * (1147093513001220300141649 : Int) = (811515560526827025489 : Int) * 1071024515593 * 1071024515593 := rfl
  have hBridge6 : (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogY) = N3.frac (811515560526827025489) (1147093513001220300141649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F01LogY ^ 2) = (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogY) := pow_two q11EdgeS002G021082F01LogY
  have hBridge8 : (q11EdgeS002G021082F01LogY ^ 2) = N3.frac (811515560526827025489) (1147093513001220300141649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G021082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G021082F01LogH5_exact : hsum (q11EdgeS002G021082F01LogY ^ 2) 5 1 = q11EdgeS002G021082F01LogH5 := by
  have hBridge1 : q11EdgeS002G021082F01LogY = N3.frac (-28487112183) (1071024515593) := rfl
  have hInt2 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28487112183 : Int) * (-28487112183 : Int) * (1147093513001220300141649 : Int) = (811515560526827025489 : Int) * 1071024515593 * 1071024515593 := rfl
  have hBridge6 : (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogY) = N3.frac (811515560526827025489) (1147093513001220300141649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F01LogY ^ 2) = (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogY) := pow_two q11EdgeS002G021082F01LogY
  have hBridge8 : (q11EdgeS002G021082F01LogY ^ 2) = N3.frac (811515560526827025489) (1147093513001220300141649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (811515560526827025489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1147093513001220300141649 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G021082F01LogY ^ 2) * q11EdgeS002G021082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082F01LogY ^ 2) * q11EdgeS002G021082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G021082F01LogY ^ 2) * q11EdgeS002G021082F01LogH6)) = q11EdgeS002G021082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F01LogY ^ 2) 5 0 q11EdgeS002G021082F01LogH6 q11EdgeS002G021082F01LogH5 q11EdgeS002G021082F01LogH6_exact hBridge32
theorem q11EdgeS002G021082F01LogH4_exact : hsum (q11EdgeS002G021082F01LogY ^ 2) 4 2 = q11EdgeS002G021082F01LogH4 := by
  have hBridge1 : q11EdgeS002G021082F01LogY = N3.frac (-28487112183) (1071024515593) := rfl
  have hInt2 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28487112183 : Int) * (-28487112183 : Int) * (1147093513001220300141649 : Int) = (811515560526827025489 : Int) * 1071024515593 * 1071024515593 := rfl
  have hBridge6 : (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogY) = N3.frac (811515560526827025489) (1147093513001220300141649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F01LogY ^ 2) = (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogY) := pow_two q11EdgeS002G021082F01LogY
  have hBridge8 : (q11EdgeS002G021082F01LogY ^ 2) = N3.frac (811515560526827025489) (1147093513001220300141649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F01LogH4 = N3.frac (12625332283058164744787540) (113562257787120809714023251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12618028643013423301558139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (811515560526827025489 : Int) * (1 : Int) * (12618028643013423301558139 : Int) = (811515560526827025489 : Int) * 1147093513001220300141649 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G021082F01LogY ^ 2) * q11EdgeS002G021082F01LogH5) = N3.frac (811515560526827025489) (12618028643013423301558139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12618028643013423301558139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113562257787120809714023251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12618028643013423301558139 + (811515560526827025489 : Int) * 9) * (113562257787120809714023251 : Int) = (12625332283058164744787540 : Int) * 9 * 12618028643013423301558139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082F01LogY ^ 2) * q11EdgeS002G021082F01LogH5)) = N3.frac (12625332283058164744787540) (113562257787120809714023251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113562257787120809714023251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113562257787120809714023251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12625332283058164744787540 : Int) * 113562257787120809714023251 = (12625332283058164744787540 : Int) * 113562257787120809714023251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G021082F01LogY ^ 2) * q11EdgeS002G021082F01LogH5)) = q11EdgeS002G021082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F01LogY ^ 2) 4 1 q11EdgeS002G021082F01LogH5 q11EdgeS002G021082F01LogH4 q11EdgeS002G021082F01LogH5_exact hBridge32
theorem q11EdgeS002G021082F01LogH3_exact : hsum (q11EdgeS002G021082F01LogY ^ 2) 3 3 = q11EdgeS002G021082F01LogH3 := by
  have hBridge1 : q11EdgeS002G021082F01LogY = N3.frac (-28487112183) (1071024515593) := rfl
  have hInt2 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28487112183 : Int) * (-28487112183 : Int) * (1147093513001220300141649 : Int) = (811515560526827025489 : Int) * 1071024515593 * 1071024515593 := rfl
  have hBridge6 : (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogY) = N3.frac (811515560526827025489) (1147093513001220300141649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F01LogY ^ 2) = (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogY) := pow_two q11EdgeS002G021082F01LogY
  have hBridge8 : (q11EdgeS002G021082F01LogY ^ 2) = N3.frac (811515560526827025489) (1147093513001220300141649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F01LogH3 = N3.frac (14482027644956695505424731800236402241553918525591) (101318411622850018962965491212729847559848761818477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F01LogH4 = N3.frac (12625332283058164744787540) (113562257787120809714023251) := rfl
  have hInt19 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113562257787120809714023251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14474058803264288423280784458961406794264108831211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (811515560526827025489 : Int) * (12625332283058164744787540 : Int) * (14474058803264288423280784458961406794264108831211 : Int) = (1138405956058154591992477324999349612829956340 : Int) * 1147093513001220300141649 * 113562257787120809714023251 := rfl
  have hBridge23 : ((q11EdgeS002G021082F01LogY ^ 2) * q11EdgeS002G021082F01LogH4) = N3.frac (1138405956058154591992477324999349612829956340) (14474058803264288423280784458961406794264108831211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14474058803264288423280784458961406794264108831211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (101318411622850018962965491212729847559848761818477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14474058803264288423280784458961406794264108831211 + (1138405956058154591992477324999349612829956340 : Int) * 7) * (101318411622850018962965491212729847559848761818477 : Int) = (14482027644956695505424731800236402241553918525591 : Int) * 7 * 14474058803264288423280784458961406794264108831211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082F01LogY ^ 2) * q11EdgeS002G021082F01LogH4)) = N3.frac (14482027644956695505424731800236402241553918525591) (101318411622850018962965491212729847559848761818477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (101318411622850018962965491212729847559848761818477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (101318411622850018962965491212729847559848761818477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14482027644956695505424731800236402241553918525591 : Int) * 101318411622850018962965491212729847559848761818477 = (14482027644956695505424731800236402241553918525591 : Int) * 101318411622850018962965491212729847559848761818477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G021082F01LogY ^ 2) * q11EdgeS002G021082F01LogH4)) = q11EdgeS002G021082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F01LogY ^ 2) 3 2 q11EdgeS002G021082F01LogH4 q11EdgeS002G021082F01LogH3 q11EdgeS002G021082F01LogH4_exact hBridge32
theorem q11EdgeS002G021082F01LogH2_exact : hsum (q11EdgeS002G021082F01LogY ^ 2) 2 4 = q11EdgeS002G021082F01LogH2 := by
  have hBridge1 : q11EdgeS002G021082F01LogY = N3.frac (-28487112183) (1071024515593) := rfl
  have hInt2 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28487112183 : Int) * (-28487112183 : Int) * (1147093513001220300141649 : Int) = (811515560526827025489 : Int) * 1071024515593 * 1071024515593 := rfl
  have hBridge6 : (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogY) = N3.frac (811515560526827025489) (1147093513001220300141649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F01LogY ^ 2) = (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogY) := pow_two q11EdgeS002G021082F01LogY
  have hBridge8 : (q11EdgeS002G021082F01LogY ^ 2) = N3.frac (811515560526827025489) (1147093513001220300141649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F01LogH2 = N3.frac (116280454674068008383780098968736781577470057117838434549083151541204393568) (581108463600793490981998588895432501411966935204131519303765523729627242865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F01LogH3 = N3.frac (14482027644956695505424731800236402241553918525591) (101318411622850018962965491212729847559848761818477) := rfl
  have hInt19 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101318411622850018962965491212729847559848761818477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116221692720158698196399717779086500282393387040826303860753104745925448573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (811515560526827025489 : Int) * (14482027644956695505424731800236402241553918525591 : Int) * (116221692720158698196399717779086500282393387040826303860753104745925448573 : Int) = (11752390781862037476076237930056259015334015402426137666009359055788999 : Int) * 1147093513001220300141649 * 101318411622850018962965491212729847559848761818477 := rfl
  have hBridge23 : ((q11EdgeS002G021082F01LogY ^ 2) * q11EdgeS002G021082F01LogH3) = N3.frac (11752390781862037476076237930056259015334015402426137666009359055788999) (116221692720158698196399717779086500282393387040826303860753104745925448573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116221692720158698196399717779086500282393387040826303860753104745925448573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (581108463600793490981998588895432501411966935204131519303765523729627242865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 116221692720158698196399717779086500282393387040826303860753104745925448573 + (11752390781862037476076237930056259015334015402426137666009359055788999 : Int) * 5) * (581108463600793490981998588895432501411966935204131519303765523729627242865 : Int) = (116280454674068008383780098968736781577470057117838434549083151541204393568 : Int) * 5 * 116221692720158698196399717779086500282393387040826303860753104745925448573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082F01LogY ^ 2) * q11EdgeS002G021082F01LogH3)) = N3.frac (116280454674068008383780098968736781577470057117838434549083151541204393568) (581108463600793490981998588895432501411966935204131519303765523729627242865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (581108463600793490981998588895432501411966935204131519303765523729627242865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (581108463600793490981998588895432501411966935204131519303765523729627242865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (116280454674068008383780098968736781577470057117838434549083151541204393568 : Int) * 581108463600793490981998588895432501411966935204131519303765523729627242865 = (116280454674068008383780098968736781577470057117838434549083151541204393568 : Int) * 581108463600793490981998588895432501411966935204131519303765523729627242865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G021082F01LogY ^ 2) * q11EdgeS002G021082F01LogH3)) = q11EdgeS002G021082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F01LogY ^ 2) 2 3 q11EdgeS002G021082F01LogH3 q11EdgeS002G021082F01LogH2 q11EdgeS002G021082F01LogH3_exact hBridge32
theorem q11EdgeS002G021082F01LogH1_exact : hsum (q11EdgeS002G021082F01LogY ^ 2) 1 5 = q11EdgeS002G021082F01LogH1 := by
  have hBridge1 : q11EdgeS002G021082F01LogY = N3.frac (-28487112183) (1071024515593) := rfl
  have hInt2 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28487112183 : Int) * (-28487112183 : Int) * (1147093513001220300141649 : Int) = (811515560526827025489 : Int) * 1071024515593 * 1071024515593 := rfl
  have hBridge6 : (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogY) = N3.frac (811515560526827025489) (1147093513001220300141649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F01LogY ^ 2) = (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogY) := pow_two q11EdgeS002G021082F01LogY
  have hBridge8 : (q11EdgeS002G021082F01LogY ^ 2) = N3.frac (811515560526827025489) (1147093513001220300141649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F01LogH1 = N3.frac (666868839141635383708600349368053360888232862138555119095552943789172283947641504904538151395548641) (1999757246839727885695560186464215763343506479029218214707151044523118160534950144620738386473753155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F01LogH2 = N3.frac (116280454674068008383780098968736781577470057117838434549083151541204393568) (581108463600793490981998588895432501411966935204131519303765523729627242865) := rfl
  have hInt19 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (581108463600793490981998588895432501411966935204131519303765523729627242865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (666585748946575961898520062154738587781168826343072738235717014841039386844983381540246128824584385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (811515560526827025489 : Int) * (116280454674068008383780098968736781577470057117838434549083151541204393568 : Int) * (666585748946575961898520062154738587781168826343072738235717014841039386844983381540246128824584385 : Int) = (94363398353140603360095737771591035688011931827460286611976316044299034219374454764007523654752 : Int) * 1147093513001220300141649 * 581108463600793490981998588895432501411966935204131519303765523729627242865 := rfl
  have hBridge23 : ((q11EdgeS002G021082F01LogY ^ 2) * q11EdgeS002G021082F01LogH2) = N3.frac (94363398353140603360095737771591035688011931827460286611976316044299034219374454764007523654752) (666585748946575961898520062154738587781168826343072738235717014841039386844983381540246128824584385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (666585748946575961898520062154738587781168826343072738235717014841039386844983381540246128824584385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1999757246839727885695560186464215763343506479029218214707151044523118160534950144620738386473753155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 666585748946575961898520062154738587781168826343072738235717014841039386844983381540246128824584385 + (94363398353140603360095737771591035688011931827460286611976316044299034219374454764007523654752 : Int) * 3) * (1999757246839727885695560186464215763343506479029218214707151044523118160534950144620738386473753155 : Int) = (666868839141635383708600349368053360888232862138555119095552943789172283947641504904538151395548641 : Int) * 3 * 666585748946575961898520062154738587781168826343072738235717014841039386844983381540246128824584385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082F01LogY ^ 2) * q11EdgeS002G021082F01LogH2)) = N3.frac (666868839141635383708600349368053360888232862138555119095552943789172283947641504904538151395548641) (1999757246839727885695560186464215763343506479029218214707151044523118160534950144620738386473753155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1999757246839727885695560186464215763343506479029218214707151044523118160534950144620738386473753155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1999757246839727885695560186464215763343506479029218214707151044523118160534950144620738386473753155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (666868839141635383708600349368053360888232862138555119095552943789172283947641504904538151395548641 : Int) * 1999757246839727885695560186464215763343506479029218214707151044523118160534950144620738386473753155 = (666868839141635383708600349368053360888232862138555119095552943789172283947641504904538151395548641 : Int) * 1999757246839727885695560186464215763343506479029218214707151044523118160534950144620738386473753155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G021082F01LogY ^ 2) * q11EdgeS002G021082F01LogH2)) = q11EdgeS002G021082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F01LogY ^ 2) 1 4 q11EdgeS002G021082F01LogH2 q11EdgeS002G021082F01LogH1 q11EdgeS002G021082F01LogH2_exact hBridge32
theorem q11EdgeS002G021082F01LogH0_exact : hsum (q11EdgeS002G021082F01LogY ^ 2) 0 6 = q11EdgeS002G021082F01LogH0 := by
  have hBridge1 : q11EdgeS002G021082F01LogY = N3.frac (-28487112183) (1071024515593) := rfl
  have hInt2 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28487112183 : Int) * (-28487112183 : Int) * (1147093513001220300141649 : Int) = (811515560526827025489 : Int) * 1071024515593 * 1071024515593 := rfl
  have hBridge6 : (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogY) = N3.frac (811515560526827025489) (1147093513001220300141649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F01LogY ^ 2) = (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogY) := pow_two q11EdgeS002G021082F01LogY
  have hBridge8 : (q11EdgeS002G021082F01LogY ^ 2) = N3.frac (811515560526827025489) (1147093513001220300141649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G021082F01LogH0 = N3.frac (764816579955608603700935702288398340900329431419297426898341197486841996922035712209142052626113976609428599095160135654348) (764636188475677304139388238996895738713370720038788177056739287373019962598939573356605604125741676317393469226889053550865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G021082F01LogH1 = N3.frac (666868839141635383708600349368053360888232862138555119095552943789172283947641504904538151395548641) (1999757246839727885695560186464215763343506479029218214707151044523118160534950144620738386473753155) := rfl
  have hInt19 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1999757246839727885695560186464215763343506479029218214707151044523118160534950144620738386473753155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (764636188475677304139388238996895738713370720038788177056739287373019962598939573356605604125741676317393469226889053550865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (811515560526827025489 : Int) * (666868839141635383708600349368053360888232862138555119095552943789172283947641504904538151395548641 : Int) * (764636188475677304139388238996895738713370720038788177056739287373019962598939573356605604125741676317393469226889053550865 : Int) = (180391479931299561547463291502602186958711380509249841601910113822034323096138852536448500372300292035129868271082103483 : Int) * 1147093513001220300141649 * 1999757246839727885695560186464215763343506479029218214707151044523118160534950144620738386473753155 := rfl
  have hBridge23 : ((q11EdgeS002G021082F01LogY ^ 2) * q11EdgeS002G021082F01LogH1) = N3.frac (180391479931299561547463291502602186958711380509249841601910113822034323096138852536448500372300292035129868271082103483) (764636188475677304139388238996895738713370720038788177056739287373019962598939573356605604125741676317393469226889053550865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (764636188475677304139388238996895738713370720038788177056739287373019962598939573356605604125741676317393469226889053550865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (764636188475677304139388238996895738713370720038788177056739287373019962598939573356605604125741676317393469226889053550865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 764636188475677304139388238996895738713370720038788177056739287373019962598939573356605604125741676317393469226889053550865 + (180391479931299561547463291502602186958711380509249841601910113822034323096138852536448500372300292035129868271082103483 : Int) * 1) * (764636188475677304139388238996895738713370720038788177056739287373019962598939573356605604125741676317393469226889053550865 : Int) = (764816579955608603700935702288398340900329431419297426898341197486841996922035712209142052626113976609428599095160135654348 : Int) * 1 * 764636188475677304139388238996895738713370720038788177056739287373019962598939573356605604125741676317393469226889053550865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082F01LogY ^ 2) * q11EdgeS002G021082F01LogH1)) = N3.frac (764816579955608603700935702288398340900329431419297426898341197486841996922035712209142052626113976609428599095160135654348) (764636188475677304139388238996895738713370720038788177056739287373019962598939573356605604125741676317393469226889053550865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (764636188475677304139388238996895738713370720038788177056739287373019962598939573356605604125741676317393469226889053550865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (764636188475677304139388238996895738713370720038788177056739287373019962598939573356605604125741676317393469226889053550865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (764816579955608603700935702288398340900329431419297426898341197486841996922035712209142052626113976609428599095160135654348 : Int) * 764636188475677304139388238996895738713370720038788177056739287373019962598939573356605604125741676317393469226889053550865 = (764816579955608603700935702288398340900329431419297426898341197486841996922035712209142052626113976609428599095160135654348 : Int) * 764636188475677304139388238996895738713370720038788177056739287373019962598939573356605604125741676317393469226889053550865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G021082F01LogY ^ 2) * q11EdgeS002G021082F01LogH1)) = q11EdgeS002G021082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G021082F01LogY ^ 2) 0 5 q11EdgeS002G021082F01LogH1 q11EdgeS002G021082F01LogH0 q11EdgeS002G021082F01LogH1_exact hBridge32
theorem q11EdgeS002G021082F01LogP0_exact : (q11EdgeS002G021082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G021082F01LogP0 := by
  have hBridge1 : q11EdgeS002G021082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G021082F01LogP1_exact : (q11EdgeS002G021082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G021082F01LogP1 := by
  have hBridge1 : q11EdgeS002G021082F01LogP1 = N3.frac (811515560526827025489) (1147093513001220300141649) := rfl
  have hBridge2 : q11EdgeS002G021082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082F01LogY = N3.frac (-28487112183) (1071024515593) := rfl
  have hInt4 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28487112183 : Int) * (-28487112183 : Int) * (1147093513001220300141649 : Int) = (811515560526827025489 : Int) * 1071024515593 * 1071024515593 := rfl
  have hBridge8 : (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogY) = N3.frac (811515560526827025489) (1147093513001220300141649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F01LogY ^ 2) = (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogY) := pow_two q11EdgeS002G021082F01LogY
  have hBridge10 : (q11EdgeS002G021082F01LogY ^ 2) = N3.frac (811515560526827025489) (1147093513001220300141649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (811515560526827025489 : Int) * (1147093513001220300141649 : Int) = (811515560526827025489 : Int) * 1 * 1147093513001220300141649 := rfl
  have hBridge15 : (q11EdgeS002G021082F01LogP0 * (q11EdgeS002G021082F01LogY ^ 2)) = N3.frac (811515560526827025489) (1147093513001220300141649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (811515560526827025489 : Int) * 1147093513001220300141649 = (811515560526827025489 : Int) * 1147093513001220300141649 := rfl
  have hBridge19 : (q11EdgeS002G021082F01LogP0 * (q11EdgeS002G021082F01LogY ^ 2)) = q11EdgeS002G021082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F01LogY ^ 2) 0 q11EdgeS002G021082F01LogP0 q11EdgeS002G021082F01LogP1 q11EdgeS002G021082F01LogP0_exact hBridge19
theorem q11EdgeS002G021082F01LogP2_exact : (q11EdgeS002G021082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G021082F01LogP2 := by
  have hBridge1 : q11EdgeS002G021082F01LogP2 = N3.frac (658557504977170257503226932465587455689121) (1315823527569480765752798587178309708569464439201) := rfl
  have hBridge2 : q11EdgeS002G021082F01LogP1 = N3.frac (811515560526827025489) (1147093513001220300141649) := rfl
  have hBridge3 : q11EdgeS002G021082F01LogY = N3.frac (-28487112183) (1071024515593) := rfl
  have hInt4 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28487112183 : Int) * (-28487112183 : Int) * (1147093513001220300141649 : Int) = (811515560526827025489 : Int) * 1071024515593 * 1071024515593 := rfl
  have hBridge8 : (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogY) = N3.frac (811515560526827025489) (1147093513001220300141649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F01LogY ^ 2) = (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogY) := pow_two q11EdgeS002G021082F01LogY
  have hBridge10 : (q11EdgeS002G021082F01LogY ^ 2) = N3.frac (811515560526827025489) (1147093513001220300141649) := hBridge9.trans hBridge8
  have hInt11 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1315823527569480765752798587178309708569464439201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (811515560526827025489 : Int) * (811515560526827025489 : Int) * (1315823527569480765752798587178309708569464439201 : Int) = (658557504977170257503226932465587455689121 : Int) * 1147093513001220300141649 * 1147093513001220300141649 := rfl
  have hBridge15 : (q11EdgeS002G021082F01LogP1 * (q11EdgeS002G021082F01LogY ^ 2)) = N3.frac (658557504977170257503226932465587455689121) (1315823527569480765752798587178309708569464439201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1315823527569480765752798587178309708569464439201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1315823527569480765752798587178309708569464439201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (658557504977170257503226932465587455689121 : Int) * 1315823527569480765752798587178309708569464439201 = (658557504977170257503226932465587455689121 : Int) * 1315823527569480765752798587178309708569464439201 := rfl
  have hBridge19 : (q11EdgeS002G021082F01LogP1 * (q11EdgeS002G021082F01LogY ^ 2)) = q11EdgeS002G021082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F01LogY ^ 2) 1 q11EdgeS002G021082F01LogP1 q11EdgeS002G021082F01LogP2 q11EdgeS002G021082F01LogP1_exact hBridge19
theorem q11EdgeS002G021082F01LogP3_exact : (q11EdgeS002G021082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G021082F01LogP3 := by
  have hBridge1 : q11EdgeS002G021082F01LogP3 = N3.frac (534429662790697000193655325519638613482331538356451207127005169) (1509372632729333742810385945182941562109005026504237712477313048648382449) := rfl
  have hBridge2 : q11EdgeS002G021082F01LogP2 = N3.frac (658557504977170257503226932465587455689121) (1315823527569480765752798587178309708569464439201) := rfl
  have hBridge3 : q11EdgeS002G021082F01LogY = N3.frac (-28487112183) (1071024515593) := rfl
  have hInt4 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28487112183 : Int) * (-28487112183 : Int) * (1147093513001220300141649 : Int) = (811515560526827025489 : Int) * 1071024515593 * 1071024515593 := rfl
  have hBridge8 : (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogY) = N3.frac (811515560526827025489) (1147093513001220300141649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F01LogY ^ 2) = (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogY) := pow_two q11EdgeS002G021082F01LogY
  have hBridge10 : (q11EdgeS002G021082F01LogY ^ 2) = N3.frac (811515560526827025489) (1147093513001220300141649) := hBridge9.trans hBridge8
  have hInt11 : (1315823527569480765752798587178309708569464439201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1509372632729333742810385945182941562109005026504237712477313048648382449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (658557504977170257503226932465587455689121 : Int) * (811515560526827025489 : Int) * (1509372632729333742810385945182941562109005026504237712477313048648382449 : Int) = (534429662790697000193655325519638613482331538356451207127005169 : Int) * 1315823527569480765752798587178309708569464439201 * 1147093513001220300141649 := rfl
  have hBridge15 : (q11EdgeS002G021082F01LogP2 * (q11EdgeS002G021082F01LogY ^ 2)) = N3.frac (534429662790697000193655325519638613482331538356451207127005169) (1509372632729333742810385945182941562109005026504237712477313048648382449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1509372632729333742810385945182941562109005026504237712477313048648382449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1509372632729333742810385945182941562109005026504237712477313048648382449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (534429662790697000193655325519638613482331538356451207127005169 : Int) * 1509372632729333742810385945182941562109005026504237712477313048648382449 = (534429662790697000193655325519638613482331538356451207127005169 : Int) * 1509372632729333742810385945182941562109005026504237712477313048648382449 := rfl
  have hBridge19 : (q11EdgeS002G021082F01LogP2 * (q11EdgeS002G021082F01LogY ^ 2)) = q11EdgeS002G021082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F01LogY ^ 2) 2 q11EdgeS002G021082F01LogP2 q11EdgeS002G021082F01LogP3 q11EdgeS002G021082F01LogP2_exact hBridge19
theorem q11EdgeS002G021082F01LogP4_exact : (q11EdgeS002G021082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G021082F01LogP4 := by
  have hBridge1 : q11EdgeS002G021082F01LogP4 = N3.frac (433697987361755628483586513329150512531353072450121877373210292108613210628997752641) (1731391555705392108827324836765554773457581367124864255157706532054647758038917874130509425518401) := rfl
  have hBridge2 : q11EdgeS002G021082F01LogP3 = N3.frac (534429662790697000193655325519638613482331538356451207127005169) (1509372632729333742810385945182941562109005026504237712477313048648382449) := rfl
  have hBridge3 : q11EdgeS002G021082F01LogY = N3.frac (-28487112183) (1071024515593) := rfl
  have hInt4 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28487112183 : Int) * (-28487112183 : Int) * (1147093513001220300141649 : Int) = (811515560526827025489 : Int) * 1071024515593 * 1071024515593 := rfl
  have hBridge8 : (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogY) = N3.frac (811515560526827025489) (1147093513001220300141649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F01LogY ^ 2) = (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogY) := pow_two q11EdgeS002G021082F01LogY
  have hBridge10 : (q11EdgeS002G021082F01LogY ^ 2) = N3.frac (811515560526827025489) (1147093513001220300141649) := hBridge9.trans hBridge8
  have hInt11 : (1509372632729333742810385945182941562109005026504237712477313048648382449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1731391555705392108827324836765554773457581367124864255157706532054647758038917874130509425518401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (534429662790697000193655325519638613482331538356451207127005169 : Int) * (811515560526827025489 : Int) * (1731391555705392108827324836765554773457581367124864255157706532054647758038917874130509425518401 : Int) = (433697987361755628483586513329150512531353072450121877373210292108613210628997752641 : Int) * 1509372632729333742810385945182941562109005026504237712477313048648382449 * 1147093513001220300141649 := rfl
  have hBridge15 : (q11EdgeS002G021082F01LogP3 * (q11EdgeS002G021082F01LogY ^ 2)) = N3.frac (433697987361755628483586513329150512531353072450121877373210292108613210628997752641) (1731391555705392108827324836765554773457581367124864255157706532054647758038917874130509425518401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1731391555705392108827324836765554773457581367124864255157706532054647758038917874130509425518401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1731391555705392108827324836765554773457581367124864255157706532054647758038917874130509425518401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (433697987361755628483586513329150512531353072450121877373210292108613210628997752641 : Int) * 1731391555705392108827324836765554773457581367124864255157706532054647758038917874130509425518401 = (433697987361755628483586513329150512531353072450121877373210292108613210628997752641 : Int) * 1731391555705392108827324836765554773457581367124864255157706532054647758038917874130509425518401 := rfl
  have hBridge19 : (q11EdgeS002G021082F01LogP3 * (q11EdgeS002G021082F01LogY ^ 2)) = q11EdgeS002G021082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F01LogY ^ 2) 3 q11EdgeS002G021082F01LogP3 q11EdgeS002G021082F01LogP4 q11EdgeS002G021082F01LogP3_exact hBridge19
theorem q11EdgeS002G021082F01LogP5_exact : (q11EdgeS002G021082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G021082F01LogP5 := by
  have hBridge1 : q11EdgeS002G021082F01LogP5 = N3.frac (351952665313231862074369292523664688976961021459153786396110901170337621373450570945687718713123824066449) (1986068022014746244517891529862066853800962909191657602744777369800051850906336554173001569157770587837385634355555983249) := rfl
  have hBridge2 : q11EdgeS002G021082F01LogP4 = N3.frac (433697987361755628483586513329150512531353072450121877373210292108613210628997752641) (1731391555705392108827324836765554773457581367124864255157706532054647758038917874130509425518401) := rfl
  have hBridge3 : q11EdgeS002G021082F01LogY = N3.frac (-28487112183) (1071024515593) := rfl
  have hInt4 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28487112183 : Int) * (-28487112183 : Int) * (1147093513001220300141649 : Int) = (811515560526827025489 : Int) * 1071024515593 * 1071024515593 := rfl
  have hBridge8 : (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogY) = N3.frac (811515560526827025489) (1147093513001220300141649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F01LogY ^ 2) = (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogY) := pow_two q11EdgeS002G021082F01LogY
  have hBridge10 : (q11EdgeS002G021082F01LogY ^ 2) = N3.frac (811515560526827025489) (1147093513001220300141649) := hBridge9.trans hBridge8
  have hInt11 : (1731391555705392108827324836765554773457581367124864255157706532054647758038917874130509425518401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1986068022014746244517891529862066853800962909191657602744777369800051850906336554173001569157770587837385634355555983249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (433697987361755628483586513329150512531353072450121877373210292108613210628997752641 : Int) * (811515560526827025489 : Int) * (1986068022014746244517891529862066853800962909191657602744777369800051850906336554173001569157770587837385634355555983249 : Int) = (351952665313231862074369292523664688976961021459153786396110901170337621373450570945687718713123824066449 : Int) * 1731391555705392108827324836765554773457581367124864255157706532054647758038917874130509425518401 * 1147093513001220300141649 := rfl
  have hBridge15 : (q11EdgeS002G021082F01LogP4 * (q11EdgeS002G021082F01LogY ^ 2)) = N3.frac (351952665313231862074369292523664688976961021459153786396110901170337621373450570945687718713123824066449) (1986068022014746244517891529862066853800962909191657602744777369800051850906336554173001569157770587837385634355555983249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1986068022014746244517891529862066853800962909191657602744777369800051850906336554173001569157770587837385634355555983249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1986068022014746244517891529862066853800962909191657602744777369800051850906336554173001569157770587837385634355555983249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (351952665313231862074369292523664688976961021459153786396110901170337621373450570945687718713123824066449 : Int) * 1986068022014746244517891529862066853800962909191657602744777369800051850906336554173001569157770587837385634355555983249 = (351952665313231862074369292523664688976961021459153786396110901170337621373450570945687718713123824066449 : Int) * 1986068022014746244517891529862066853800962909191657602744777369800051850906336554173001569157770587837385634355555983249 := rfl
  have hBridge19 : (q11EdgeS002G021082F01LogP4 * (q11EdgeS002G021082F01LogY ^ 2)) = q11EdgeS002G021082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F01LogY ^ 2) 4 q11EdgeS002G021082F01LogP4 q11EdgeS002G021082F01LogP5 q11EdgeS002G021082F01LogP4_exact hBridge19
theorem q11EdgeS002G021082F01LogP6_exact : (q11EdgeS002G021082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G021082F01LogP6 := by
  have hBridge1 : q11EdgeS002G021082F01LogP6 = N3.frac (285615064470578105741020046439166247013327944662951903479381407583425969379279927199355973764088586057738984586708278952718561) (2278205744432280206516174330434974646591009443782483732637804290423560144833863804815091726845788495227356486766615211579446486424188904171237601) := rfl
  have hBridge2 : q11EdgeS002G021082F01LogP5 = N3.frac (351952665313231862074369292523664688976961021459153786396110901170337621373450570945687718713123824066449) (1986068022014746244517891529862066853800962909191657602744777369800051850906336554173001569157770587837385634355555983249) := rfl
  have hBridge3 : q11EdgeS002G021082F01LogY = N3.frac (-28487112183) (1071024515593) := rfl
  have hInt4 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28487112183 : Int) * (-28487112183 : Int) * (1147093513001220300141649 : Int) = (811515560526827025489 : Int) * 1071024515593 * 1071024515593 := rfl
  have hBridge8 : (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogY) = N3.frac (811515560526827025489) (1147093513001220300141649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F01LogY ^ 2) = (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogY) := pow_two q11EdgeS002G021082F01LogY
  have hBridge10 : (q11EdgeS002G021082F01LogY ^ 2) = N3.frac (811515560526827025489) (1147093513001220300141649) := hBridge9.trans hBridge8
  have hInt11 : (1986068022014746244517891529862066853800962909191657602744777369800051850906336554173001569157770587837385634355555983249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2278205744432280206516174330434974646591009443782483732637804290423560144833863804815091726845788495227356486766615211579446486424188904171237601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (351952665313231862074369292523664688976961021459153786396110901170337621373450570945687718713123824066449 : Int) * (811515560526827025489 : Int) * (2278205744432280206516174330434974646591009443782483732637804290423560144833863804815091726845788495227356486766615211579446486424188904171237601 : Int) = (285615064470578105741020046439166247013327944662951903479381407583425969379279927199355973764088586057738984586708278952718561 : Int) * 1986068022014746244517891529862066853800962909191657602744777369800051850906336554173001569157770587837385634355555983249 * 1147093513001220300141649 := rfl
  have hBridge15 : (q11EdgeS002G021082F01LogP5 * (q11EdgeS002G021082F01LogY ^ 2)) = N3.frac (285615064470578105741020046439166247013327944662951903479381407583425969379279927199355973764088586057738984586708278952718561) (2278205744432280206516174330434974646591009443782483732637804290423560144833863804815091726845788495227356486766615211579446486424188904171237601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2278205744432280206516174330434974646591009443782483732637804290423560144833863804815091726845788495227356486766615211579446486424188904171237601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2278205744432280206516174330434974646591009443782483732637804290423560144833863804815091726845788495227356486766615211579446486424188904171237601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (285615064470578105741020046439166247013327944662951903479381407583425969379279927199355973764088586057738984586708278952718561 : Int) * 2278205744432280206516174330434974646591009443782483732637804290423560144833863804815091726845788495227356486766615211579446486424188904171237601 = (285615064470578105741020046439166247013327944662951903479381407583425969379279927199355973764088586057738984586708278952718561 : Int) * 2278205744432280206516174330434974646591009443782483732637804290423560144833863804815091726845788495227356486766615211579446486424188904171237601 := rfl
  have hBridge19 : (q11EdgeS002G021082F01LogP5 * (q11EdgeS002G021082F01LogY ^ 2)) = q11EdgeS002G021082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F01LogY ^ 2) 5 q11EdgeS002G021082F01LogP5 q11EdgeS002G021082F01LogP6 q11EdgeS002G021082F01LogP5_exact hBridge19
def q11EdgeS002G021082F01LogPositive : QI := ⟨((1494995057743 : Rat) / 549755813888), ((93437191109 : Rat) / 34359738368)⟩
theorem q11EdgeS002G021082F01LogPositive_exact : logPos q11EdgeS002G021082F01LogArgument q11EdgeS002G021082F01LogK = q11EdgeS002G021082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G021082F01LogArgument q11EdgeS002G021082F01LogK q11EdgeS002G021082F01LogDown q11EdgeS002G021082F01LogUp q11EdgeS002G021082F01LogY q11EdgeS002G021082F01LogH0 q11EdgeS002G021082F01LogP6 q11EdgeS002G021082F01LogPositive
    q11EdgeS002G021082F01LogDown_exact q11EdgeS002G021082F01LogUp_exact q11EdgeS002G021082F01LogY_exact q11EdgeS002G021082F01LogH0_exact q11EdgeS002G021082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F01LogDown = N3.frac (521268701705) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G021082F01LogUp = N3.frac (1042537403411) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G021082F01LogY = N3.frac (-28487112183) (1071024515593) := rfl
  have hBridge7 : q11EdgeS002G021082F01LogH0 = N3.frac (764816579955608603700935702288398340900329431419297426898341197486841996922035712209142052626113976609428599095160135654348) (764636188475677304139388238996895738713370720038788177056739287373019962598939573356605604125741676317393469226889053550865) := rfl
  have hBridge8 : q11EdgeS002G021082F01LogP6 = N3.frac (285615064470578105741020046439166247013327944662951903479381407583425969379279927199355973764088586057738984586708278952718561) (2278205744432280206516174330434974646591009443782483732637804290423560144833863804815091726845788495227356486766615211579446486424188904171237601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (521268701705 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 521268701704 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G021082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1071024515593 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1071024515592 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-28487112183 : Int) * 1 < (0 : Int) * 1071024515593 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28487112182 rfl
  have hBridge16 : q11EdgeS002G021082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G021082F01LogY) = N3.frac (28487112183) (1071024515593) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-28487112183) (1071024515593))
  have hInt18 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (764636188475677304139388238996895738713370720038788177056739287373019962598939573356605604125741676317393469226889053550865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (818944103367040133728472422423011570786213772501772725502929711734780726940048233889736606205521601139688140499110600789669423211137945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-28487112183 : Int) * (764816579955608603700935702288398340900329431419297426898341197486841996922035712209142052626113976609428599095160135654348 : Int) * (818944103367040133728472422423011570786213772501772725502929711734780726940048233889736606205521601139688140499110600789669423211137945 : Int) = (-21787415712613811453668544333159493356618761734498130711096287429418225632713772038434132411342998607017030477952359076734909587721684 : Int) * 1071024515593 * 764636188475677304139388238996895738713370720038788177056739287373019962598939573356605604125741676317393469226889053550865 := rfl
  have hBridge22 : (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogH0) = N3.frac (-21787415712613811453668544333159493356618761734498130711096287429418225632713772038434132411342998607017030477952359076734909587721684) (818944103367040133728472422423011570786213772501772725502929711734780726940048233889736606205521601139688140499110600789669423211137945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (818944103367040133728472422423011570786213772501772725502929711734780726940048233889736606205521601139688140499110600789669423211137945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (818944103367040133728472422423011570786213772501772725502929711734780726940048233889736606205521601139688140499110600789669423211137945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-21787415712613811453668544333159493356618761734498130711096287429418225632713772038434132411342998607017030477952359076734909587721684 : Int) * (818944103367040133728472422423011570786213772501772725502929711734780726940048233889736606205521601139688140499110600789669423211137945 : Int) = (-43574831425227622907337088666318986713237523468996261422192574858836451265427544076868264822685997214034060955904718153469819175443368 : Int) * 1 * 818944103367040133728472422423011570786213772501772725502929711734780726940048233889736606205521601139688140499110600789669423211137945 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogH0)) = N3.frac (-43574831425227622907337088666318986713237523468996261422192574858836451265427544076868264822685997214034060955904718153469819175443368) (818944103367040133728472422423011570786213772501772725502929711734780726940048233889736606205521601139688140499110600789669423211137945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2278205744432280206516174330434974646591009443782483732637804290423560144833863804815091726845788495227356486766615211579446486424188904171237601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2440014203851772864976427614373659837850372258316023005406806864270030592915189903014619517680872496913011873641140371826101877557532771807925248734332412393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28487112183 : Int) * (285615064470578105741020046439166247013327944662951903479381407583425969379279927199355973764088586057738984586708278952718561 : Int) * (2440014203851772864976427614373659837850372258316023005406806864270030592915189903014619517680872496913011873641140371826101877557532771807925248734332412393 : Int) = (8136348382728136001108074407764398563655761855782326998350526185273502521183070161888126629968796327776660169254066633220951400033328663 : Int) * 1071024515593 * 2278205744432280206516174330434974646591009443782483732637804290423560144833863804815091726845788495227356486766615211579446486424188904171237601 := rfl
  have hBridge32 : ((-q11EdgeS002G021082F01LogY) * q11EdgeS002G021082F01LogP6) = N3.frac (8136348382728136001108074407764398563655761855782326998350526185273502521183070161888126629968796327776660169254066633220951400033328663) (2440014203851772864976427614373659837850372258316023005406806864270030592915189903014619517680872496913011873641140371826101877557532771807925248734332412393) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1071024515593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-28487112183 : Int) * (-28487112183 : Int) * (1147093513001220300141649 : Int) = (811515560526827025489 : Int) * 1071024515593 * 1071024515593 := rfl
  have hBridge37 : (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogY) = N3.frac (811515560526827025489) (1147093513001220300141649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G021082F01LogY ^ 2) = (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogY) := pow_two q11EdgeS002G021082F01LogY
  have hBridge39 : (q11EdgeS002G021082F01LogY ^ 2) = N3.frac (811515560526827025489) (1147093513001220300141649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1147093513001220300141649 - (811515560526827025489 : Int) * 1) * (1147093513001220300141649 : Int) = (1146281997440693473116160 : Int) * 1 * 1147093513001220300141649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G021082F01LogY ^ 2)) = N3.frac (1146281997440693473116160) (1147093513001220300141649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2440014203851772864976427614373659837850372258316023005406806864270030592915189903014619517680872496913011873641140371826101877557532771807925248734332412393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1147093513001220300141649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2438288006752853271870755536220201597067915283246375682639989122572328499136778902813602605161060312399001735086078935477670706186477933147084047959321477120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1146281997440693473116160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8136348382728136001108074407764398563655761855782326998350526185273502521183070161888126629968796327776660169254066633220951400033328663 : Int) * 1147093513001220300141649 * (2438288006752853271870755536220201597067915283246375682639989122572328499136778902813602605161060312399001735086078935477670706186477933147084047959321477120 : Int) = (8136348382728136001108074407764398563655761855782326998350526185273502521183070161888126629968796327776660169254066633220951400033328663 : Int) * 2440014203851772864976427614373659837850372258316023005406806864270030592915189903014619517680872496913011873641140371826101877557532771807925248734332412393 * (1146281997440693473116160 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G021082F01LogY) * q11EdgeS002G021082F01LogP6) / ((1 : Rat) - (q11EdgeS002G021082F01LogY ^ 2))) = N3.frac (8136348382728136001108074407764398563655761855782326998350526185273502521183070161888126629968796327776660169254066633220951400033328663) (2438288006752853271870755536220201597067915283246375682639989122572328499136778902813602605161060312399001735086078935477670706186477933147084047959321477120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2438288006752853271870755536220201597067915283246375682639989122572328499136778902813602605161060312399001735086078935477670706186477933147084047959321477120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1219144003376426635935377768110100798533957641623187841319994561286164249568389451406801302580530156199500867543039467738835353093238966573542023979660738560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8136348382728136001108074407764398563655761855782326998350526185273502521183070161888126629968796327776660169254066633220951400033328663 : Int) * (1219144003376426635935377768110100798533957641623187841319994561286164249568389451406801302580530156199500867543039467738835353093238966573542023979660738560 : Int) = (8136348382728136001108074407764398563655761855782326998350526185273502521183070161888126629968796327776660169254066633220951400033328663 : Int) * 1 * 2438288006752853271870755536220201597067915283246375682639989122572328499136778902813602605161060312399001735086078935477670706186477933147084047959321477120 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G021082F01LogY) * q11EdgeS002G021082F01LogP6) / ((1 : Rat) - (q11EdgeS002G021082F01LogY ^ 2)))) = N3.frac (8136348382728136001108074407764398563655761855782326998350526185273502521183070161888126629968796327776660169254066633220951400033328663) (1219144003376426635935377768110100798533957641623187841319994561286164249568389451406801302580530156199500867543039467738835353093238966573542023979660738560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G021082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G021082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G021082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G021082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1042537403411 : Int) * 549755813888 - (521268701705 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G021082F01LogUp - q11EdgeS002G021082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1042537403410 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (521268701705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1042537403410 : Int) = (1 : Int) * 1099511627776 * (521268701705 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G021082F01LogUp - q11EdgeS002G021082F01LogDown) / q11EdgeS002G021082F01LogDown) = N3.frac (1) (1042537403410) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (818944103367040133728472422423011570786213772501772725502929711734780726940048233889736606205521601139688140499110600789669423211137945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1219144003376426635935377768110100798533957641623187841319994561286164249568389451406801302580530156199500867543039467738835353093238966573542023979660738560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (93874088259984850967024088144477761487114738404985463781639581219034647216765987758323700298700822027361566800814039015890322188179400426162735846433876869120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-43574831425227622907337088666318986713237523468996261422192574858836451265427544076868264822685997214034060955904718153469819175443368 : Int) * 1219144003376426635935377768110100798533957641623187841319994561286164249568389451406801302580530156199500867543039467738835353093238966573542023979660738560 - (8136348382728136001108074407764398563655761855782326998350526185273502521183070161888126629968796327776660169254066633220951400033328663 : Int) * 818944103367040133728472422423011570786213772501772725502929711734780726940048233889736606205521601139688140499110600789669423211137945) * (93874088259984850967024088144477761487114738404985463781639581219034647216765987758323700298700822027361566800814039015890322188179400426162735846433876869120 : Int) = (-4994904480425141957328504557621803891250492063133110181066054245303200305781237738865762445627203792325549626615436253840311175475840221284121693218222869739 : Int) * 818944103367040133728472422423011570786213772501772725502929711734780726940048233889736606205521601139688140499110600789669423211137945 * 1219144003376426635935377768110100798533957641623187841319994561286164249568389451406801302580530156199500867543039467738835353093238966573542023979660738560 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082F01LogY) * q11EdgeS002G021082F01LogP6) / ((1 : Rat) - (q11EdgeS002G021082F01LogY ^ 2))))) = N3.frac (-4994904480425141957328504557621803891250492063133110181066054245303200305781237738865762445627203792325549626615436253840311175475840221284121693218222869739) (93874088259984850967024088144477761487114738404985463781639581219034647216765987758323700298700822027361566800814039015890322188179400426162735846433876869120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G021082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (93874088259984850967024088144477761487114738404985463781639581219034647216765987758323700298700822027361566800814039015890322188179400426162735846433876869120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8952530694960103127195748152206207417212938156603380563892324563888039323498343253929491071577150538192898445207027341450721949403705637565873703616512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4994904480425141957328504557621803891250492063133110181066054245303200305781237738865762445627203792325549626615436253840311175475840221284121693218222869739 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 93874088259984850967024088144477761487114738404985463781639581219034647216765987758323700298700822027361566800814039015890322188179400426162735846433876869120) * (8952530694960103127195748152206207417212938156603380563892324563888039323498343253929491071577150538192898445207027341450721949403705637565873703616512000000000000000000000 : Int) = (24345334428763456801665068841733427686479738541354401729862097362375812604300514711652993264472591432520512609457105845348360482936568192123566826350873518520226158565627141 : Int) * 93874088259984850967024088144477761487114738404985463781639581219034647216765987758323700298700822027361566800814039015890322188179400426162735846433876869120 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082F01LogY) * q11EdgeS002G021082F01LogP6) / ((1 : Rat) - (q11EdgeS002G021082F01LogY ^ 2))))) + ((q11EdgeS002G021082F01LogK : Rat) * L2.lo)) = N3.frac (24345334428763456801665068841733427686479738541354401729862097362375812604300514711652993264472591432520512609457105845348360482936568192123566826350873518520226158565627141) (8952530694960103127195748152206207417212938156603380563892324563888039323498343253929491071577150538192898445207027341450721949403705637565873703616512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (818944103367040133728472422423011570786213772501772725502929711734780726940048233889736606205521601139688140499110600789669423211137945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1219144003376426635935377768110100798533957641623187841319994561286164249568389451406801302580530156199500867543039467738835353093238966573542023979660738560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (93874088259984850967024088144477761487114738404985463781639581219034647216765987758323700298700822027361566800814039015890322188179400426162735846433876869120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-43574831425227622907337088666318986713237523468996261422192574858836451265427544076868264822685997214034060955904718153469819175443368 : Int) * 1219144003376426635935377768110100798533957641623187841319994561286164249568389451406801302580530156199500867543039467738835353093238966573542023979660738560 + (8136348382728136001108074407764398563655761855782326998350526185273502521183070161888126629968796327776660169254066633220951400033328663 : Int) * 818944103367040133728472422423011570786213772501772725502929711734780726940048233889736606205521601139688140499110600789669423211137945) * (93874088259984850967024088144477761487114738404985463781639581219034647216765987758323700298700822027361566800814039015890322188179400426162735846433876869120 : Int) = (-4994904480425141956075506906681670947079848604337392802263066919512721948035256706333643057365010987394778125600241619362705509410713959768095177613090255637 : Int) * 818944103367040133728472422423011570786213772501772725502929711734780726940048233889736606205521601139688140499110600789669423211137945 * 1219144003376426635935377768110100798533957641623187841319994561286164249568389451406801302580530156199500867543039467738835353093238966573542023979660738560 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082F01LogY) * q11EdgeS002G021082F01LogP6) / ((1 : Rat) - (q11EdgeS002G021082F01LogY ^ 2))))) = N3.frac (-4994904480425141956075506906681670947079848604337392802263066919512721948035256706333643057365010987394778125600241619362705509410713959768095177613090255637) (93874088259984850967024088144477761487114738404985463781639581219034647216765987758323700298700822027361566800814039015890322188179400426162735846433876869120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (93874088259984850967024088144477761487114738404985463781639581219034647216765987758323700298700822027361566800814039015890322188179400426162735846433876869120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1042537403410 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (18774817651996970193404817628895552297422947680997092756327916243806929443353197551664740059740164405472313360162807803178064437635880085232547169286775373824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4994904480425141956075506906681670947079848604337392802263066919512721948035256706333643057365010987394778125600241619362705509410713959768095177613090255637 : Int) * 1042537403410 + (1 : Int) * 93874088259984850967024088144477761487114738404985463781639581219034647216765987758323700298700822027361566800814039015890322188179400426162735846433876869120) * (18774817651996970193404817628895552297422947680997092756327916243806929443353197551664740059740164405472313360162807803178064437635880085232547169286775373824 : Int) = (-998980896067019619932088359339875920752444694182773909390546706357277864094922877149282911288841032199177085950683757390197508167052657183222769145813459921 : Int) * 93874088259984850967024088144477761487114738404985463781639581219034647216765987758323700298700822027361566800814039015890322188179400426162735846433876869120 * 1042537403410 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082F01LogY) * q11EdgeS002G021082F01LogP6) / ((1 : Rat) - (q11EdgeS002G021082F01LogY ^ 2))))) + ((q11EdgeS002G021082F01LogUp - q11EdgeS002G021082F01LogDown) / q11EdgeS002G021082F01LogDown)) = N3.frac (-998980896067019619932088359339875920752444694182773909390546706357277864094922877149282911288841032199177085950683757390197508167052657183222769145813459921) (18774817651996970193404817628895552297422947680997092756327916243806929443353197551664740059740164405472313360162807803178064437635880085232547169286775373824) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G021082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (18774817651996970193404817628895552297422947680997092756327916243806929443353197551664740059740164405472313360162807803178064437635880085232547169286775373824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8952530694960103127195748152206207417212938156603380563892324563888039323498343253929491071577150538192898445207027341450721949403705637565873703616512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-998980896067019619932088359339875920752444694182773909390546706357277864094922877149282911288841032199177085950683757390197508167052657183222769145813459921 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 18774817651996970193404817628895552297422947680997092756327916243806929443353197551664740059740164405472313360162807803178064437635880085232547169286775373824) * (8952530694960103127195748152206207417212938156603380563892324563888039323498343253929491071577150538192898445207027341450721949403705637565873703616512000000000000000000000 : Int) = (24345334428772044053141696107087809599794211211413334194467598505558257447634062463842199051945322315390515260486389440910224372806623685614889261371498935451249846251186939 : Int) * 18774817651996970193404817628895552297422947680997092756327916243806929443353197551664740059740164405472313360162807803178064437635880085232547169286775373824 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082F01LogY) * q11EdgeS002G021082F01LogP6) / ((1 : Rat) - (q11EdgeS002G021082F01LogY ^ 2))))) + ((q11EdgeS002G021082F01LogUp - q11EdgeS002G021082F01LogDown) / q11EdgeS002G021082F01LogDown)) + ((q11EdgeS002G021082F01LogK : Rat) * L2.hi)) = N3.frac (24345334428772044053141696107087809599794211211413334194467598505558257447634062463842199051945322315390515260486389440910224372806623685614889261371498935451249846251186939) (8952530694960103127195748152206207417212938156603380563892324563888039323498343253929491071577150538192898445207027341450721949403705637565873703616512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8952530694960103127195748152206207417212938156603380563892324563888039323498343253929491071577150538192898445207027341450721949403705637565873703616512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2989990115486 : Int) * 8952530694960103127195748152206207417212938156603380563892324563888039323498343253929491071577150538192898445207027341450721949403705637565873703616512000000000000000000000 ≤ (24345334428763456801665068841733427686479738541354401729862097362375812604300514711652993264472591432520512609457105845348360482936568192123566826350873518520226158565627141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5084915416933864390210775954740367731544331972885574462632573164276049137909867476852846257429005804486295825896676090758697375072488363338021731161514384148183123195068416 rfl
  have hInt115 : (24345334428763456801665068841733427686479738541354401729862097362375812604300514711652993264472591432520512609457105845348360482936568192123566826350873518520226158565627141 : Int) * 1099511627776 < ((2989990115486 : Int)+1) * 8952530694960103127195748152206207417212938156603380563892324563888039323498343253929491071577150538192898445207027341450721949403705637565873703616512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3867615278026238736984972197465839685668606183717806101259751399611990185588475777076644814148144733706602619310351250692024574331217274227851972454997615851816876804931583 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082F01LogY) * q11EdgeS002G021082F01LogP6) / ((1 : Rat) - (q11EdgeS002G021082F01LogY ^ 2))))) + ((q11EdgeS002G021082F01LogK : Rat) * L2.lo))) = N3.frac (2989990115486) 1099511627776 := root129_rdn_cert (2989990115486 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8952530694960103127195748152206207417212938156603380563892324563888039323498343253929491071577150538192898445207027341450721949403705637565873703616512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2989990115488 : Int)-1) * 8952530694960103127195748152206207417212938156603380563892324563888039323498343253929491071577150538192898445207027341450721949403705637565873703616512000000000000000000000 < (24345334428772044053141696107087809599794211211413334194467598505558257447634062463842199051945322315390515260486389440910224372806623685614889261371498935451249846251186939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5574167571162065411234974805303333149893205823528261523499023241394400932991047143705597422234064700936285380048663608887888193763686586167988330933527545312282671960817663 rfl
  have hInt119 : (24345334428772044053141696107087809599794211211413334194467598505558257447634062463842199051945322315390515260486389440910224372806623685614889261371498935451249846251186939 : Int) * 1099511627776 ≤ (2989990115488 : Int) * 8952530694960103127195748152206207417212938156603380563892324563888039323498343253929491071577150538192898445207027341450721949403705637565873703616512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3378363123798037715960773346902874267319732333075119040393301322493638390507296110223893649343085837256613065158363732562833755640019051397885372682984454687717328039182336 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082F01LogY) * q11EdgeS002G021082F01LogP6) / ((1 : Rat) - (q11EdgeS002G021082F01LogY ^ 2))))) + ((q11EdgeS002G021082F01LogUp - q11EdgeS002G021082F01LogDown) / q11EdgeS002G021082F01LogDown)) + ((q11EdgeS002G021082F01LogK : Rat) * L2.hi))) = N3.frac (2989990115488) 1099511627776 := root129_rup_cert (2989990115488 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G021082F01LogPositive.lo = N3.frac (1494995057743) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G021082F01LogPositive.hi = N3.frac (93437191109) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2989990115486 : Int) * 549755813888 = (1494995057743 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G021082F01LogY) * q11EdgeS002G021082F01LogP6) / ((1 : Rat) - (q11EdgeS002G021082F01LogY ^ 2))))) + ((q11EdgeS002G021082F01LogK : Rat) * L2.lo))) = q11EdgeS002G021082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2989990115488 : Int) * 34359738368 = (93437191109 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G021082F01LogY * q11EdgeS002G021082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G021082F01LogY) * q11EdgeS002G021082F01LogP6) / ((1 : Rat) - (q11EdgeS002G021082F01LogY ^ 2))))) + ((q11EdgeS002G021082F01LogUp - q11EdgeS002G021082F01LogDown) / q11EdgeS002G021082F01LogDown)) + ((q11EdgeS002G021082F01LogK : Rat) * L2.hi))) = q11EdgeS002G021082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G021082F01LogValue : QI := ⟨((1494995057743 : Rat) / 549755813888), ((93437191109 : Rat) / 34359738368)⟩
theorem q11EdgeS002G021082F01LogValue_exact : logI q11EdgeS002G021082F01LogArgument = q11EdgeS002G021082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G021082F01LogArgument q11EdgeS002G021082F01LogK q11EdgeS002G021082F01LogPositive q11EdgeS002G021082F01LogValue q11EdgeS002G021082F01LogK_exact q11EdgeS002G021082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F01LogArgument = N3.frac (383902783834126601558625721632033139117339241) (25305181700208447147234873291750756025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25305181700208447147234873291750756025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25305181700208447147234873291750756024999999 rfl
  have hInt7 : (0 : Int) * 25305181700208447147234873291750756025000000 < (383902783834126601558625721632033139117339241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383902783834126601558625721632033139117339240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G021082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082F01LogPositive.lo = N3.frac (1494995057743) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G021082F01LogPositive.hi = N3.frac (93437191109) (34359738368) := rfl
  have hBridge11 : q11EdgeS002G021082F01LogValue.lo = N3.frac (1494995057743) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G021082F01LogValue.hi = N3.frac (93437191109) (34359738368) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1494995057743 : Int) * 549755813888 = (1494995057743 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G021082F01LogPositive.lo = q11EdgeS002G021082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (93437191109 : Int) * 34359738368 = (93437191109 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS002G021082F01LogPositive.hi = q11EdgeS002G021082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G021082F01AtanMagnitude : Rat := ((19573068472609024461421 : Rat) / 893182176650000000000)
def q11EdgeS002G021082F01AtanReduced : Rat := ((893182176650000000000 : Rat) / 19573068472609024461421)
def q11EdgeS002G021082F01AtanRatio : Rat := ((893182176650000000000 : Rat) / 19573068472609024461421)
def q11EdgeS002G021082F01AtanDown : Rat := ((50174258079 : Rat) / 1099511627776)
def q11EdgeS002G021082F01AtanUp : Rat := ((1567945565 : Rat) / 34359738368)
def q11EdgeS002G021082F01AtanIndex : Nat := 0
theorem q11EdgeS002G021082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G021082F01AtanArgument = q11EdgeS002G021082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G021082F01AtanArgument = N3.frac (19573068472609024461421) (893182176650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt5 : (0 : Int) * 893182176650000000000 ≤ (19573068472609024461421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19573068472609024461421 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G021082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G021082F01AtanMagnitude = N3.frac (19573068472609024461421) (893182176650000000000) := rfl
  have hInt8 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19573068472609024461421 : Int) * 893182176650000000000 = (19573068472609024461421 : Int) * 893182176650000000000 := rfl
  have hBridge11 : q11EdgeS002G021082F01AtanArgument = q11EdgeS002G021082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G021082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G021082F01AtanMagnitude = q11EdgeS002G021082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G021082F01AtanMagnitude = N3.frac (19573068472609024461421) (893182176650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt5 : (1 : Int) * 893182176650000000000 < (19573068472609024461421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18679886295959024461420 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G021082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (893182176650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19573068472609024461421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19573068472609024461421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 893182176650000000000 * (19573068472609024461421 : Int) = (893182176650000000000 : Int) * 1 * (19573068472609024461421 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G021082F01AtanMagnitude) = N3.frac (893182176650000000000) (19573068472609024461421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G021082F01AtanReduced = N3.frac (893182176650000000000) (19573068472609024461421) := rfl
  have hInt14 : (19573068472609024461421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19573068472609024461421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (893182176650000000000 : Int) * 19573068472609024461421 = (893182176650000000000 : Int) * 19573068472609024461421 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G021082F01AtanMagnitude) = q11EdgeS002G021082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G021082F01AtanIndex_exact : atIdx q11EdgeS002G021082F01AtanReduced = q11EdgeS002G021082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G021082F01AtanReduced = N3.frac (893182176650000000000) (19573068472609024461421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19573068472609024461421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19573068472609024461420 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (893182176650000000000 : Int) * 8 < (1 : Int) * 19573068472609024461421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12427611059409024461420 rfl
  have hBridge13 : q11EdgeS002G021082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G021082F01AtanIndex]
theorem q11EdgeS002G021082F01AtanRatio_exact : (q11EdgeS002G021082F01AtanReduced - (q11EdgeS002G021082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G021082F01AtanReduced * ((q11EdgeS002G021082F01AtanIndex : Rat) / 4)) = q11EdgeS002G021082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G021082F01AtanReduced = N3.frac (893182176650000000000) (19573068472609024461421) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G021082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G021082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G021082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G021082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19573068472609024461421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19573068472609024461421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((893182176650000000000 : Int) * 1 - (0 : Int) * 19573068472609024461421) * (19573068472609024461421 : Int) = (893182176650000000000 : Int) * 19573068472609024461421 * 1 := rfl
  have hBridge16 : (q11EdgeS002G021082F01AtanReduced - ((q11EdgeS002G021082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (893182176650000000000) (19573068472609024461421) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19573068472609024461421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (893182176650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19573068472609024461421 * 1 := rfl
  have hBridge22 : (q11EdgeS002G021082F01AtanReduced * ((q11EdgeS002G021082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G021082F01AtanReduced * ((q11EdgeS002G021082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19573068472609024461421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19573068472609024461421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (893182176650000000000 : Int) * 1 * (19573068472609024461421 : Int) = (893182176650000000000 : Int) * 19573068472609024461421 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G021082F01AtanReduced - ((q11EdgeS002G021082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082F01AtanReduced * ((q11EdgeS002G021082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (893182176650000000000) (19573068472609024461421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G021082F01AtanRatio = N3.frac (893182176650000000000) (19573068472609024461421) := rfl
  have hInt35 : (19573068472609024461421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19573068472609024461421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (893182176650000000000 : Int) * 19573068472609024461421 = (893182176650000000000 : Int) * 19573068472609024461421 := rfl
  have hBridge38 : ((q11EdgeS002G021082F01AtanReduced - ((q11EdgeS002G021082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G021082F01AtanReduced * ((q11EdgeS002G021082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G021082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G021082F01AtanDown_exact : rdn q11EdgeS002G021082F01AtanRatio = q11EdgeS002G021082F01AtanDown := by
  have hBridge1 : q11EdgeS002G021082F01AtanRatio = N3.frac (893182176650000000000) (19573068472609024461421) := rfl
  have hInt2 : 0 < (19573068472609024461421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (50174258079 : Int) * 19573068472609024461421 ≤ (893182176650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6328742838638766929741 rfl
  have hInt4 : (893182176650000000000 : Int) * 1099511627776 < ((50174258079 : Int)+1) * 19573068472609024461421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13244325633970257531679 rfl
  have hBridge5 : (rdn q11EdgeS002G021082F01AtanRatio) = N3.frac (50174258079) 1099511627776 := root129_rdn_cert (50174258079 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082F01AtanDown = N3.frac (50174258079) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50174258079 : Int) * 1099511627776 = (50174258079 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G021082F01AtanRatio) = q11EdgeS002G021082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G021082F01AtanUp_exact : rup q11EdgeS002G021082F01AtanRatio = q11EdgeS002G021082F01AtanUp := by
  have hBridge1 : q11EdgeS002G021082F01AtanRatio = N3.frac (893182176650000000000) (19573068472609024461421) := rfl
  have hInt2 : 0 < (19573068472609024461421 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((50174258080 : Int)-1) * 19573068472609024461421 < (893182176650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6328742838638766929740 rfl
  have hInt4 : (893182176650000000000 : Int) * 1099511627776 ≤ (50174258080 : Int) * 19573068472609024461421 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13244325633970257531680 rfl
  have hBridge5 : (rup q11EdgeS002G021082F01AtanRatio) = N3.frac (50174258080) 1099511627776 := root129_rup_cert (50174258080 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G021082F01AtanUp = N3.frac (1567945565) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50174258080 : Int) * 34359738368 = (1567945565 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G021082F01AtanRatio) = q11EdgeS002G021082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G021082F01AtanH0 : Rat := ((90316089372362055109184674125618221086632594456953582700114133113495315114958809531314239980517634874183035851674224335607 : Rat) / (35 * 2 ^ 400))
def q11EdgeS002G021082F01AtanH1 : Rat := ((74666277807386876287695237636281206626915718007723688318488065813525986938438441510505394536711899 : Rat) / (105 * 2 ^ 320))
def q11EdgeS002G021082F01AtanH2 : Rat := ((12349562866471284700514705104923908335243767843740582326644272775566348407 : Rat) / (35 * 2 ^ 240))
def q11EdgeS002G021082F01AtanH3 : Rat := ((1459138567631290519736684192978949180459225794805 : Rat) / (7 * 2 ^ 160))
def q11EdgeS002G021082F01AtanH4 : Rat := ((1206866082745174368257797 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G021082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G021082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G021082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G021082F01AtanP1 : Rat := ((2517456173778096770241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G021082F01AtanP2 : Rat := ((6337585586893454964474570879245475543198081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G021082F01AtanP3 : Rat := ((15954593962572010969901713929922010983259873314378594902209107521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G021082F01AtanP4 : Rat := ((40164991071199658005986626709227201428464003893570599539125457784874790931105202082561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G021082F01AtanP5 : Rat := ((101113604741933711391918961132312646780689316174716323856196870928691470277706873699228719984087341129867201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G021082F01AtanP6 : Rat := ((254549068510539262977510494149257914608275378922280959178851629479605948466124372722104052231924313770907912874884641839338765441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G021082F01AtanH6_exact : hsum (-q11EdgeS002G021082F01AtanDown ^ 2) 6 0 = q11EdgeS002G021082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G021082F01AtanDown = N3.frac (50174258079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50174258079 : Int) * (50174258079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2517456173778096770241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanDown) = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F01AtanDown ^ 2) = (q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanDown) := pow_two q11EdgeS002G021082F01AtanDown
  have hBridge8 : (q11EdgeS002G021082F01AtanDown ^ 2) = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F01AtanDown ^ 2)) = N3.frac (-2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G021082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G021082F01AtanH5_exact : hsum (-q11EdgeS002G021082F01AtanDown ^ 2) 5 1 = q11EdgeS002G021082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G021082F01AtanDown = N3.frac (50174258079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50174258079 : Int) * (50174258079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2517456173778096770241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanDown) = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F01AtanDown ^ 2) = (q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanDown) := pow_two q11EdgeS002G021082F01AtanDown
  have hBridge8 : (q11EdgeS002G021082F01AtanDown ^ 2) = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F01AtanDown ^ 2)) = N3.frac (-2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2517456173778096770241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F01AtanDown ^ 2)) * q11EdgeS002G021082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082F01AtanDown ^ 2)) * q11EdgeS002G021082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G021082F01AtanDown ^ 2)) * q11EdgeS002G021082F01AtanH6)) = q11EdgeS002G021082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F01AtanDown ^ 2) 5 0 q11EdgeS002G021082F01AtanH6 q11EdgeS002G021082F01AtanH5 q11EdgeS002G021082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5d27c4eb6b82d039 : q11EdgeS002G021082F01AtanH4 = N3.frac (1206866082745174368257797) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G021082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F01AtanH4_exact : hsum (-q11EdgeS002G021082F01AtanDown ^ 2) 4 2 = q11EdgeS002G021082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G021082F01AtanDown = N3.frac (50174258079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50174258079 : Int) * (50174258079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2517456173778096770241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanDown) = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F01AtanDown ^ 2) = (q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanDown) := pow_two q11EdgeS002G021082F01AtanDown
  have hBridge8 : (q11EdgeS002G021082F01AtanDown ^ 2) = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F01AtanDown ^ 2)) = N3.frac (-2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F01AtanH4 = N3.frac (1206866082745174368257797) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5d27c4eb6b82d039
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2517456173778096770241 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-228859652161645160931 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F01AtanDown ^ 2)) * q11EdgeS002G021082F01AtanH5) = N3.frac (-228859652161645160931) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-228859652161645160931 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1206866082745174368257797 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082F01AtanDown ^ 2)) * q11EdgeS002G021082F01AtanH5)) = N3.frac (1206866082745174368257797) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1206866082745174368257797 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1206866082745174368257797 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G021082F01AtanDown ^ 2)) * q11EdgeS002G021082F01AtanH5)) = q11EdgeS002G021082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F01AtanDown ^ 2) 4 1 q11EdgeS002G021082F01AtanH5 q11EdgeS002G021082F01AtanH4 q11EdgeS002G021082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c73573ea0fbb6184 : q11EdgeS002G021082F01AtanH3 = N3.frac (1459138567631290519736684192978949180459225794805) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G021082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F01AtanH3_exact : hsum (-q11EdgeS002G021082F01AtanDown ^ 2) 3 3 = q11EdgeS002G021082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G021082F01AtanDown = N3.frac (50174258079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50174258079 : Int) * (50174258079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2517456173778096770241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanDown) = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F01AtanDown ^ 2) = (q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanDown) := pow_two q11EdgeS002G021082F01AtanDown
  have hBridge8 : (q11EdgeS002G021082F01AtanDown ^ 2) = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F01AtanDown ^ 2)) = N3.frac (-2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F01AtanH3 = N3.frac (1459138567631290519736684192978949180459225794805) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c73573ea0fbb6184
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F01AtanH4 = N3.frac (1206866082745174368257797) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5d27c4eb6b82d039
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2517456173778096770241 : Int) * (1206866082745174368257797 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-337581385658914066714377105333405599529535453 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F01AtanDown ^ 2)) * q11EdgeS002G021082F01AtanH4) = N3.frac (-337581385658914066714377105333405599529535453) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-337581385658914066714377105333405599529535453 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1459138567631290519736684192978949180459225794805 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082F01AtanDown ^ 2)) * q11EdgeS002G021082F01AtanH4)) = N3.frac (1459138567631290519736684192978949180459225794805) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1459138567631290519736684192978949180459225794805 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1459138567631290519736684192978949180459225794805 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G021082F01AtanDown ^ 2)) * q11EdgeS002G021082F01AtanH4)) = q11EdgeS002G021082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F01AtanDown ^ 2) 3 2 q11EdgeS002G021082F01AtanH4 q11EdgeS002G021082F01AtanH3 q11EdgeS002G021082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_597bcda1561e8681 : q11EdgeS002G021082F01AtanH2 = N3.frac (12349562866471284700514705104923908335243767843740582326644272775566348407) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G021082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F01AtanH2_exact : hsum (-q11EdgeS002G021082F01AtanDown ^ 2) 2 4 = q11EdgeS002G021082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G021082F01AtanDown = N3.frac (50174258079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50174258079 : Int) * (50174258079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2517456173778096770241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanDown) = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F01AtanDown ^ 2) = (q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanDown) := pow_two q11EdgeS002G021082F01AtanDown
  have hBridge8 : (q11EdgeS002G021082F01AtanDown ^ 2) = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F01AtanDown ^ 2)) = N3.frac (-2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F01AtanH2 = N3.frac (12349562866471284700514705104923908335243767843740582326644272775566348407) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_597bcda1561e8681
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F01AtanH3 = N3.frac (1459138567631290519736684192978949180459225794805) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c73573ea0fbb6184
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-2517456173778096770241 : Int) * (1459138567631290519736684192978949180459225794805 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-3673317395481121313675480055304255109723886877750076041394126696398005 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F01AtanDown ^ 2)) * q11EdgeS002G021082F01AtanH3) = N3.frac (-3673317395481121313675480055304255109723886877750076041394126696398005) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-3673317395481121313675480055304255109723886877750076041394126696398005 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12349562866471284700514705104923908335243767843740582326644272775566348407 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082F01AtanDown ^ 2)) * q11EdgeS002G021082F01AtanH3)) = N3.frac (12349562866471284700514705104923908335243767843740582326644272775566348407) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12349562866471284700514705104923908335243767843740582326644272775566348407 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12349562866471284700514705104923908335243767843740582326644272775566348407 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G021082F01AtanDown ^ 2)) * q11EdgeS002G021082F01AtanH3)) = q11EdgeS002G021082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F01AtanDown ^ 2) 2 3 q11EdgeS002G021082F01AtanH3 q11EdgeS002G021082F01AtanH2 q11EdgeS002G021082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_03329534f92dcece : q11EdgeS002G021082F01AtanH1 = N3.frac (74666277807386876287695237636281206626915718007723688318488065813525986938438441510505394536711899) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G021082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F01AtanH1_exact : hsum (-q11EdgeS002G021082F01AtanDown ^ 2) 1 5 = q11EdgeS002G021082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G021082F01AtanDown = N3.frac (50174258079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50174258079 : Int) * (50174258079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2517456173778096770241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanDown) = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F01AtanDown ^ 2) = (q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanDown) := pow_two q11EdgeS002G021082F01AtanDown
  have hBridge8 : (q11EdgeS002G021082F01AtanDown ^ 2) = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F01AtanDown ^ 2)) = N3.frac (-2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F01AtanH1 = N3.frac (74666277807386876287695237636281206626915718007723688318488065813525986938438441510505394536711899) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_03329534f92dcece
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F01AtanH2 = N3.frac (12349562866471284700514705104923908335243767843740582326644272775566348407) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_597bcda1561e8681
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-2517456173778096770241 : Int) * (12349562866471284700514705104923908335243767843740582326644272775566348407 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-31089483281658865376840693217705794726313424919719543219463486750567821294659246766092835356087 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F01AtanDown ^ 2)) * q11EdgeS002G021082F01AtanH2) = N3.frac (-31089483281658865376840693217705794726313424919719543219463486750567821294659246766092835356087) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-31089483281658865376840693217705794726313424919719543219463486750567821294659246766092835356087 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74666277807386876287695237636281206626915718007723688318488065813525986938438441510505394536711899 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082F01AtanDown ^ 2)) * q11EdgeS002G021082F01AtanH2)) = N3.frac (74666277807386876287695237636281206626915718007723688318488065813525986938438441510505394536711899) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74666277807386876287695237636281206626915718007723688318488065813525986938438441510505394536711899 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74666277807386876287695237636281206626915718007723688318488065813525986938438441510505394536711899 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G021082F01AtanDown ^ 2)) * q11EdgeS002G021082F01AtanH2)) = q11EdgeS002G021082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F01AtanDown ^ 2) 1 4 q11EdgeS002G021082F01AtanH2 q11EdgeS002G021082F01AtanH1 q11EdgeS002G021082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a63b6ea41dfb4747 : q11EdgeS002G021082F01AtanH0 = N3.frac (90316089372362055109184674125618221086632594456953582700114133113495315114958809531314239980517634874183035851674224335607) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G021082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F01AtanH0_exact : hsum (-q11EdgeS002G021082F01AtanDown ^ 2) 0 6 = q11EdgeS002G021082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G021082F01AtanDown = N3.frac (50174258079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50174258079 : Int) * (50174258079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2517456173778096770241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanDown) = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G021082F01AtanDown ^ 2) = (q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanDown) := pow_two q11EdgeS002G021082F01AtanDown
  have hBridge8 : (q11EdgeS002G021082F01AtanDown ^ 2) = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G021082F01AtanDown ^ 2)) = N3.frac (-2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G021082F01AtanH0 = N3.frac (90316089372362055109184674125618221086632594456953582700114133113495315114958809531314239980517634874183035851674224335607) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a63b6ea41dfb4747
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G021082F01AtanH1 = N3.frac (74666277807386876287695237636281206626915718007723688318488065813525986938438441510505394536711899) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_03329534f92dcece
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-2517456173778096770241 : Int) * (74666277807386876287695237636281206626915718007723688318488065813525986938438441510505394536711899 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-62656360679745528772496894487194514907108292069240248958944365427351655630632280723347384287189226073575167371937932553 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G021082F01AtanDown ^ 2)) * q11EdgeS002G021082F01AtanH1) = N3.frac (-62656360679745528772496894487194514907108292069240248958944365427351655630632280723347384287189226073575167371937932553) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-62656360679745528772496894487194514907108292069240248958944365427351655630632280723347384287189226073575167371937932553 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90316089372362055109184674125618221086632594456953582700114133113495315114958809531314239980517634874183035851674224335607 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082F01AtanDown ^ 2)) * q11EdgeS002G021082F01AtanH1)) = N3.frac (90316089372362055109184674125618221086632594456953582700114133113495315114958809531314239980517634874183035851674224335607) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90316089372362055109184674125618221086632594456953582700114133113495315114958809531314239980517634874183035851674224335607 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90316089372362055109184674125618221086632594456953582700114133113495315114958809531314239980517634874183035851674224335607 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G021082F01AtanDown ^ 2)) * q11EdgeS002G021082F01AtanH1)) = q11EdgeS002G021082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G021082F01AtanDown ^ 2) 0 5 q11EdgeS002G021082F01AtanH1 q11EdgeS002G021082F01AtanH0 q11EdgeS002G021082F01AtanH1_exact hBridge33
theorem q11EdgeS002G021082F01AtanP0_exact : (q11EdgeS002G021082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G021082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G021082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G021082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8b5517398477d994 : q11EdgeS002G021082F01AtanP1 = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G021082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F01AtanP1_exact : (q11EdgeS002G021082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G021082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G021082F01AtanP1 = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8b5517398477d994
  have hBridge2 : q11EdgeS002G021082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G021082F01AtanDown = N3.frac (50174258079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50174258079 : Int) * (50174258079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2517456173778096770241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanDown) = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F01AtanDown ^ 2) = (q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanDown) := pow_two q11EdgeS002G021082F01AtanDown
  have hBridge10 : (q11EdgeS002G021082F01AtanDown ^ 2) = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2517456173778096770241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2517456173778096770241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F01AtanP0 * (q11EdgeS002G021082F01AtanDown ^ 2)) = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2517456173778096770241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2517456173778096770241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F01AtanP0 * (q11EdgeS002G021082F01AtanDown ^ 2)) = q11EdgeS002G021082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F01AtanDown ^ 2) 0 q11EdgeS002G021082F01AtanP0 q11EdgeS002G021082F01AtanP1 q11EdgeS002G021082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6571ec36f63fef9f : q11EdgeS002G021082F01AtanP2 = N3.frac (6337585586893454964474570879245475543198081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G021082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F01AtanP2_exact : (q11EdgeS002G021082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G021082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G021082F01AtanP2 = N3.frac (6337585586893454964474570879245475543198081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6571ec36f63fef9f
  have hBridge2 : q11EdgeS002G021082F01AtanP1 = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8b5517398477d994
  have hBridge3 : q11EdgeS002G021082F01AtanDown = N3.frac (50174258079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50174258079 : Int) * (50174258079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2517456173778096770241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanDown) = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F01AtanDown ^ 2) = (q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanDown) := pow_two q11EdgeS002G021082F01AtanDown
  have hBridge10 : (q11EdgeS002G021082F01AtanDown ^ 2) = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2517456173778096770241 : Int) * (2517456173778096770241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6337585586893454964474570879245475543198081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F01AtanP1 * (q11EdgeS002G021082F01AtanDown ^ 2)) = N3.frac (6337585586893454964474570879245475543198081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6337585586893454964474570879245475543198081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6337585586893454964474570879245475543198081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F01AtanP1 * (q11EdgeS002G021082F01AtanDown ^ 2)) = q11EdgeS002G021082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F01AtanDown ^ 2) 1 q11EdgeS002G021082F01AtanP1 q11EdgeS002G021082F01AtanP2 q11EdgeS002G021082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_af70d6c2500a1ce9 : q11EdgeS002G021082F01AtanP3 = N3.frac (15954593962572010969901713929922010983259873314378594902209107521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G021082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F01AtanP3_exact : (q11EdgeS002G021082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G021082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G021082F01AtanP3 = N3.frac (15954593962572010969901713929922010983259873314378594902209107521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_af70d6c2500a1ce9
  have hBridge2 : q11EdgeS002G021082F01AtanP2 = N3.frac (6337585586893454964474570879245475543198081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6571ec36f63fef9f
  have hBridge3 : q11EdgeS002G021082F01AtanDown = N3.frac (50174258079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50174258079 : Int) * (50174258079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2517456173778096770241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanDown) = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F01AtanDown ^ 2) = (q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanDown) := pow_two q11EdgeS002G021082F01AtanDown
  have hBridge10 : (q11EdgeS002G021082F01AtanDown ^ 2) = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6337585586893454964474570879245475543198081 : Int) * (2517456173778096770241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (15954593962572010969901713929922010983259873314378594902209107521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F01AtanP2 * (q11EdgeS002G021082F01AtanDown ^ 2)) = N3.frac (15954593962572010969901713929922010983259873314378594902209107521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15954593962572010969901713929922010983259873314378594902209107521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (15954593962572010969901713929922010983259873314378594902209107521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F01AtanP2 * (q11EdgeS002G021082F01AtanDown ^ 2)) = q11EdgeS002G021082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F01AtanDown ^ 2) 2 q11EdgeS002G021082F01AtanP2 q11EdgeS002G021082F01AtanP3 q11EdgeS002G021082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ccfbdb20475f7daf : q11EdgeS002G021082F01AtanP4 = N3.frac (40164991071199658005986626709227201428464003893570599539125457784874790931105202082561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G021082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F01AtanP4_exact : (q11EdgeS002G021082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G021082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G021082F01AtanP4 = N3.frac (40164991071199658005986626709227201428464003893570599539125457784874790931105202082561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ccfbdb20475f7daf
  have hBridge2 : q11EdgeS002G021082F01AtanP3 = N3.frac (15954593962572010969901713929922010983259873314378594902209107521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_af70d6c2500a1ce9
  have hBridge3 : q11EdgeS002G021082F01AtanDown = N3.frac (50174258079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50174258079 : Int) * (50174258079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2517456173778096770241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanDown) = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F01AtanDown ^ 2) = (q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanDown) := pow_two q11EdgeS002G021082F01AtanDown
  have hBridge10 : (q11EdgeS002G021082F01AtanDown ^ 2) = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15954593962572010969901713929922010983259873314378594902209107521 : Int) * (2517456173778096770241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (40164991071199658005986626709227201428464003893570599539125457784874790931105202082561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F01AtanP3 * (q11EdgeS002G021082F01AtanDown ^ 2)) = N3.frac (40164991071199658005986626709227201428464003893570599539125457784874790931105202082561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40164991071199658005986626709227201428464003893570599539125457784874790931105202082561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (40164991071199658005986626709227201428464003893570599539125457784874790931105202082561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F01AtanP3 * (q11EdgeS002G021082F01AtanDown ^ 2)) = q11EdgeS002G021082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F01AtanDown ^ 2) 3 q11EdgeS002G021082F01AtanP3 q11EdgeS002G021082F01AtanP4 q11EdgeS002G021082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3c3d0751876a75cd : q11EdgeS002G021082F01AtanP5 = N3.frac (101113604741933711391918961132312646780689316174716323856196870928691470277706873699228719984087341129867201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G021082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F01AtanP5_exact : (q11EdgeS002G021082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G021082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G021082F01AtanP5 = N3.frac (101113604741933711391918961132312646780689316174716323856196870928691470277706873699228719984087341129867201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c3d0751876a75cd
  have hBridge2 : q11EdgeS002G021082F01AtanP4 = N3.frac (40164991071199658005986626709227201428464003893570599539125457784874790931105202082561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ccfbdb20475f7daf
  have hBridge3 : q11EdgeS002G021082F01AtanDown = N3.frac (50174258079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50174258079 : Int) * (50174258079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2517456173778096770241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanDown) = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F01AtanDown ^ 2) = (q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanDown) := pow_two q11EdgeS002G021082F01AtanDown
  have hBridge10 : (q11EdgeS002G021082F01AtanDown ^ 2) = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40164991071199658005986626709227201428464003893570599539125457784874790931105202082561 : Int) * (2517456173778096770241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (101113604741933711391918961132312646780689316174716323856196870928691470277706873699228719984087341129867201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F01AtanP4 * (q11EdgeS002G021082F01AtanDown ^ 2)) = N3.frac (101113604741933711391918961132312646780689316174716323856196870928691470277706873699228719984087341129867201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (101113604741933711391918961132312646780689316174716323856196870928691470277706873699228719984087341129867201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (101113604741933711391918961132312646780689316174716323856196870928691470277706873699228719984087341129867201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F01AtanP4 * (q11EdgeS002G021082F01AtanDown ^ 2)) = q11EdgeS002G021082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F01AtanDown ^ 2) 4 q11EdgeS002G021082F01AtanP4 q11EdgeS002G021082F01AtanP5 q11EdgeS002G021082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ac942251338e6b51 : q11EdgeS002G021082F01AtanP6 = N3.frac (254549068510539262977510494149257914608275378922280959178851629479605948466124372722104052231924313770907912874884641839338765441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G021082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F01AtanP6_exact : (q11EdgeS002G021082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G021082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G021082F01AtanP6 = N3.frac (254549068510539262977510494149257914608275378922280959178851629479605948466124372722104052231924313770907912874884641839338765441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ac942251338e6b51
  have hBridge2 : q11EdgeS002G021082F01AtanP5 = N3.frac (101113604741933711391918961132312646780689316174716323856196870928691470277706873699228719984087341129867201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c3d0751876a75cd
  have hBridge3 : q11EdgeS002G021082F01AtanDown = N3.frac (50174258079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50174258079 : Int) * (50174258079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2517456173778096770241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanDown) = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G021082F01AtanDown ^ 2) = (q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanDown) := pow_two q11EdgeS002G021082F01AtanDown
  have hBridge10 : (q11EdgeS002G021082F01AtanDown ^ 2) = N3.frac (2517456173778096770241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (101113604741933711391918961132312646780689316174716323856196870928691470277706873699228719984087341129867201 : Int) * (2517456173778096770241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (254549068510539262977510494149257914608275378922280959178851629479605948466124372722104052231924313770907912874884641839338765441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G021082F01AtanP5 * (q11EdgeS002G021082F01AtanDown ^ 2)) = N3.frac (254549068510539262977510494149257914608275378922280959178851629479605948466124372722104052231924313770907912874884641839338765441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (254549068510539262977510494149257914608275378922280959178851629479605948466124372722104052231924313770907912874884641839338765441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (254549068510539262977510494149257914608275378922280959178851629479605948466124372722104052231924313770907912874884641839338765441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G021082F01AtanP5 * (q11EdgeS002G021082F01AtanDown ^ 2)) = q11EdgeS002G021082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G021082F01AtanDown ^ 2) 5 q11EdgeS002G021082F01AtanP5 q11EdgeS002G021082F01AtanP6 q11EdgeS002G021082F01AtanP5_exact hBridge19
def q11EdgeS002G021082F01AtanSeries : QI := ⟨((71217887853165173289779921956162320683229592456247360706613465109538978023801936264021216552202545312913162526866388659684045406161818915199452824318376124099 : Rat) / (455 * 2 ^ 520)), ((71217887854585569774200444426620385269509788571661003633752740563542815483547070750344542698760177200765603894082763648899796610518867734166042030351355502909 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS002G021082F01AtanShifted : QI := ⟨((71217887853165173289779921956162320683229592456247360706613465109538978023801936264021216552202545312913162526866388659684045406161818915199452824318376124099 : Rat) / (455 * 2 ^ 520)), ((71217887854585569774200444426620385269509788571661003633752740563542815483547070750344542698760177200765603894082763648899796610518867734166042030351355502909 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS002G021082F01AtanPositive : QI := ⟨((45432279071426000283132902110916766230660428972806911056960880605897984999414428016695948547782572977826887498616893741723633820862755151431450561958408787643355057828218743 : Rat) / (8678436279296875 * 2 ^ 520)), ((45432279071453092196207953033479491929838592659070352671336629394882605043415651326616200041573628001919406361502727091819428989902764808241902364543679803976874096165566601 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS002G021082F01AtanValue : QI := ⟨((838484676061 : Rat) / 549755813888), ((419242338031 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_75a472e935506de0 : q11EdgeS002G021082F01AtanSeries.lo = N3.frac (71217887853165173289779921956162320683229592456247360706613465109538978023801936264021216552202545312913162526866388659684045406161818915199452824318376124099) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_419071dcf3fac7b6 : q11EdgeS002G021082F01AtanSeries.hi = N3.frac (71217887854585569774200444426620385269509788571661003633752740563542815483547070750344542698760177200765603894082763648899796610518867734166042030351355502909) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F01AtanSeries_exact : atser q11EdgeS002G021082F01AtanRatio = q11EdgeS002G021082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G021082F01AtanRatio q11EdgeS002G021082F01AtanDown q11EdgeS002G021082F01AtanUp q11EdgeS002G021082F01AtanH0 q11EdgeS002G021082F01AtanP6 q11EdgeS002G021082F01AtanSeries
    q11EdgeS002G021082F01AtanDown_exact q11EdgeS002G021082F01AtanUp_exact q11EdgeS002G021082F01AtanH0_exact q11EdgeS002G021082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F01AtanDown = N3.frac (50174258079) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G021082F01AtanUp = N3.frac (1567945565) (34359738368) := rfl
  have hBridge6 : q11EdgeS002G021082F01AtanH0 = N3.frac (90316089372362055109184674125618221086632594456953582700114133113495315114958809531314239980517634874183035851674224335607) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a63b6ea41dfb4747
  have hBridge7 : q11EdgeS002G021082F01AtanP6 = N3.frac (254549068510539262977510494149257914608275378922280959178851629479605948466124372722104052231924313770907912874884641839338765441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ac942251338e6b51
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (50174258079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50174258079 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G021082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (50174258079 : Int) * (90316089372362055109184674125618221086632594456953582700114133113495315114958809531314239980517634874183035851674224335607 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (4531542776854922882875052362850282290225583611336533914519196177591873738335372862878765708830231744187950335105612096046887927118953 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanH0) = N3.frac (4531542776854922882875052362850282290225583611336533914519196177591873738335372862878765708830231744187950335105612096046887927118953) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (50174258079 : Int) * (254549068510539262977510494149257914608275378922280959178851629479605948466124372722104052231924313770907912874884641839338765441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (12771810657216849112096061506375686153888953051148041729187365576359433325562898465870836464576266481936507302727708857000464471945980247839 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanP6) = N3.frac (12771810657216849112096061506375686153888953051148041729187365576359433325562898465870836464576266481936507302727708857000464471945980247839) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (12771810657216849112096061506375686153888953051148041729187365576359433325562898465870836464576266481936507302727708857000464471945980247839 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (12771810657216849112096061506375686153888953051148041729187365576359433325562898465870836464576266481936507302727708857000464471945980247839 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanP6) / (13 : Rat)) = N3.frac (12771810657216849112096061506375686153888953051148041729187365576359433325562898465870836464576266481936507302727708857000464471945980247839) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((4531542776854922882875052362850282290225583611336533914519196177591873738335372862878765708830231744187950335105612096046887927118953 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (12771810657216849112096061506375686153888953051148041729187365576359433325562898465870836464576266481936507302727708857000464471945980247839 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (71217887853165173289779921956162320683229592456247360706613465109538978023801936264021216552202545312913162526866388659684045406161818915199452824318376124099 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanH0) - ((q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanP6) / (13 : Rat))) = N3.frac (71217887853165173289779921956162320683229592456247360706613465109538978023801936264021216552202545312913162526866388659684045406161818915199452824318376124099) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((4531542776854922882875052362850282290225583611336533914519196177591873738335372862878765708830231744187950335105612096046887927118953 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (12771810657216849112096061506375686153888953051148041729187365576359433325562898465870836464576266481936507302727708857000464471945980247839 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (71217887853165174183806667961341758529953897902545391478840178689901899066917526609181549341605437923871715047205042395239556597101438905231965860536993472829 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanH0) + ((q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanP6) / (13 : Rat))) = N3.frac (71217887853165174183806667961341758529953897902545391478840178689901899066917526609181549341605437923871715047205042395239556597101438905231965860536993472829) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1567945565 : Int) * 1099511627776 - (50174258079 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G021082F01AtanUp - q11EdgeS002G021082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((71217887853165174183806667961341758529953897902545391478840178689901899066917526609181549341605437923871715047205042395239556597101438905231965860536993472829 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (71217887854585569774200444426620385269509788571661003633752740563542815483547070750344542698760177200765603894082763648899796610518867734166042030351355502909 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanH0) + ((q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G021082F01AtanUp - q11EdgeS002G021082F01AtanDown)) = N3.frac (71217887854585569774200444426620385269509788571661003633752740563542815483547070750344542698760177200765603894082763648899796610518867734166042030351355502909) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G021082F01AtanSeries.lo = N3.frac (71217887853165173289779921956162320683229592456247360706613465109538978023801936264021216552202545312913162526866388659684045406161818915199452824318376124099) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75a472e935506de0
  have hBridge52 : q11EdgeS002G021082F01AtanSeries.hi = N3.frac (71217887854585569774200444426620385269509788571661003633752740563542815483547070750344542698760177200765603894082763648899796610518867734166042030351355502909) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_419071dcf3fac7b6
  have hInt53 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (71217887853165173289779921956162320683229592456247360706613465109538978023801936264021216552202545312913162526866388659684045406161818915199452824318376124099 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (71217887853165173289779921956162320683229592456247360706613465109538978023801936264021216552202545312913162526866388659684045406161818915199452824318376124099 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanH0) - ((q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanP6) / (13 : Rat))) = q11EdgeS002G021082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (71217887854585569774200444426620385269509788571661003633752740563542815483547070750344542698760177200765603894082763648899796610518867734166042030351355502909 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (71217887854585569774200444426620385269509788571661003633752740563542815483547070750344542698760177200765603894082763648899796610518867734166042030351355502909 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanH0) + ((q11EdgeS002G021082F01AtanDown * q11EdgeS002G021082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G021082F01AtanUp - q11EdgeS002G021082F01AtanDown)) = q11EdgeS002G021082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7c0cc175ef154c9d : q11EdgeS002G021082F01AtanShifted.lo = N3.frac (71217887853165173289779921956162320683229592456247360706613465109538978023801936264021216552202545312913162526866388659684045406161818915199452824318376124099) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_70fc29bf8b93e7c3 : q11EdgeS002G021082F01AtanShifted.hi = N3.frac (71217887854585569774200444426620385269509788571661003633752740563542815483547070750344542698760177200765603894082763648899796610518867734166042030351355502909) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F01AtanShifted_exact : atanS q11EdgeS002G021082F01AtanReduced = q11EdgeS002G021082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G021082F01AtanReduced q11EdgeS002G021082F01AtanRatio q11EdgeS002G021082F01AtanIndex q11EdgeS002G021082F01AtanSeries q11EdgeS002G021082F01AtanShifted
    q11EdgeS002G021082F01AtanIndex_exact q11EdgeS002G021082F01AtanRatio_exact q11EdgeS002G021082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F01AtanSeries.lo = N3.frac (71217887853165173289779921956162320683229592456247360706613465109538978023801936264021216552202545312913162526866388659684045406161818915199452824318376124099) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75a472e935506de0
  have hBridge5 : q11EdgeS002G021082F01AtanSeries.hi = N3.frac (71217887854585569774200444426620385269509788571661003633752740563542815483547070750344542698760177200765603894082763648899796610518867734166042030351355502909) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_419071dcf3fac7b6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (71217887853165173289779921956162320683229592456247360706613465109538978023801936264021216552202545312913162526866388659684045406161818915199452824318376124099 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (71217887853165173289779921956162320683229592456247360706613465109538978023801936264021216552202545312913162526866388659684045406161818915199452824318376124099 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G021082F01AtanSeries.lo) = N3.frac (71217887853165173289779921956162320683229592456247360706613465109538978023801936264021216552202545312913162526866388659684045406161818915199452824318376124099) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (71217887854585569774200444426620385269509788571661003633752740563542815483547070750344542698760177200765603894082763648899796610518867734166042030351355502909 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (71217887854585569774200444426620385269509788571661003633752740563542815483547070750344542698760177200765603894082763648899796610518867734166042030351355502909 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G021082F01AtanSeries.hi) = N3.frac (71217887854585569774200444426620385269509788571661003633752740563542815483547070750344542698760177200765603894082763648899796610518867734166042030351355502909) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G021082F01AtanShifted.lo = N3.frac (71217887853165173289779921956162320683229592456247360706613465109538978023801936264021216552202545312913162526866388659684045406161818915199452824318376124099) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c0cc175ef154c9d
  have hBridge17 : q11EdgeS002G021082F01AtanShifted.hi = N3.frac (71217887854585569774200444426620385269509788571661003633752740563542815483547070750344542698760177200765603894082763648899796610518867734166042030351355502909) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70fc29bf8b93e7c3
  have hInt18 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (71217887853165173289779921956162320683229592456247360706613465109538978023801936264021216552202545312913162526866388659684045406161818915199452824318376124099 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (71217887853165173289779921956162320683229592456247360706613465109538978023801936264021216552202545312913162526866388659684045406161818915199452824318376124099 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G021082F01AtanSeries.lo) = q11EdgeS002G021082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (71217887854585569774200444426620385269509788571661003633752740563542815483547070750344542698760177200765603894082763648899796610518867734166042030351355502909 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (71217887854585569774200444426620385269509788571661003633752740563542815483547070750344542698760177200765603894082763648899796610518867734166042030351355502909 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G021082F01AtanSeries.hi) = q11EdgeS002G021082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G021082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6acfb1ff22b686ea : q11EdgeS002G021082F01AtanPositive.lo = N3.frac (45432279071426000283132902110916766230660428972806911056960880605897984999414428016695948547782572977826887498616893741723633820862755151431450561958408787643355057828218743) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_959d9651c744016d : q11EdgeS002G021082F01AtanPositive.hi = N3.frac (45432279071453092196207953033479491929838592659070352671336629394882605043415651326616200041573628001919406361502727091819428989902764808241902364543679803976874096165566601) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G021082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G021082F01AtanPositive_exact : atanP q11EdgeS002G021082F01AtanMagnitude = q11EdgeS002G021082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G021082F01AtanMagnitude q11EdgeS002G021082F01AtanReduced q11EdgeS002G021082F01AtanShifted q11EdgeS002G021082F01AtanPositive
    q11EdgeS002G021082F01AtanReduced_exact q11EdgeS002G021082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F01AtanMagnitude = N3.frac (19573068472609024461421) (893182176650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt7 : (1 : Int) * 893182176650000000000 < (19573068472609024461421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18679886295959024461420 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G021082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G021082F01AtanShifted.lo = N3.frac (71217887853165173289779921956162320683229592456247360706613465109538978023801936264021216552202545312913162526866388659684045406161818915199452824318376124099) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c0cc175ef154c9d
  have hBridge24 : q11EdgeS002G021082F01AtanShifted.hi = N3.frac (71217887854585569774200444426620385269509788571661003633752740563542815483547070750344542698760177200765603894082763648899796610518867734166042030351355502909) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70fc29bf8b93e7c3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (71217887854585569774200444426620385269509788571661003633752740563542815483547070750344542698760177200765603894082763648899796610518867734166042030351355502909 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (45432279071426000283132902110916766230660428972806911056960880605897984999414428016695948547782572977826887498616893741723633820862755151431450561958408787643355057828218743 : Int) * 100000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082F01AtanShifted.hi) = N3.frac (45432279071426000283132902110916766230660428972806911056960880605897984999414428016695948547782572977826887498616893741723633820862755151431450561958408787643355057828218743) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (71217887853165173289779921956162320683229592456247360706613465109538978023801936264021216552202545312913162526866388659684045406161818915199452824318376124099 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (45432279071453092196207953033479491929838592659070352671336629394882605043415651326616200041573628001919406361502727091819428989902764808241902364543679803976874096165566601 : Int) * 200000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082F01AtanShifted.lo) = N3.frac (45432279071453092196207953033479491929838592659070352671336629394882605043415651326616200041573628001919406361502727091819428989902764808241902364543679803976874096165566601) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G021082F01AtanPositive.lo = N3.frac (45432279071426000283132902110916766230660428972806911056960880605897984999414428016695948547782572977826887498616893741723633820862755151431450561958408787643355057828218743) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6acfb1ff22b686ea
  have hBridge46 : q11EdgeS002G021082F01AtanPositive.hi = N3.frac (45432279071453092196207953033479491929838592659070352671336629394882605043415651326616200041573628001919406361502727091819428989902764808241902364543679803976874096165566601) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_959d9651c744016d
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (45432279071426000283132902110916766230660428972806911056960880605897984999414428016695948547782572977826887498616893741723633820862755151431450561958408787643355057828218743 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (45432279071426000283132902110916766230660428972806911056960880605897984999414428016695948547782572977826887498616893741723633820862755151431450561958408787643355057828218743 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G021082F01AtanShifted.hi) = q11EdgeS002G021082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (45432279071453092196207953033479491929838592659070352671336629394882605043415651326616200041573628001919406361502727091819428989902764808241902364543679803976874096165566601 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (45432279071453092196207953033479491929838592659070352671336629394882605043415651326616200041573628001919406361502727091819428989902764808241902364543679803976874096165566601 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G021082F01AtanShifted.lo) = q11EdgeS002G021082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G021082F01AtanValue_exact : atanI q11EdgeS002G021082F01AtanArgument = q11EdgeS002G021082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G021082F01AtanArgument q11EdgeS002G021082F01AtanMagnitude q11EdgeS002G021082F01AtanPositive q11EdgeS002G021082F01AtanValue
    q11EdgeS002G021082F01AtanMagnitude_exact q11EdgeS002G021082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F01AtanArgument = N3.frac (19573068472609024461421) (893182176650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (893182176650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 893182176649999999999 rfl
  have hInt7 : (0 : Int) * 893182176650000000000 ≤ (19573068472609024461421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19573068472609024461421 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G021082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G021082F01AtanPositive.lo = N3.frac (45432279071426000283132902110916766230660428972806911056960880605897984999414428016695948547782572977826887498616893741723633820862755151431450561958408787643355057828218743) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6acfb1ff22b686ea
  have hBridge10 : q11EdgeS002G021082F01AtanPositive.hi = N3.frac (45432279071453092196207953033479491929838592659070352671336629394882605043415651326616200041573628001919406361502727091819428989902764808241902364543679803976874096165566601) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_959d9651c744016d
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1676969352122 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (45432279071426000283132902110916766230660428972806911056960880605897984999414428016695948547782572977826887498616893741723633820862755151431450561958408787643355057828218743 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8021140939806061015612741828242222934430447028814943772293163059632550220150472649713501869733492422881201502213215965703515745640275064457722663239599382627401502522605568 rfl
  have hInt13 : (45432279071426000283132902110916766230660428972806911056960880605897984999414428016695948547782572977826887498616893741723633820862755151431450561958408787643355057828218743 : Int) * 1099511627776 < ((1676969352122 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21766713592048830001507284412888929350740995590176945812004788390042267327132065799724255970432235407191867323347580680480361288927282012327566937823722217372598497477394431 rfl
  have hBridge14 : (rdn q11EdgeS002G021082F01AtanPositive.lo) = N3.frac (1676969352122) 1099511627776 := root129_rdn_cert (1676969352122 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1676969352124 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (45432279071453092196207953033479491929838592659070352671336629394882605043415651326616200041573628001919406361502727091819428989902764808241902364543679803976874096165566601 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8021159852666307519525774553881530767348264992039887263335534418619518298558182885774210797916076748395312290747451163777735741491703738197173273157678935210893466849509375 rfl
  have hInt17 : (45432279071453092196207953033479491929838592659070352671336629394882605043415651326616200041573628001919406361502727091819428989902764808241902364543679803976874096165566601 : Int) * 1099511627776 ≤ (1676969352124 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21766694679188583497594251687249621517823177626952002320962417031055299248724355563663547042249651081677756534813345482406141293075853338588116327905642664789106533150490624 rfl
  have hBridge18 : (rup q11EdgeS002G021082F01AtanPositive.hi) = N3.frac (1676969352124) 1099511627776 := root129_rup_cert (1676969352124 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G021082F01AtanValue.lo = N3.frac (838484676061) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G021082F01AtanValue.hi = N3.frac (419242338031) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1676969352122 : Int) * 549755813888 = (838484676061 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G021082F01AtanPositive.lo) = q11EdgeS002G021082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1676969352124 : Int) * 274877906944 = (419242338031 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G021082F01AtanPositive.hi) = q11EdgeS002G021082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G021082F01 : EV := ⟨⟨((1836557008957 : Rat) / 1099511627776), ((918278504481 : Rat) / 549755813888)⟩, ⟨((1494995057743 : Rat) / 1099511627776), ((93437191109 : Rat) / 68719476736)⟩, ⟨((838484676061 : Rat) / 549755813888), ((419242338031 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G021082F01AtU_exact : edge q11EdgeS002G021082F01U q11EdgeS002G021082Y = q11EdgeS002G021082F01 := by
  refine q11Edge082_exact q11EdgeS002G021082F01U q11EdgeS002G021082Y q11EdgeS002G021082F01LogArgument q11EdgeS002G021082F01AtanArgument q11EdgeS002G021082F01LogValue q11EdgeS002G021082F01AtanValue q11EdgeS002G021082F01
    q11EdgeS002G021082F01LogArgument_exact q11EdgeS002G021082F01AtanArgument_exact q11EdgeS002G021082F01LogValue_exact q11EdgeS002G021082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G021082F01U = N3.frac (19573068472609024461421) (5030425598317546645000) := rfl
  have hBridge5 : q11EdgeS002G021082Y = N3.frac (178636435330000000) (1006085119663509329) := rfl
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
  have hInt17 : 0 < (5030425598317546645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5030425598317546644999 rfl
  have hInt18 : (0 : Int) * 5030425598317546645000 ≤ (19573068472609024461421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19573068472609024461421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G021082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006085119663509329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006085119663509328 rfl
  have hInt22 : (0 : Int) * 1006085119663509329 ≤ (178636435330000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178636435330000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G021082F01LogValue.lo = N3.frac (1494995057743) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G021082F01LogValue.hi = N3.frac (93437191109) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1494995057743 : Int) * (1099511627776 : Int) = (1494995057743 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F01LogValue.lo) = N3.frac (1494995057743) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (93437191109 : Int) * (68719476736 : Int) = (93437191109 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F01LogValue.hi) = N3.frac (93437191109) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G021082F01AtanValue.lo = N3.frac (838484676061) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G021082F01AtanValue.hi = N3.frac (419242338031) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1494995057743 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (395483429967 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F01LogValue.lo) - (1 : Rat)) = N3.frac (395483429967) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5531011438012184438586757611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19573068472609024461421 : Int) * (395483429967 : Int) * (5531011438012184438586757611520000 : Int) = (7740824254526366783360581946803107 : Int) * 5030425598317546645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F01LogValue.lo) - (1 : Rat))) = N3.frac (7740824254526366783360581946803107) (5531011438012184438586757611520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4321102685947019092645904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (178636435330000000 : Int) * (838484676061 : Int) * (4321102685947019092645904384 : Int) = (1170186825080990825274453125 : Int) * 1006085119663509329 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G021082Y * q11EdgeS002G021082F01AtanValue.lo) = N3.frac (1170186825080990825274453125) (4321102685947019092645904384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5531011438012184438586757611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4321102685947019092645904384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5531011438012184438586757611520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7740824254526366783360581946803107 : Int) * 4321102685947019092645904384 + (1170186825080990825274453125 : Int) * 5531011438012184438586757611520000) * (5531011438012184438586757611520000 : Int) = (9238663390630035039711881946803107 : Int) * 5531011438012184438586757611520000 * 4321102685947019092645904384 := rfl
  have hBridge57 : ((q11EdgeS002G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F01AtanValue.lo)) = N3.frac (9238663390630035039711881946803107) (5531011438012184438586757611520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((93437191109 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (24717714373 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F01LogValue.hi) - (1 : Rat)) = N3.frac (24717714373) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5030425598317546645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (345688214875761527411672350720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19573068472609024461421 : Int) * (24717714373 : Int) * (345688214875761527411672350720000 : Int) = (483801515909121240739574435704033 : Int) * 5030425598317546645000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS002G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F01LogValue.hi) - (1 : Rat))) = N3.frac (483801515909121240739574435704033) (345688214875761527411672350720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006085119663509329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2160551342973509546322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (178636435330000000 : Int) * (419242338031 : Int) * (2160551342973509546322952192 : Int) = (585093412541193211212734375 : Int) * 1006085119663509329 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G021082Y * q11EdgeS002G021082F01AtanValue.hi) = N3.frac (585093412541193211212734375) (2160551342973509546322952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (345688214875761527411672350720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2160551342973509546322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (345688214875761527411672350720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((483801515909121240739574435704033 : Int) * 2160551342973509546322952192 + (585093412541193211212734375 : Int) * 345688214875761527411672350720000) * (345688214875761527411672350720000 : Int) = (577416461915712154533611935704033 : Int) * 345688214875761527411672350720000 * 2160551342973509546322952192 := rfl
  have hBridge77 : ((q11EdgeS002G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F01AtanValue.hi)) = N3.frac (577416461915712154533611935704033) (345688214875761527411672350720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5531011438012184438586757611520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1836557008957 : Int) * 5531011438012184438586757611520000 ≤ (9238663390630035039711881946803107 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3556306456812306215907450559660032 rfl
  have hInt80 : (9238663390630035039711881946803107 : Int) * 1099511627776 < ((1836557008957 : Int)+1) * 5531011438012184438586757611520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1974704981199878222679307051859967 rfl
  have hBridge81 : (rdn ((q11EdgeS002G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F01AtanValue.lo))) = N3.frac (1836557008957) 1099511627776 := root129_rdn_cert (1836557008957 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (345688214875761527411672350720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1836557008962 : Int)-1) * 345688214875761527411672350720000 < (577416461915712154533611935704033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307325341221932973376601596100607 rfl
  have hInt84 : (577416461915712154533611935704033 : Int) * 1099511627776 ≤ (1836557008962 : Int) * 345688214875761527411672350720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38362873653828554035070754619392 rfl
  have hBridge85 : (rup ((q11EdgeS002G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F01AtanValue.hi))) = N3.frac (1836557008962) 1099511627776 := root129_rup_cert (1836557008962 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G021082F01.g.lo = N3.frac (1836557008957) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1836557008957 : Int) * 1099511627776 = (1836557008957 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F01AtanValue.lo))) = q11EdgeS002G021082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G021082F01.g.hi = N3.frac (918278504481) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1836557008962 : Int) * 549755813888 = (918278504481 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G021082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G021082Y * q11EdgeS002G021082F01AtanValue.hi))) = q11EdgeS002G021082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G021082F01.l.lo = N3.frac (1494995057743) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1494995057743 : Int) * 1099511627776 = (1494995057743 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F01LogValue.lo) = q11EdgeS002G021082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G021082F01.l.hi = N3.frac (93437191109) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (93437191109 : Int) * 68719476736 = (93437191109 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G021082F01LogValue.hi) = q11EdgeS002G021082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G021082F01.a.lo = N3.frac (838484676061) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (838484676061 : Int) * 549755813888 = (838484676061 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G021082F01AtanValue.lo = q11EdgeS002G021082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G021082F01.a.hi = N3.frac (419242338031) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (419242338031 : Int) * 274877906944 = (419242338031 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G021082F01AtanValue.hi = q11EdgeS002G021082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G021082F01_exact : edge (q11EdgeS002G021082X + frequencyEdge 1) q11EdgeS002G021082Y = q11EdgeS002G021082F01 := by
  rw [q11EdgeS002G021082F01U_exact]
  exact q11EdgeS002G021082F01AtU_exact

end Li2Lean.P0.Q11Data
end
