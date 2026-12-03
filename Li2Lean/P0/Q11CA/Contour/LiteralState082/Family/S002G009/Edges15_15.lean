/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G009.Coordinates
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
def q11EdgeS002G009082E2U : Rat := ((123823706509437727361 : Rat) / 313977208394829445000)
def q11EdgeS002G009082E2LogArgument : Rat := ((17753131713524462429546287790740568024321 : Rat) / 98581687391410157710469410639008025000000)
def q11EdgeS002G009082E2AtanArgument : Rat := ((123823706509437727361 : Rat) / 49201843662500000000)
theorem q11EdgeS002G009082E2U_exact : q11EdgeS002G009082X - 2 = q11EdgeS002G009082E2U := by
  have hBridge1 : q11EdgeS002G009082X = N3.frac (751778123299096617361) (313977208394829445000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751778123299096617361 : Int) * 1 - (2 : Int) * 313977208394829445000) * (313977208394829445000 : Int) = (123823706509437727361 : Int) * 313977208394829445000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G009082X - (2 : Rat)) = N3.frac (123823706509437727361) (313977208394829445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G009082E2U = N3.frac (123823706509437727361) (313977208394829445000) := rfl
  have hInt9 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (123823706509437727361 : Int) * 313977208394829445000 = (123823706509437727361 : Int) * 313977208394829445000 := rfl
  have hBridge12 : (q11EdgeS002G009082X - (2 : Rat)) = q11EdgeS002G009082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G009082E2LogArgument_exact : q11EdgeS002G009082E2U ^ 2 + q11EdgeS002G009082Y ^ 2 = q11EdgeS002G009082E2LogArgument := by
  have hBridge1 : q11EdgeS002G009082E2U = N3.frac (123823706509437727361) (313977208394829445000) := rfl
  have hInt2 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (123823706509437727361 : Int) * (123823706509437727361 : Int) * (98581687391410157710469410639008025000000 : Int) = (15332310293735371015640037790740568024321 : Int) * 313977208394829445000 * 313977208394829445000 := rfl
  have hBridge6 : (q11EdgeS002G009082E2U * q11EdgeS002G009082E2U) = N3.frac (15332310293735371015640037790740568024321) (98581687391410157710469410639008025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E2U ^ 2) = (q11EdgeS002G009082E2U * q11EdgeS002G009082E2U) := pow_two q11EdgeS002G009082E2U
  have hBridge8 : (q11EdgeS002G009082E2U ^ 2) = N3.frac (15332310293735371015640037790740568024321) (98581687391410157710469410639008025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
  have hInt10 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3943267495656406308418776425560321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9840368732500000 : Int) * (9840368732500000 : Int) * (3943267495656406308418776425560321 : Int) = (96832856791563656556250000000000 : Int) * 62795441678965889 * 62795441678965889 := rfl
  have hBridge14 : (q11EdgeS002G009082Y * q11EdgeS002G009082Y) = N3.frac (96832856791563656556250000000000) (3943267495656406308418776425560321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G009082Y ^ 2) = (q11EdgeS002G009082Y * q11EdgeS002G009082Y) := pow_two q11EdgeS002G009082Y
  have hBridge16 : (q11EdgeS002G009082Y ^ 2) = N3.frac (96832856791563656556250000000000) (3943267495656406308418776425560321) := hBridge15.trans hBridge14
  have hInt17 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3943267495656406308418776425560321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((15332310293735371015640037790740568024321 : Int) * 3943267495656406308418776425560321 + (96832856791563656556250000000000 : Int) * 98581687391410157710469410639008025000000) * (98581687391410157710469410639008025000000 : Int) = (17753131713524462429546287790740568024321 : Int) * 98581687391410157710469410639008025000000 * 3943267495656406308418776425560321 := rfl
  have hBridge21 : ((q11EdgeS002G009082E2U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = N3.frac (17753131713524462429546287790740568024321) (98581687391410157710469410639008025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G009082E2LogArgument = N3.frac (17753131713524462429546287790740568024321) (98581687391410157710469410639008025000000) := rfl
  have hInt23 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17753131713524462429546287790740568024321 : Int) * 98581687391410157710469410639008025000000 = (17753131713524462429546287790740568024321 : Int) * 98581687391410157710469410639008025000000 := rfl
  have hBridge26 : ((q11EdgeS002G009082E2U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = q11EdgeS002G009082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G009082E2AtanArgument_exact : q11EdgeS002G009082E2U / q11EdgeS002G009082Y = q11EdgeS002G009082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G009082E2U = N3.frac (123823706509437727361) (313977208394829445000) := rfl
  have hBridge2 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9840368732500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (123823706509437727361 : Int) * 62795441678965889 * (49201843662500000000 : Int) = (123823706509437727361 : Int) * 313977208394829445000 * (9840368732500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G009082E2U / q11EdgeS002G009082Y) = N3.frac (123823706509437727361) (49201843662500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G009082E2AtanArgument = N3.frac (123823706509437727361) (49201843662500000000) := rfl
  have hInt10 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (123823706509437727361 : Int) * 49201843662500000000 = (123823706509437727361 : Int) * 49201843662500000000 := rfl
  have hBridge13 : (q11EdgeS002G009082E2U / q11EdgeS002G009082Y) = q11EdgeS002G009082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G009082E2LogK : Int := -2
def q11EdgeS002G009082E2LogDown : Rat := ((792024371461 : Rat) / 1099511627776)
def q11EdgeS002G009082E2LogUp : Rat := ((396012185731 : Rat) / 549755813888)
def q11EdgeS002G009082E2LogY : Rat := ((-307487256315 : Rat) / 1891535999237)
theorem q11EdgeS002G009082E2LogK_exact : logRed q11EdgeS002G009082E2LogArgument = q11EdgeS002G009082E2LogK := by
  have hBridge1 : q11EdgeS002G009082E2LogArgument = N3.frac (17753131713524462429546287790740568024321) (98581687391410157710469410639008025000000) := rfl
  have hInt2 : (98581687391410157710469410639008025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-36629899773593220437117379540239207569919 : Int) * 17753131713524462429546287790740568024321 + (6596513536554288467911120425984197001812 : Int) * 98581687391410157710469410639008025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G009082E2LogArgument.num = (17753131713524462429546287790740568024321 : Int) ∧ q11EdgeS002G009082E2LogArgument.den = (98581687391410157710469410639008025000000 : Nat) := N3.canonical hInt2 (-36629899773593220437117379540239207569919) (6596513536554288467911120425984197001812) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 17753131713524462429546287790740568024321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (17753131713524462429546287790740568024321 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 17753131713524462429546287790740568024321 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98581687391410157710469410639008025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98581687391410157710469410639008025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98581687391410157710469410639008025000000 = 136 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12322710923926269713808676329876003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17753131713524462429546287790740568024321 : Int) * 8 * (12322710923926269713808676329876003125000 : Int) = (17753131713524462429546287790740568024321 : Int) * 98581687391410157710469410639008025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G009082E2LogArgument / pow2z (-3 : Int)) = N3.frac (17753131713524462429546287790740568024321) (12322710923926269713808676329876003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (12322710923926269713808676329876003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12322710923926269713808676329876003124999 rfl
  have hInt42 : (4 : Int) * 12322710923926269713808676329876003125000 < (17753131713524462429546287790740568024321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3968551444868308433404158052717691572962 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G009082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (133 : Int) - 136 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G009082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G009082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 17753131713524462429546287790740568024321 : Int) - (Nat.log2 98581687391410157710469410639008025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G009082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G009082E2LogDown_exact : rdn (q11EdgeS002G009082E2LogArgument / pow2z q11EdgeS002G009082E2LogK) = q11EdgeS002G009082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G009082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G009082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G009082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G009082E2LogArgument = N3.frac (17753131713524462429546287790740568024321) (98581687391410157710469410639008025000000) := rfl
  have hInt11 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24645421847852539427617352659752006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17753131713524462429546287790740568024321 : Int) * 4 * (24645421847852539427617352659752006250000 : Int) = (17753131713524462429546287790740568024321 : Int) * 98581687391410157710469410639008025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G009082E2LogArgument / pow2z q11EdgeS002G009082E2LogK) = N3.frac (17753131713524462429546287790740568024321) (24645421847852539427617352659752006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (24645421847852539427617352659752006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (792024371461 : Int) * 24645421847852539427617352659752006250000 ≤ (17753131713524462429546287790740568024321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22405087134440160778457466650045435890096 rfl
  have hInt19 : (17753131713524462429546287790740568024321 : Int) * 1099511627776 < ((792024371461 : Int)+1) * 24645421847852539427617352659752006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2240334713412378649159886009706570359903 rfl
  have hBridge20 : (rdn (q11EdgeS002G009082E2LogArgument / pow2z q11EdgeS002G009082E2LogK)) = N3.frac (792024371461) 1099511627776 := root129_rdn_cert (792024371461 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G009082E2LogDown = N3.frac (792024371461) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (792024371461 : Int) * 1099511627776 = (792024371461 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G009082E2LogArgument / pow2z q11EdgeS002G009082E2LogK)) = q11EdgeS002G009082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G009082E2LogUp_exact : rup (q11EdgeS002G009082E2LogArgument / pow2z q11EdgeS002G009082E2LogK) = q11EdgeS002G009082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS002G009082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G009082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G009082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G009082E2LogArgument = N3.frac (17753131713524462429546287790740568024321) (98581687391410157710469410639008025000000) := rfl
  have hInt18 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24645421847852539427617352659752006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17753131713524462429546287790740568024321 : Int) * 4 * (24645421847852539427617352659752006250000 : Int) = (17753131713524462429546287790740568024321 : Int) * 98581687391410157710469410639008025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G009082E2LogArgument / pow2z q11EdgeS002G009082E2LogK) = N3.frac (17753131713524462429546287790740568024321) (24645421847852539427617352659752006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (24645421847852539427617352659752006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((792024371462 : Int)-1) * 24645421847852539427617352659752006250000 < (17753131713524462429546287790740568024321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22405087134440160778457466650045435890095 rfl
  have hInt26 : (17753131713524462429546287790740568024321 : Int) * 1099511627776 ≤ (792024371462 : Int) * 24645421847852539427617352659752006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2240334713412378649159886009706570359904 rfl
  have hBridge27 : (rup (q11EdgeS002G009082E2LogArgument / pow2z q11EdgeS002G009082E2LogK)) = N3.frac (792024371462) 1099511627776 := root129_rup_cert (792024371462 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G009082E2LogUp = N3.frac (396012185731) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (792024371462 : Int) * 549755813888 = (396012185731 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G009082E2LogArgument / pow2z q11EdgeS002G009082E2LogK)) = q11EdgeS002G009082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G009082E2LogY_exact : logCoordinate q11EdgeS002G009082E2LogDown = q11EdgeS002G009082E2LogY := by
  have hBridge1 : q11EdgeS002G009082E2LogDown = N3.frac (792024371461) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((792024371461 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-307487256315 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G009082E2LogDown - (1 : Rat)) = N3.frac (-307487256315) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((792024371461 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1891535999237 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G009082E2LogDown + (1 : Rat)) = N3.frac (1891535999237) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-307487256315 : Int) * 1099511627776 * (1891535999237 : Int) = (-307487256315 : Int) * 1099511627776 * (1891535999237 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G009082E2LogDown - (1 : Rat)) / (q11EdgeS002G009082E2LogDown + (1 : Rat))) = N3.frac (-307487256315) (1891535999237) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G009082E2LogDown = ((q11EdgeS002G009082E2LogDown - (1 : Rat)) / (q11EdgeS002G009082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G009082E2LogDown = N3.frac (-307487256315) (1891535999237) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G009082E2LogY = N3.frac (-307487256315) (1891535999237) := rfl
  have hInt23 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-307487256315 : Int) * 1891535999237 = (-307487256315 : Int) * 1891535999237 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G009082E2LogDown = q11EdgeS002G009082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G009082E2LogH0 : Rat := ((45551938574838011820840466436710440072320203273259886242321860656229768625938757993263562940377369976693864354146242629193148 : Rat) / 45147825321890488660173398824853091050092945148067782854182656157291457923646788206223710553615503809104358071303284518342373)
def q11EdgeS002G009082E2LogH1 : Rat := ((12822423169141101050057238826374062465140674767465704869047745068789484058911868083561015385795480397 : Rat) / 37855489701013979446434923305267261212218551950336048864558132614317598755929719388790651032184108551)
def q11EdgeS002G009082E2LogH2 : Rat := ((3594747496822350523202463963154461044838927166755358607300308547960999651168 : Rat) / 17633900910649780913854083442105219484713564086835988830900641240841148131465)
def q11EdgeS002G009082E2LogH3 : Rat := ((143772513323838365436417122203665687707384024172871 : Rat) / 985710016008439880655406907513380111267370561331197)
def q11EdgeS002G009082E2LogH4 : Rat := ((40207928515669815276816884 : Rat) / 354212935204542090393634731)
def q11EdgeS002G009082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082E2LogP1 : Rat := ((94548412796126507379225 : Rat) / 3577908436409516064582169)
def q11EdgeS002G009082E2LogP2 : Rat := ((8939402362266738681441426833243198377961600625 : Rat) / 12801428779330388060459829967706235211264552744561)
def q11EdgeS002G009082E2LogP3 : Rat := ((845206304698264043478272907665686062752849233063244290592754872015625 : Rat) / 45802340027661768607413203745727842817437828796976594365975691534652332809)
def q11EdgeS002G009082E2LogP4 : Rat := ((79912914594500147841899662719665966384478455769076104607330349420052294802569047012000390625 : Rat) / 163876578792268309291926074914576888364582475975480731015403171490552375566795322029396757715082721)
def q11EdgeS002G009082E2LogP5 : Rat := ((7555639236822402502830539322934503582928005060497962508111368264299468879129317892660863397460342424042645009765625 : Rat) / 586335393790785567015238945777312870780427859065815361742631898146642310696711535145762474722279270248108546380562136601849)
def q11EdgeS002G009082E2LogP6 : Rat := ((714373697501694759296305371597522967004055790793340906905906279803713690351019540119666229643309899238033712931946482360759973750244140625 : Rat) / 2097854352009547462281305599392271021634599969803773743747304659397629747776505362461049060953363930800072075146102850809540266924609016105697830481)
theorem q11EdgeS002G009082E2LogH6_exact : hsum (q11EdgeS002G009082E2LogY ^ 2) 6 0 = q11EdgeS002G009082E2LogH6 := by
  have hBridge1 : q11EdgeS002G009082E2LogY = N3.frac (-307487256315) (1891535999237) := rfl
  have hInt2 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307487256315 : Int) * (-307487256315 : Int) * (3577908436409516064582169 : Int) = (94548412796126507379225 : Int) * 1891535999237 * 1891535999237 := rfl
  have hBridge6 : (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogY) = N3.frac (94548412796126507379225) (3577908436409516064582169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E2LogY ^ 2) = (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogY) := pow_two q11EdgeS002G009082E2LogY
  have hBridge8 : (q11EdgeS002G009082E2LogY ^ 2) = N3.frac (94548412796126507379225) (3577908436409516064582169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G009082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G009082E2LogH5_exact : hsum (q11EdgeS002G009082E2LogY ^ 2) 5 1 = q11EdgeS002G009082E2LogH5 := by
  have hBridge1 : q11EdgeS002G009082E2LogY = N3.frac (-307487256315) (1891535999237) := rfl
  have hInt2 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307487256315 : Int) * (-307487256315 : Int) * (3577908436409516064582169 : Int) = (94548412796126507379225 : Int) * 1891535999237 * 1891535999237 := rfl
  have hBridge6 : (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogY) = N3.frac (94548412796126507379225) (3577908436409516064582169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E2LogY ^ 2) = (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogY) := pow_two q11EdgeS002G009082E2LogY
  have hBridge8 : (q11EdgeS002G009082E2LogY ^ 2) = N3.frac (94548412796126507379225) (3577908436409516064582169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94548412796126507379225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3577908436409516064582169 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G009082E2LogY ^ 2) * q11EdgeS002G009082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082E2LogY ^ 2) * q11EdgeS002G009082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082E2LogY ^ 2) * q11EdgeS002G009082E2LogH6)) = q11EdgeS002G009082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082E2LogY ^ 2) 5 0 q11EdgeS002G009082E2LogH6 q11EdgeS002G009082E2LogH5 q11EdgeS002G009082E2LogH6_exact hBridge32
theorem q11EdgeS002G009082E2LogH4_exact : hsum (q11EdgeS002G009082E2LogY ^ 2) 4 2 = q11EdgeS002G009082E2LogH4 := by
  have hBridge1 : q11EdgeS002G009082E2LogY = N3.frac (-307487256315) (1891535999237) := rfl
  have hInt2 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307487256315 : Int) * (-307487256315 : Int) * (3577908436409516064582169 : Int) = (94548412796126507379225 : Int) * 1891535999237 * 1891535999237 := rfl
  have hBridge6 : (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogY) = N3.frac (94548412796126507379225) (3577908436409516064582169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E2LogY ^ 2) = (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogY) := pow_two q11EdgeS002G009082E2LogY
  have hBridge8 : (q11EdgeS002G009082E2LogY ^ 2) = N3.frac (94548412796126507379225) (3577908436409516064582169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082E2LogH4 = N3.frac (40207928515669815276816884) (354212935204542090393634731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39356992800504676710403859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94548412796126507379225 : Int) * (1 : Int) * (39356992800504676710403859 : Int) = (94548412796126507379225 : Int) * 3577908436409516064582169 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G009082E2LogY ^ 2) * q11EdgeS002G009082E2LogH5) = N3.frac (94548412796126507379225) (39356992800504676710403859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39356992800504676710403859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (354212935204542090393634731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39356992800504676710403859 + (94548412796126507379225 : Int) * 9) * (354212935204542090393634731 : Int) = (40207928515669815276816884 : Int) * 9 * 39356992800504676710403859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082E2LogY ^ 2) * q11EdgeS002G009082E2LogH5)) = N3.frac (40207928515669815276816884) (354212935204542090393634731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (354212935204542090393634731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (354212935204542090393634731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40207928515669815276816884 : Int) * 354212935204542090393634731 = (40207928515669815276816884 : Int) * 354212935204542090393634731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082E2LogY ^ 2) * q11EdgeS002G009082E2LogH5)) = q11EdgeS002G009082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082E2LogY ^ 2) 4 1 q11EdgeS002G009082E2LogH5 q11EdgeS002G009082E2LogH4 q11EdgeS002G009082E2LogH5_exact hBridge32
theorem q11EdgeS002G009082E2LogH3_exact : hsum (q11EdgeS002G009082E2LogY ^ 2) 3 3 = q11EdgeS002G009082E2LogH3 := by
  have hBridge1 : q11EdgeS002G009082E2LogY = N3.frac (-307487256315) (1891535999237) := rfl
  have hInt2 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307487256315 : Int) * (-307487256315 : Int) * (3577908436409516064582169 : Int) = (94548412796126507379225 : Int) * 1891535999237 * 1891535999237 := rfl
  have hBridge6 : (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogY) = N3.frac (94548412796126507379225) (3577908436409516064582169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E2LogY ^ 2) = (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogY) := pow_two q11EdgeS002G009082E2LogY
  have hBridge8 : (q11EdgeS002G009082E2LogY ^ 2) = N3.frac (94548412796126507379225) (3577908436409516064582169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082E2LogH3 = N3.frac (143772513323838365436417122203665687707384024172871) (985710016008439880655406907513380111267370561331197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082E2LogH4 = N3.frac (40207928515669815276816884) (354212935204542090393634731) := rfl
  have hInt19 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (354212935204542090393634731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (140815716572634268665058129644768587323910080190171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94548412796126507379225 : Int) * (40207928515669815276816884 : Int) * (140815716572634268665058129644768587323910080190171 : Int) = (422399535886299538765570365556728626210563426100 : Int) * 3577908436409516064582169 * 354212935204542090393634731 := rfl
  have hBridge23 : ((q11EdgeS002G009082E2LogY ^ 2) * q11EdgeS002G009082E2LogH4) = N3.frac (422399535886299538765570365556728626210563426100) (140815716572634268665058129644768587323910080190171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (140815716572634268665058129644768587323910080190171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (985710016008439880655406907513380111267370561331197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 140815716572634268665058129644768587323910080190171 + (422399535886299538765570365556728626210563426100 : Int) * 7) * (985710016008439880655406907513380111267370561331197 : Int) = (143772513323838365436417122203665687707384024172871 : Int) * 7 * 140815716572634268665058129644768587323910080190171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082E2LogY ^ 2) * q11EdgeS002G009082E2LogH4)) = N3.frac (143772513323838365436417122203665687707384024172871) (985710016008439880655406907513380111267370561331197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (985710016008439880655406907513380111267370561331197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (985710016008439880655406907513380111267370561331197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (143772513323838365436417122203665687707384024172871 : Int) * 985710016008439880655406907513380111267370561331197 = (143772513323838365436417122203665687707384024172871 : Int) * 985710016008439880655406907513380111267370561331197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082E2LogY ^ 2) * q11EdgeS002G009082E2LogH4)) = q11EdgeS002G009082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082E2LogY ^ 2) 3 2 q11EdgeS002G009082E2LogH4 q11EdgeS002G009082E2LogH3 q11EdgeS002G009082E2LogH4_exact hBridge32
theorem q11EdgeS002G009082E2LogH2_exact : hsum (q11EdgeS002G009082E2LogY ^ 2) 2 4 = q11EdgeS002G009082E2LogH2 := by
  have hBridge1 : q11EdgeS002G009082E2LogY = N3.frac (-307487256315) (1891535999237) := rfl
  have hInt2 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307487256315 : Int) * (-307487256315 : Int) * (3577908436409516064582169 : Int) = (94548412796126507379225 : Int) * 1891535999237 * 1891535999237 := rfl
  have hBridge6 : (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogY) = N3.frac (94548412796126507379225) (3577908436409516064582169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E2LogY ^ 2) = (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogY) := pow_two q11EdgeS002G009082E2LogY
  have hBridge8 : (q11EdgeS002G009082E2LogY ^ 2) = N3.frac (94548412796126507379225) (3577908436409516064582169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082E2LogH2 = N3.frac (3594747496822350523202463963154461044838927166755358607300308547960999651168) (17633900910649780913854083442105219484713564086835988830900641240841148131465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082E2LogH3 = N3.frac (143772513323838365436417122203665687707384024172871) (985710016008439880655406907513380111267370561331197) := rfl
  have hInt19 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (985710016008439880655406907513380111267370561331197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3526780182129956182770816688421043896942712817367197766180128248168229626293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94548412796126507379225 : Int) * (143772513323838365436417122203665687707384024172871 : Int) * (3526780182129956182770816688421043896942712817367197766180128248168229626293 : Int) = (13593462938478868086329454946683429579242869877632168224036059958554004975 : Int) * 3577908436409516064582169 * 985710016008439880655406907513380111267370561331197 := rfl
  have hBridge23 : ((q11EdgeS002G009082E2LogY ^ 2) * q11EdgeS002G009082E2LogH3) = N3.frac (13593462938478868086329454946683429579242869877632168224036059958554004975) (3526780182129956182770816688421043896942712817367197766180128248168229626293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3526780182129956182770816688421043896942712817367197766180128248168229626293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17633900910649780913854083442105219484713564086835988830900641240841148131465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3526780182129956182770816688421043896942712817367197766180128248168229626293 + (13593462938478868086329454946683429579242869877632168224036059958554004975 : Int) * 5) * (17633900910649780913854083442105219484713564086835988830900641240841148131465 : Int) = (3594747496822350523202463963154461044838927166755358607300308547960999651168 : Int) * 5 * 3526780182129956182770816688421043896942712817367197766180128248168229626293 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082E2LogY ^ 2) * q11EdgeS002G009082E2LogH3)) = N3.frac (3594747496822350523202463963154461044838927166755358607300308547960999651168) (17633900910649780913854083442105219484713564086835988830900641240841148131465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17633900910649780913854083442105219484713564086835988830900641240841148131465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17633900910649780913854083442105219484713564086835988830900641240841148131465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3594747496822350523202463963154461044838927166755358607300308547960999651168 : Int) * 17633900910649780913854083442105219484713564086835988830900641240841148131465 = (3594747496822350523202463963154461044838927166755358607300308547960999651168 : Int) * 17633900910649780913854083442105219484713564086835988830900641240841148131465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082E2LogY ^ 2) * q11EdgeS002G009082E2LogH3)) = q11EdgeS002G009082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082E2LogY ^ 2) 2 3 q11EdgeS002G009082E2LogH3 q11EdgeS002G009082E2LogH2 q11EdgeS002G009082E2LogH3_exact hBridge32
theorem q11EdgeS002G009082E2LogH1_exact : hsum (q11EdgeS002G009082E2LogY ^ 2) 1 5 = q11EdgeS002G009082E2LogH1 := by
  have hBridge1 : q11EdgeS002G009082E2LogY = N3.frac (-307487256315) (1891535999237) := rfl
  have hInt2 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307487256315 : Int) * (-307487256315 : Int) * (3577908436409516064582169 : Int) = (94548412796126507379225 : Int) * 1891535999237 * 1891535999237 := rfl
  have hBridge6 : (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogY) = N3.frac (94548412796126507379225) (3577908436409516064582169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E2LogY ^ 2) = (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogY) := pow_two q11EdgeS002G009082E2LogY
  have hBridge8 : (q11EdgeS002G009082E2LogY ^ 2) = N3.frac (94548412796126507379225) (3577908436409516064582169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082E2LogH1 = N3.frac (12822423169141101050057238826374062465140674767465704869047745068789484058911868083561015385795480397) (37855489701013979446434923305267261212218551950336048864558132614317598755929719388790651032184108551) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082E2LogH2 = N3.frac (3594747496822350523202463963154461044838927166755358607300308547960999651168) (17633900910649780913854083442105219484713564086835988830900641240841148131465) := rfl
  have hInt19 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17633900910649780913854083442105219484713564086835988830900641240841148131465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12618496567004659815478307768422420404072850650112016288186044204772532918643239796263550344061369517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94548412796126507379225 : Int) * (3594747496822350523202463963154461044838927166755358607300308547960999651168 : Int) * (12618496567004659815478307768422420404072850650112016288186044204772532918643239796263550344061369517 : Int) = (67975534045480411526310352650547353689274705784562860287233621338983713422876095765821680578036960 : Int) * 3577908436409516064582169 * 17633900910649780913854083442105219484713564086835988830900641240841148131465 := rfl
  have hBridge23 : ((q11EdgeS002G009082E2LogY ^ 2) * q11EdgeS002G009082E2LogH2) = N3.frac (67975534045480411526310352650547353689274705784562860287233621338983713422876095765821680578036960) (12618496567004659815478307768422420404072850650112016288186044204772532918643239796263550344061369517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12618496567004659815478307768422420404072850650112016288186044204772532918643239796263550344061369517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37855489701013979446434923305267261212218551950336048864558132614317598755929719388790651032184108551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12618496567004659815478307768422420404072850650112016288186044204772532918643239796263550344061369517 + (67975534045480411526310352650547353689274705784562860287233621338983713422876095765821680578036960 : Int) * 3) * (37855489701013979446434923305267261212218551950336048864558132614317598755929719388790651032184108551 : Int) = (12822423169141101050057238826374062465140674767465704869047745068789484058911868083561015385795480397 : Int) * 3 * 12618496567004659815478307768422420404072850650112016288186044204772532918643239796263550344061369517 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082E2LogY ^ 2) * q11EdgeS002G009082E2LogH2)) = N3.frac (12822423169141101050057238826374062465140674767465704869047745068789484058911868083561015385795480397) (37855489701013979446434923305267261212218551950336048864558132614317598755929719388790651032184108551) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37855489701013979446434923305267261212218551950336048864558132614317598755929719388790651032184108551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37855489701013979446434923305267261212218551950336048864558132614317598755929719388790651032184108551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12822423169141101050057238826374062465140674767465704869047745068789484058911868083561015385795480397 : Int) * 37855489701013979446434923305267261212218551950336048864558132614317598755929719388790651032184108551 = (12822423169141101050057238826374062465140674767465704869047745068789484058911868083561015385795480397 : Int) * 37855489701013979446434923305267261212218551950336048864558132614317598755929719388790651032184108551 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082E2LogY ^ 2) * q11EdgeS002G009082E2LogH2)) = q11EdgeS002G009082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082E2LogY ^ 2) 1 4 q11EdgeS002G009082E2LogH2 q11EdgeS002G009082E2LogH1 q11EdgeS002G009082E2LogH2_exact hBridge32
theorem q11EdgeS002G009082E2LogH0_exact : hsum (q11EdgeS002G009082E2LogY ^ 2) 0 6 = q11EdgeS002G009082E2LogH0 := by
  have hBridge1 : q11EdgeS002G009082E2LogY = N3.frac (-307487256315) (1891535999237) := rfl
  have hInt2 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307487256315 : Int) * (-307487256315 : Int) * (3577908436409516064582169 : Int) = (94548412796126507379225 : Int) * 1891535999237 * 1891535999237 := rfl
  have hBridge6 : (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogY) = N3.frac (94548412796126507379225) (3577908436409516064582169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E2LogY ^ 2) = (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogY) := pow_two q11EdgeS002G009082E2LogY
  have hBridge8 : (q11EdgeS002G009082E2LogY ^ 2) = N3.frac (94548412796126507379225) (3577908436409516064582169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082E2LogH0 = N3.frac (45551938574838011820840466436710440072320203273259886242321860656229768625938757993263562940377369976693864354146242629193148) (45147825321890488660173398824853091050092945148067782854182656157291457923646788206223710553615503809104358071303284518342373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082E2LogH1 = N3.frac (12822423169141101050057238826374062465140674767465704869047745068789484058911868083561015385795480397) (37855489701013979446434923305267261212218551950336048864558132614317598755929719388790651032184108551) := rfl
  have hInt19 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37855489701013979446434923305267261212218551950336048864558132614317598755929719388790651032184108551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45147825321890488660173398824853091050092945148067782854182656157291457923646788206223710553615503809104358071303284518342373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94548412796126507379225 : Int) * (12822423169141101050057238826374062465140674767465704869047745068789484058911868083561015385795480397 : Int) * (45147825321890488660173398824853091050092945148067782854182656157291457923646788206223710553615503809104358071303284518342373 : Int) = (404113252947523160667067611857349022227258125192103388139204498938310702291969787039852386761866167589506282842958110850775 : Int) * 3577908436409516064582169 * 37855489701013979446434923305267261212218551950336048864558132614317598755929719388790651032184108551 := rfl
  have hBridge23 : ((q11EdgeS002G009082E2LogY ^ 2) * q11EdgeS002G009082E2LogH1) = N3.frac (404113252947523160667067611857349022227258125192103388139204498938310702291969787039852386761866167589506282842958110850775) (45147825321890488660173398824853091050092945148067782854182656157291457923646788206223710553615503809104358071303284518342373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45147825321890488660173398824853091050092945148067782854182656157291457923646788206223710553615503809104358071303284518342373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45147825321890488660173398824853091050092945148067782854182656157291457923646788206223710553615503809104358071303284518342373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45147825321890488660173398824853091050092945148067782854182656157291457923646788206223710553615503809104358071303284518342373 + (404113252947523160667067611857349022227258125192103388139204498938310702291969787039852386761866167589506282842958110850775 : Int) * 1) * (45147825321890488660173398824853091050092945148067782854182656157291457923646788206223710553615503809104358071303284518342373 : Int) = (45551938574838011820840466436710440072320203273259886242321860656229768625938757993263562940377369976693864354146242629193148 : Int) * 1 * 45147825321890488660173398824853091050092945148067782854182656157291457923646788206223710553615503809104358071303284518342373 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082E2LogY ^ 2) * q11EdgeS002G009082E2LogH1)) = N3.frac (45551938574838011820840466436710440072320203273259886242321860656229768625938757993263562940377369976693864354146242629193148) (45147825321890488660173398824853091050092945148067782854182656157291457923646788206223710553615503809104358071303284518342373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45147825321890488660173398824853091050092945148067782854182656157291457923646788206223710553615503809104358071303284518342373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45147825321890488660173398824853091050092945148067782854182656157291457923646788206223710553615503809104358071303284518342373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45551938574838011820840466436710440072320203273259886242321860656229768625938757993263562940377369976693864354146242629193148 : Int) * 45147825321890488660173398824853091050092945148067782854182656157291457923646788206223710553615503809104358071303284518342373 = (45551938574838011820840466436710440072320203273259886242321860656229768625938757993263562940377369976693864354146242629193148 : Int) * 45147825321890488660173398824853091050092945148067782854182656157291457923646788206223710553615503809104358071303284518342373 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082E2LogY ^ 2) * q11EdgeS002G009082E2LogH1)) = q11EdgeS002G009082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082E2LogY ^ 2) 0 5 q11EdgeS002G009082E2LogH1 q11EdgeS002G009082E2LogH0 q11EdgeS002G009082E2LogH1_exact hBridge32
theorem q11EdgeS002G009082E2LogP0_exact : (q11EdgeS002G009082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G009082E2LogP0 := by
  have hBridge1 : q11EdgeS002G009082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G009082E2LogP1_exact : (q11EdgeS002G009082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G009082E2LogP1 := by
  have hBridge1 : q11EdgeS002G009082E2LogP1 = N3.frac (94548412796126507379225) (3577908436409516064582169) := rfl
  have hBridge2 : q11EdgeS002G009082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082E2LogY = N3.frac (-307487256315) (1891535999237) := rfl
  have hInt4 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307487256315 : Int) * (-307487256315 : Int) * (3577908436409516064582169 : Int) = (94548412796126507379225 : Int) * 1891535999237 * 1891535999237 := rfl
  have hBridge8 : (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogY) = N3.frac (94548412796126507379225) (3577908436409516064582169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082E2LogY ^ 2) = (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogY) := pow_two q11EdgeS002G009082E2LogY
  have hBridge10 : (q11EdgeS002G009082E2LogY ^ 2) = N3.frac (94548412796126507379225) (3577908436409516064582169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (94548412796126507379225 : Int) * (3577908436409516064582169 : Int) = (94548412796126507379225 : Int) * 1 * 3577908436409516064582169 := rfl
  have hBridge15 : (q11EdgeS002G009082E2LogP0 * (q11EdgeS002G009082E2LogY ^ 2)) = N3.frac (94548412796126507379225) (3577908436409516064582169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94548412796126507379225 : Int) * 3577908436409516064582169 = (94548412796126507379225 : Int) * 3577908436409516064582169 := rfl
  have hBridge19 : (q11EdgeS002G009082E2LogP0 * (q11EdgeS002G009082E2LogY ^ 2)) = q11EdgeS002G009082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082E2LogY ^ 2) 0 q11EdgeS002G009082E2LogP0 q11EdgeS002G009082E2LogP1 q11EdgeS002G009082E2LogP0_exact hBridge19
theorem q11EdgeS002G009082E2LogP2_exact : (q11EdgeS002G009082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G009082E2LogP2 := by
  have hBridge1 : q11EdgeS002G009082E2LogP2 = N3.frac (8939402362266738681441426833243198377961600625) (12801428779330388060459829967706235211264552744561) := rfl
  have hBridge2 : q11EdgeS002G009082E2LogP1 = N3.frac (94548412796126507379225) (3577908436409516064582169) := rfl
  have hBridge3 : q11EdgeS002G009082E2LogY = N3.frac (-307487256315) (1891535999237) := rfl
  have hInt4 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307487256315 : Int) * (-307487256315 : Int) * (3577908436409516064582169 : Int) = (94548412796126507379225 : Int) * 1891535999237 * 1891535999237 := rfl
  have hBridge8 : (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogY) = N3.frac (94548412796126507379225) (3577908436409516064582169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082E2LogY ^ 2) = (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogY) := pow_two q11EdgeS002G009082E2LogY
  have hBridge10 : (q11EdgeS002G009082E2LogY ^ 2) = N3.frac (94548412796126507379225) (3577908436409516064582169) := hBridge9.trans hBridge8
  have hInt11 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12801428779330388060459829967706235211264552744561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94548412796126507379225 : Int) * (94548412796126507379225 : Int) * (12801428779330388060459829967706235211264552744561 : Int) = (8939402362266738681441426833243198377961600625 : Int) * 3577908436409516064582169 * 3577908436409516064582169 := rfl
  have hBridge15 : (q11EdgeS002G009082E2LogP1 * (q11EdgeS002G009082E2LogY ^ 2)) = N3.frac (8939402362266738681441426833243198377961600625) (12801428779330388060459829967706235211264552744561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12801428779330388060459829967706235211264552744561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12801428779330388060459829967706235211264552744561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8939402362266738681441426833243198377961600625 : Int) * 12801428779330388060459829967706235211264552744561 = (8939402362266738681441426833243198377961600625 : Int) * 12801428779330388060459829967706235211264552744561 := rfl
  have hBridge19 : (q11EdgeS002G009082E2LogP1 * (q11EdgeS002G009082E2LogY ^ 2)) = q11EdgeS002G009082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082E2LogY ^ 2) 1 q11EdgeS002G009082E2LogP1 q11EdgeS002G009082E2LogP2 q11EdgeS002G009082E2LogP1_exact hBridge19
theorem q11EdgeS002G009082E2LogP3_exact : (q11EdgeS002G009082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G009082E2LogP3 := by
  have hBridge1 : q11EdgeS002G009082E2LogP3 = N3.frac (845206304698264043478272907665686062752849233063244290592754872015625) (45802340027661768607413203745727842817437828796976594365975691534652332809) := rfl
  have hBridge2 : q11EdgeS002G009082E2LogP2 = N3.frac (8939402362266738681441426833243198377961600625) (12801428779330388060459829967706235211264552744561) := rfl
  have hBridge3 : q11EdgeS002G009082E2LogY = N3.frac (-307487256315) (1891535999237) := rfl
  have hInt4 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307487256315 : Int) * (-307487256315 : Int) * (3577908436409516064582169 : Int) = (94548412796126507379225 : Int) * 1891535999237 * 1891535999237 := rfl
  have hBridge8 : (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogY) = N3.frac (94548412796126507379225) (3577908436409516064582169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082E2LogY ^ 2) = (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogY) := pow_two q11EdgeS002G009082E2LogY
  have hBridge10 : (q11EdgeS002G009082E2LogY ^ 2) = N3.frac (94548412796126507379225) (3577908436409516064582169) := hBridge9.trans hBridge8
  have hInt11 : (12801428779330388060459829967706235211264552744561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45802340027661768607413203745727842817437828796976594365975691534652332809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8939402362266738681441426833243198377961600625 : Int) * (94548412796126507379225 : Int) * (45802340027661768607413203745727842817437828796976594365975691534652332809 : Int) = (845206304698264043478272907665686062752849233063244290592754872015625 : Int) * 12801428779330388060459829967706235211264552744561 * 3577908436409516064582169 := rfl
  have hBridge15 : (q11EdgeS002G009082E2LogP2 * (q11EdgeS002G009082E2LogY ^ 2)) = N3.frac (845206304698264043478272907665686062752849233063244290592754872015625) (45802340027661768607413203745727842817437828796976594365975691534652332809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45802340027661768607413203745727842817437828796976594365975691534652332809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45802340027661768607413203745727842817437828796976594365975691534652332809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (845206304698264043478272907665686062752849233063244290592754872015625 : Int) * 45802340027661768607413203745727842817437828796976594365975691534652332809 = (845206304698264043478272907665686062752849233063244290592754872015625 : Int) * 45802340027661768607413203745727842817437828796976594365975691534652332809 := rfl
  have hBridge19 : (q11EdgeS002G009082E2LogP2 * (q11EdgeS002G009082E2LogY ^ 2)) = q11EdgeS002G009082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082E2LogY ^ 2) 2 q11EdgeS002G009082E2LogP2 q11EdgeS002G009082E2LogP3 q11EdgeS002G009082E2LogP2_exact hBridge19
theorem q11EdgeS002G009082E2LogP4_exact : (q11EdgeS002G009082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G009082E2LogP4 := by
  have hBridge1 : q11EdgeS002G009082E2LogP4 = N3.frac (79912914594500147841899662719665966384478455769076104607330349420052294802569047012000390625) (163876578792268309291926074914576888364582475975480731015403171490552375566795322029396757715082721) := rfl
  have hBridge2 : q11EdgeS002G009082E2LogP3 = N3.frac (845206304698264043478272907665686062752849233063244290592754872015625) (45802340027661768607413203745727842817437828796976594365975691534652332809) := rfl
  have hBridge3 : q11EdgeS002G009082E2LogY = N3.frac (-307487256315) (1891535999237) := rfl
  have hInt4 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307487256315 : Int) * (-307487256315 : Int) * (3577908436409516064582169 : Int) = (94548412796126507379225 : Int) * 1891535999237 * 1891535999237 := rfl
  have hBridge8 : (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogY) = N3.frac (94548412796126507379225) (3577908436409516064582169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082E2LogY ^ 2) = (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogY) := pow_two q11EdgeS002G009082E2LogY
  have hBridge10 : (q11EdgeS002G009082E2LogY ^ 2) = N3.frac (94548412796126507379225) (3577908436409516064582169) := hBridge9.trans hBridge8
  have hInt11 : (45802340027661768607413203745727842817437828796976594365975691534652332809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (163876578792268309291926074914576888364582475975480731015403171490552375566795322029396757715082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (845206304698264043478272907665686062752849233063244290592754872015625 : Int) * (94548412796126507379225 : Int) * (163876578792268309291926074914576888364582475975480731015403171490552375566795322029396757715082721 : Int) = (79912914594500147841899662719665966384478455769076104607330349420052294802569047012000390625 : Int) * 45802340027661768607413203745727842817437828796976594365975691534652332809 * 3577908436409516064582169 := rfl
  have hBridge15 : (q11EdgeS002G009082E2LogP3 * (q11EdgeS002G009082E2LogY ^ 2)) = N3.frac (79912914594500147841899662719665966384478455769076104607330349420052294802569047012000390625) (163876578792268309291926074914576888364582475975480731015403171490552375566795322029396757715082721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (163876578792268309291926074914576888364582475975480731015403171490552375566795322029396757715082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (163876578792268309291926074914576888364582475975480731015403171490552375566795322029396757715082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79912914594500147841899662719665966384478455769076104607330349420052294802569047012000390625 : Int) * 163876578792268309291926074914576888364582475975480731015403171490552375566795322029396757715082721 = (79912914594500147841899662719665966384478455769076104607330349420052294802569047012000390625 : Int) * 163876578792268309291926074914576888364582475975480731015403171490552375566795322029396757715082721 := rfl
  have hBridge19 : (q11EdgeS002G009082E2LogP3 * (q11EdgeS002G009082E2LogY ^ 2)) = q11EdgeS002G009082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082E2LogY ^ 2) 3 q11EdgeS002G009082E2LogP3 q11EdgeS002G009082E2LogP4 q11EdgeS002G009082E2LogP3_exact hBridge19
theorem q11EdgeS002G009082E2LogP5_exact : (q11EdgeS002G009082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G009082E2LogP5 := by
  have hBridge1 : q11EdgeS002G009082E2LogP5 = N3.frac (7555639236822402502830539322934503582928005060497962508111368264299468879129317892660863397460342424042645009765625) (586335393790785567015238945777312870780427859065815361742631898146642310696711535145762474722279270248108546380562136601849) := rfl
  have hBridge2 : q11EdgeS002G009082E2LogP4 = N3.frac (79912914594500147841899662719665966384478455769076104607330349420052294802569047012000390625) (163876578792268309291926074914576888364582475975480731015403171490552375566795322029396757715082721) := rfl
  have hBridge3 : q11EdgeS002G009082E2LogY = N3.frac (-307487256315) (1891535999237) := rfl
  have hInt4 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307487256315 : Int) * (-307487256315 : Int) * (3577908436409516064582169 : Int) = (94548412796126507379225 : Int) * 1891535999237 * 1891535999237 := rfl
  have hBridge8 : (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogY) = N3.frac (94548412796126507379225) (3577908436409516064582169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082E2LogY ^ 2) = (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogY) := pow_two q11EdgeS002G009082E2LogY
  have hBridge10 : (q11EdgeS002G009082E2LogY ^ 2) = N3.frac (94548412796126507379225) (3577908436409516064582169) := hBridge9.trans hBridge8
  have hInt11 : (163876578792268309291926074914576888364582475975480731015403171490552375566795322029396757715082721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (586335393790785567015238945777312870780427859065815361742631898146642310696711535145762474722279270248108546380562136601849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79912914594500147841899662719665966384478455769076104607330349420052294802569047012000390625 : Int) * (94548412796126507379225 : Int) * (586335393790785567015238945777312870780427859065815361742631898146642310696711535145762474722279270248108546380562136601849 : Int) = (7555639236822402502830539322934503582928005060497962508111368264299468879129317892660863397460342424042645009765625 : Int) * 163876578792268309291926074914576888364582475975480731015403171490552375566795322029396757715082721 * 3577908436409516064582169 := rfl
  have hBridge15 : (q11EdgeS002G009082E2LogP4 * (q11EdgeS002G009082E2LogY ^ 2)) = N3.frac (7555639236822402502830539322934503582928005060497962508111368264299468879129317892660863397460342424042645009765625) (586335393790785567015238945777312870780427859065815361742631898146642310696711535145762474722279270248108546380562136601849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (586335393790785567015238945777312870780427859065815361742631898146642310696711535145762474722279270248108546380562136601849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (586335393790785567015238945777312870780427859065815361742631898146642310696711535145762474722279270248108546380562136601849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7555639236822402502830539322934503582928005060497962508111368264299468879129317892660863397460342424042645009765625 : Int) * 586335393790785567015238945777312870780427859065815361742631898146642310696711535145762474722279270248108546380562136601849 = (7555639236822402502830539322934503582928005060497962508111368264299468879129317892660863397460342424042645009765625 : Int) * 586335393790785567015238945777312870780427859065815361742631898146642310696711535145762474722279270248108546380562136601849 := rfl
  have hBridge19 : (q11EdgeS002G009082E2LogP4 * (q11EdgeS002G009082E2LogY ^ 2)) = q11EdgeS002G009082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082E2LogY ^ 2) 4 q11EdgeS002G009082E2LogP4 q11EdgeS002G009082E2LogP5 q11EdgeS002G009082E2LogP4_exact hBridge19
theorem q11EdgeS002G009082E2LogP6_exact : (q11EdgeS002G009082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G009082E2LogP6 := by
  have hBridge1 : q11EdgeS002G009082E2LogP6 = N3.frac (714373697501694759296305371597522967004055790793340906905906279803713690351019540119666229643309899238033712931946482360759973750244140625) (2097854352009547462281305599392271021634599969803773743747304659397629747776505362461049060953363930800072075146102850809540266924609016105697830481) := rfl
  have hBridge2 : q11EdgeS002G009082E2LogP5 = N3.frac (7555639236822402502830539322934503582928005060497962508111368264299468879129317892660863397460342424042645009765625) (586335393790785567015238945777312870780427859065815361742631898146642310696711535145762474722279270248108546380562136601849) := rfl
  have hBridge3 : q11EdgeS002G009082E2LogY = N3.frac (-307487256315) (1891535999237) := rfl
  have hInt4 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307487256315 : Int) * (-307487256315 : Int) * (3577908436409516064582169 : Int) = (94548412796126507379225 : Int) * 1891535999237 * 1891535999237 := rfl
  have hBridge8 : (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogY) = N3.frac (94548412796126507379225) (3577908436409516064582169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082E2LogY ^ 2) = (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogY) := pow_two q11EdgeS002G009082E2LogY
  have hBridge10 : (q11EdgeS002G009082E2LogY ^ 2) = N3.frac (94548412796126507379225) (3577908436409516064582169) := hBridge9.trans hBridge8
  have hInt11 : (586335393790785567015238945777312870780427859065815361742631898146642310696711535145762474722279270248108546380562136601849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2097854352009547462281305599392271021634599969803773743747304659397629747776505362461049060953363930800072075146102850809540266924609016105697830481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7555639236822402502830539322934503582928005060497962508111368264299468879129317892660863397460342424042645009765625 : Int) * (94548412796126507379225 : Int) * (2097854352009547462281305599392271021634599969803773743747304659397629747776505362461049060953363930800072075146102850809540266924609016105697830481 : Int) = (714373697501694759296305371597522967004055790793340906905906279803713690351019540119666229643309899238033712931946482360759973750244140625 : Int) * 586335393790785567015238945777312870780427859065815361742631898146642310696711535145762474722279270248108546380562136601849 * 3577908436409516064582169 := rfl
  have hBridge15 : (q11EdgeS002G009082E2LogP5 * (q11EdgeS002G009082E2LogY ^ 2)) = N3.frac (714373697501694759296305371597522967004055790793340906905906279803713690351019540119666229643309899238033712931946482360759973750244140625) (2097854352009547462281305599392271021634599969803773743747304659397629747776505362461049060953363930800072075146102850809540266924609016105697830481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2097854352009547462281305599392271021634599969803773743747304659397629747776505362461049060953363930800072075146102850809540266924609016105697830481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2097854352009547462281305599392271021634599969803773743747304659397629747776505362461049060953363930800072075146102850809540266924609016105697830481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (714373697501694759296305371597522967004055790793340906905906279803713690351019540119666229643309899238033712931946482360759973750244140625 : Int) * 2097854352009547462281305599392271021634599969803773743747304659397629747776505362461049060953363930800072075146102850809540266924609016105697830481 = (714373697501694759296305371597522967004055790793340906905906279803713690351019540119666229643309899238033712931946482360759973750244140625 : Int) * 2097854352009547462281305599392271021634599969803773743747304659397629747776505362461049060953363930800072075146102850809540266924609016105697830481 := rfl
  have hBridge19 : (q11EdgeS002G009082E2LogP5 * (q11EdgeS002G009082E2LogY ^ 2)) = q11EdgeS002G009082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082E2LogY ^ 2) 5 q11EdgeS002G009082E2LogP5 q11EdgeS002G009082E2LogP6 q11EdgeS002G009082E2LogP5_exact hBridge19
def q11EdgeS002G009082E2LogPositive : QI := ⟨((-1884918713597 : Rat) / 1099511627776), ((-1840740931 : Rat) / 1073741824)⟩
theorem q11EdgeS002G009082E2LogPositive_exact : logPos q11EdgeS002G009082E2LogArgument q11EdgeS002G009082E2LogK = q11EdgeS002G009082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G009082E2LogArgument q11EdgeS002G009082E2LogK q11EdgeS002G009082E2LogDown q11EdgeS002G009082E2LogUp q11EdgeS002G009082E2LogY q11EdgeS002G009082E2LogH0 q11EdgeS002G009082E2LogP6 q11EdgeS002G009082E2LogPositive
    q11EdgeS002G009082E2LogDown_exact q11EdgeS002G009082E2LogUp_exact q11EdgeS002G009082E2LogY_exact q11EdgeS002G009082E2LogH0_exact q11EdgeS002G009082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082E2LogDown = N3.frac (792024371461) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G009082E2LogUp = N3.frac (396012185731) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G009082E2LogY = N3.frac (-307487256315) (1891535999237) := rfl
  have hBridge7 : q11EdgeS002G009082E2LogH0 = N3.frac (45551938574838011820840466436710440072320203273259886242321860656229768625938757993263562940377369976693864354146242629193148) (45147825321890488660173398824853091050092945148067782854182656157291457923646788206223710553615503809104358071303284518342373) := rfl
  have hBridge8 : q11EdgeS002G009082E2LogP6 = N3.frac (714373697501694759296305371597522967004055790793340906905906279803713690351019540119666229643309899238033712931946482360759973750244140625) (2097854352009547462281305599392271021634599969803773743747304659397629747776505362461049060953363930800072075146102850809540266924609016105697830481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (792024371461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 792024371460 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G009082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1891535999237 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1891535999236 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-307487256315 : Int) * 1 < (0 : Int) * 1891535999237 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307487256314 rfl
  have hBridge16 : q11EdgeS002G009082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G009082E2LogY) = N3.frac (307487256315) (1891535999237) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-307487256315) (1891535999237))
  have hInt18 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (45147825321890488660173398824853091050092945148067782854182656157291457923646788206223710553615503809104358071303284518342373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85398736883619656637707307271855013129165700622374624560893526379397088507049768780705073164394964460649391642414104376282852767432769401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-307487256315 : Int) * (45551938574838011820840466436710440072320203273259886242321860656229768625938757993263562940377369976693864354146242629193148 : Int) * (85398736883619656637707307271855013129165700622374624560893526379397088507049768780705073164394964460649391642414104376282852767432769401 : Int) = (-14006640612206351550359772361948937811953969480637764626600564168329836967017176236567388221197951424849251844951207640316893000717729620 : Int) * 1891535999237 * 45147825321890488660173398824853091050092945148067782854182656157291457923646788206223710553615503809104358071303284518342373 := rfl
  have hBridge22 : (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogH0) = N3.frac (-14006640612206351550359772361948937811953969480637764626600564168329836967017176236567388221197951424849251844951207640316893000717729620) (85398736883619656637707307271855013129165700622374624560893526379397088507049768780705073164394964460649391642414104376282852767432769401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (85398736883619656637707307271855013129165700622374624560893526379397088507049768780705073164394964460649391642414104376282852767432769401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85398736883619656637707307271855013129165700622374624560893526379397088507049768780705073164394964460649391642414104376282852767432769401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14006640612206351550359772361948937811953969480637764626600564168329836967017176236567388221197951424849251844951207640316893000717729620 : Int) * (85398736883619656637707307271855013129165700622374624560893526379397088507049768780705073164394964460649391642414104376282852767432769401 : Int) = (-28013281224412703100719544723897875623907938961275529253201128336659673934034352473134776442395902849698503689902415280633786001435459240 : Int) * 1 * 85398736883619656637707307271855013129165700622374624560893526379397088507049768780705073164394964460649391642414104376282852767432769401 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogH0)) = N3.frac (-28013281224412703100719544723897875623907938961275529253201128336659673934034352473134776442395902849698503689902415280633786001435459240) (85398736883619656637707307271855013129165700622374624560893526379397088507049768780705073164394964460649391642414104376282852767432769401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2097854352009547462281305599392271021634599969803773743747304659397629747776505362461049060953363930800072075146102850809540266924609016105697830481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3968167027982068498030446954531422586842321898975551195192522299739161527469788349734649305001701762702428453533103808672398083169828016225030572188061371342997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (307487256315 : Int) * (714373697501694759296305371597522967004055790793340906905906279803713690351019540119666229643309899238033712931946482360759973750244140625 : Int) * (3968167027982068498030446954531422586842321898975551195192522299739161527469788349734649305001701762702428453533103808672398083169828016225030572188061371342997 : Int) = (219660808228397891598635278828918865574275390588232032636950957845372619393838487654349235726582082011982095484916558173525628346733991862186279296875 : Int) * 1891535999237 * 2097854352009547462281305599392271021634599969803773743747304659397629747776505362461049060953363930800072075146102850809540266924609016105697830481 := rfl
  have hBridge32 : ((-q11EdgeS002G009082E2LogY) * q11EdgeS002G009082E2LogP6) = N3.frac (219660808228397891598635278828918865574275390588232032636950957845372619393838487654349235726582082011982095484916558173525628346733991862186279296875) (3968167027982068498030446954531422586842321898975551195192522299739161527469788349734649305001701762702428453533103808672398083169828016225030572188061371342997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1891535999237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-307487256315 : Int) * (-307487256315 : Int) * (3577908436409516064582169 : Int) = (94548412796126507379225 : Int) * 1891535999237 * 1891535999237 := rfl
  have hBridge37 : (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogY) = N3.frac (94548412796126507379225) (3577908436409516064582169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G009082E2LogY ^ 2) = (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogY) := pow_two q11EdgeS002G009082E2LogY
  have hBridge39 : (q11EdgeS002G009082E2LogY ^ 2) = N3.frac (94548412796126507379225) (3577908436409516064582169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3577908436409516064582169 - (94548412796126507379225 : Int) * 1) * (3577908436409516064582169 : Int) = (3483360023613389557202944 : Int) * 1 * 3577908436409516064582169 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G009082E2LogY ^ 2)) = N3.frac (3483360023613389557202944) (3577908436409516064582169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3968167027982068498030446954531422586842321898975551195192522299739161527469788349734649305001701762702428453533103808672398083169828016225030572188061371342997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3577908436409516064582169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3863305793863363751578057292537164260858504334146408612907647248623931745778728416961959966148926616053559392964662965390324138985301475790561220067485991043072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3483360023613389557202944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (219660808228397891598635278828918865574275390588232032636950957845372619393838487654349235726582082011982095484916558173525628346733991862186279296875 : Int) * 3577908436409516064582169 * (3863305793863363751578057292537164260858504334146408612907647248623931745778728416961959966148926616053559392964662965390324138985301475790561220067485991043072 : Int) = (219660808228397891598635278828918865574275390588232032636950957845372619393838487654349235726582082011982095484916558173525628346733991862186279296875 : Int) * 3968167027982068498030446954531422586842321898975551195192522299739161527469788349734649305001701762702428453533103808672398083169828016225030572188061371342997 * (3483360023613389557202944 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G009082E2LogY) * q11EdgeS002G009082E2LogP6) / ((1 : Rat) - (q11EdgeS002G009082E2LogY ^ 2))) = N3.frac (219660808228397891598635278828918865574275390588232032636950957845372619393838487654349235726582082011982095484916558173525628346733991862186279296875) (3863305793863363751578057292537164260858504334146408612907647248623931745778728416961959966148926616053559392964662965390324138985301475790561220067485991043072) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3863305793863363751578057292537164260858504334146408612907647248623931745778728416961959966148926616053559392964662965390324138985301475790561220067485991043072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1931652896931681875789028646268582130429252167073204306453823624311965872889364208480979983074463308026779696482331482695162069492650737895280610033742995521536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (219660808228397891598635278828918865574275390588232032636950957845372619393838487654349235726582082011982095484916558173525628346733991862186279296875 : Int) * (1931652896931681875789028646268582130429252167073204306453823624311965872889364208480979983074463308026779696482331482695162069492650737895280610033742995521536 : Int) = (219660808228397891598635278828918865574275390588232032636950957845372619393838487654349235726582082011982095484916558173525628346733991862186279296875 : Int) * 1 * 3863305793863363751578057292537164260858504334146408612907647248623931745778728416961959966148926616053559392964662965390324138985301475790561220067485991043072 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G009082E2LogY) * q11EdgeS002G009082E2LogP6) / ((1 : Rat) - (q11EdgeS002G009082E2LogY ^ 2)))) = N3.frac (219660808228397891598635278828918865574275390588232032636950957845372619393838487654349235726582082011982095484916558173525628346733991862186279296875) (1931652896931681875789028646268582130429252167073204306453823624311965872889364208480979983074463308026779696482331482695162069492650737895280610033742995521536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G009082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G009082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G009082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G009082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((396012185731 : Int) * 1099511627776 - (792024371461 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G009082E2LogUp - q11EdgeS002G009082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (792024371461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (792024371461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (792024371461 : Int) = (1 : Int) * 1099511627776 * (792024371461 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G009082E2LogUp - q11EdgeS002G009082E2LogDown) / q11EdgeS002G009082E2LogDown) = N3.frac (1) (792024371461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (85398736883619656637707307271855013129165700622374624560893526379397088507049768780705073164394964460649391642414104376282852767432769401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1931652896931681875789028646268582130429252167073204306453823624311965872889364208480979983074463308026779696482331482695162069492650737895280610033742995521536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (148737273063739504435755205762680824043052416864636731596944419072021372212481044053035458696733674718062036629139524167527479350934106817936606972598210655158272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-28013281224412703100719544723897875623907938961275529253201128336659673934034352473134776442395902849698503689902415280633786001435459240 : Int) * 1931652896931681875789028646268582130429252167073204306453823624311965872889364208480979983074463308026779696482331482695162069492650737895280610033742995521536 - (219660808228397891598635278828918865574275390588232032636950957845372619393838487654349235726582082011982095484916558173525628346733991862186279296875 : Int) * 85398736883619656637707307271855013129165700622374624560893526379397088507049768780705073164394964460649391642414104376282852767432769401) * (148737273063739504435755205762680824043052416864636731596944419072021372212481044053035458696733674718062036629139524167527479350934106817936606972598210655158272 : Int) = (-48790171990593260133815966408553182580053217717553226799106899030310961498651629971788414201200247589564154462043250867111263617160895269012619020183580765860655 : Int) * 85398736883619656637707307271855013129165700622374624560893526379397088507049768780705073164394964460649391642414104376282852767432769401 * 1931652896931681875789028646268582130429252167073204306453823624311965872889364208480979983074463308026779696482331482695162069492650737895280610033742995521536 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082E2LogY) * q11EdgeS002G009082E2LogP6) / ((1 : Rat) - (q11EdgeS002G009082E2LogY ^ 2))))) = N3.frac (-48790171990593260133815966408553182580053217717553226799106899030310961498651629971788414201200247589564154462043250867111263617160895269012619020183580765860655) (148737273063739504435755205762680824043052416864636731596944419072021372212481044053035458696733674718062036629139524167527479350934106817936606972598210655158272) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G009082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (148737273063739504435755205762680824043052416864636731596944419072021372212481044053035458696733674718062036629139524167527479350934106817936606972598210655158272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (70923458606595756738545992738094722768331726486509671972725114379893003565063974405782441471449696883231180491037141879810084987132123383491805540370087936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-48790171990593260133815966408553182580053217717553226799106899030310961498651629971788414201200247589564154462043250867111263617160895269012619020183580765860655 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 148737273063739504435755205762680824043052416864636731596944419072021372212481044053035458696733674718062036629139524167527479350934106817936606972598210655158272) * (70923458606595756738545992738094722768331726486509671972725114379893003565063974405782441471449696883231180491037141879810084987132123383491805540370087936000000000000000000000 : Int) = (-121585757697679868897261017700602994831879769226690487809042078311810085104721717038095618429168867453300637723457148981515819805400960382799383450904421000652120116394713509371 : Int) * 148737273063739504435755205762680824043052416864636731596944419072021372212481044053035458696733674718062036629139524167527479350934106817936606972598210655158272 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082E2LogY) * q11EdgeS002G009082E2LogP6) / ((1 : Rat) - (q11EdgeS002G009082E2LogY ^ 2))))) + ((q11EdgeS002G009082E2LogK : Rat) * L2.hi)) = N3.frac (-121585757697679868897261017700602994831879769226690487809042078311810085104721717038095618429168867453300637723457148981515819805400960382799383450904421000652120116394713509371) (70923458606595756738545992738094722768331726486509671972725114379893003565063974405782441471449696883231180491037141879810084987132123383491805540370087936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (85398736883619656637707307271855013129165700622374624560893526379397088507049768780705073164394964460649391642414104376282852767432769401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1931652896931681875789028646268582130429252167073204306453823624311965872889364208480979983074463308026779696482331482695162069492650737895280610033742995521536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (148737273063739504435755205762680824043052416864636731596944419072021372212481044053035458696733674718062036629139524167527479350934106817936606972598210655158272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-28013281224412703100719544723897875623907938961275529253201128336659673934034352473134776442395902849698503689902415280633786001435459240 : Int) * 1931652896931681875789028646268582130429252167073204306453823624311965872889364208480979983074463308026779696482331482695162069492650737895280610033742995521536 + (219660808228397891598635278828918865574275390588232032636950957845372619393838487654349235726582082011982095484916558173525628346733991862186279296875 : Int) * 85398736883619656637707307271855013129165700622374624560893526379397088507049768780705073164394964460649391642414104376282852767432769401) * (148737273063739504435755205762680824043052416864636731596944419072021372212481044053035458696733674718062036629139524167527479350934106817936606972598210655158272 : Int) = (-48790171956765495666642691102363349640399712419114816648519166004220513990464246585137287102430465287670513832198008162434113658437948503615584273406893754141905 : Int) * 85398736883619656637707307271855013129165700622374624560893526379397088507049768780705073164394964460649391642414104376282852767432769401 * 1931652896931681875789028646268582130429252167073204306453823624311965872889364208480979983074463308026779696482331482695162069492650737895280610033742995521536 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082E2LogY) * q11EdgeS002G009082E2LogP6) / ((1 : Rat) - (q11EdgeS002G009082E2LogY ^ 2))))) = N3.frac (-48790171956765495666642691102363349640399712419114816648519166004220513990464246585137287102430465287670513832198008162434113658437948503615584273406893754141905) (148737273063739504435755205762680824043052416864636731596944419072021372212481044053035458696733674718062036629139524167527479350934106817936606972598210655158272) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (148737273063739504435755205762680824043052416864636731596944419072021372212481044053035458696733674718062036629139524167527479350934106817936606972598210655158272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (792024371461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (148737273063739504435755205762680824043052416864636731596944419072021372212481044053035458696733674718062036629139524167527479350934106817936606972598210655158272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-48790171956765495666642691102363349640399712419114816648519166004220513990464246585137287102430465287670513832198008162434113658437948503615584273406893754141905 : Int) * 792024371461 + (1 : Int) * 148737273063739504435755205762680824043052416864636731596944419072021372212481044053035458696733674718062036629139524167527479350934106817936606972598210655158272) * (148737273063739504435755205762680824043052416864636731596944419072021372212481044053035458696733674718062036629139524167527479350934106817936606972598210655158272 : Int) = (-48790171956577701858240845146082158111361458204641386986854896764745664169619383208069564236583430364118583666957395597428563934387892654306550372117419445177553 : Int) * 148737273063739504435755205762680824043052416864636731596944419072021372212481044053035458696733674718062036629139524167527479350934106817936606972598210655158272 * 792024371461 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082E2LogY) * q11EdgeS002G009082E2LogP6) / ((1 : Rat) - (q11EdgeS002G009082E2LogY ^ 2))))) + ((q11EdgeS002G009082E2LogUp - q11EdgeS002G009082E2LogDown) / q11EdgeS002G009082E2LogDown)) = N3.frac (-48790171956577701858240845146082158111361458204641386986854896764745664169619383208069564236583430364118583666957395597428563934387892654306550372117419445177553) (148737273063739504435755205762680824043052416864636731596944419072021372212481044053035458696733674718062036629139524167527479350934106817936606972598210655158272) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G009082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (148737273063739504435755205762680824043052416864636731596944419072021372212481044053035458696733674718062036629139524167527479350934106817936606972598210655158272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (70923458606595756738545992738094722768331726486509671972725114379893003565063974405782441471449696883231180491037141879810084987132123383491805540370087936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-48790171956577701858240845146082158111361458204641386986854896764745664169619383208069564236583430364118583666957395597428563934387892654306550372117419445177553 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 148737273063739504435755205762680824043052416864636731596944419072021372212481044053035458696733674718062036629139524167527479350934106817936606972598210655158272) * (70923458606595756738545992738094722768331726486509671972725114379893003565063974405782441471449696883231180491037141879810084987132123383491805540370087936000000000000000000000 : Int) = (-121585757681459986754301138870361551446963811811854938711819699056851660158782588352209763370002064420639370579979078427202721014263607600053486345321215999622640510746102239749 : Int) * 148737273063739504435755205762680824043052416864636731596944419072021372212481044053035458696733674718062036629139524167527479350934106817936606972598210655158272 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082E2LogY) * q11EdgeS002G009082E2LogP6) / ((1 : Rat) - (q11EdgeS002G009082E2LogY ^ 2))))) + ((q11EdgeS002G009082E2LogUp - q11EdgeS002G009082E2LogDown) / q11EdgeS002G009082E2LogDown)) + ((q11EdgeS002G009082E2LogK : Rat) * L2.lo)) = N3.frac (-121585757681459986754301138870361551446963811811854938711819699056851660158782588352209763370002064420639370579979078427202721014263607600053486345321215999622640510746102239749) (70923458606595756738545992738094722768331726486509671972725114379893003565063974405782441471449696883231180491037141879810084987132123383491805540370087936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (70923458606595756738545992738094722768331726486509671972725114379893003565063974405782441471449696883231180491037141879810084987132123383491805540370087936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1884918713597 : Int) * 70923458606595756738545992738094722768331726486509671972725114379893003565063974405782441471449696883231180491037141879810084987132123383491805540370087936000000000000000000000 ≤ (-121585757697679868897261017700602994831879769226690487809042078311810085104721717038095618429168867453300637723457148981515819805400960382799383450904421000652120116394713509371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40237141245121216168461112877544018352172473072128491546233883895255003901385234426060839474725204708211445588600210480814799441019035392147489801077519109373964790314360111104 rfl
  have hInt115 : (-121585757697679868897261017700602994831879769226690487809042078311810085104721717038095618429168867453300637723457148981515819805400960382799383450904421000652120116394713509371 : Int) * 1099511627776 < ((-1884918713597 : Int)+1) * 70923458606595756738545992738094722768331726486509671972725114379893003565063974405782441471449696883231180491037141879810084987132123383491805540370087936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30686317361474540570084879860550704416159253414381180426491230484637999663678739979721601996724492175019734902436931398995285546113087991344315739292568826626035209685639888895 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082E2LogY) * q11EdgeS002G009082E2LogP6) / ((1 : Rat) - (q11EdgeS002G009082E2LogY ^ 2))))) + ((q11EdgeS002G009082E2LogK : Rat) * L2.hi))) = N3.frac (-1884918713597) 1099511627776 := root129_rdn_cert (-1884918713597 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (70923458606595756738545992738094722768331726486509671972725114379893003565063974405782441471449696883231180491037141879810084987132123383491805540370087936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1884918713344 : Int)-1) * 70923458606595756738545992738094722768331726486509671972725114379893003565063974405782441471449696883231180491037141879810084987132123383491805540370087936000000000000000000000 < (-121585757681459986754301138870361551446963811811854938711819699056851660158782588352209763370002064420639370579979078427202721014263607600053486345321215999622640510746102239749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1474589723682029353363134122365542875908877709436649294456991676874287934755976806981981412764720286313059179810326170801983236228556297409162116842236206273106126257600331775 rfl
  have hInt119 : (-121585757681459986754301138870361551446963811811854938711819699056851660158782588352209763370002064420639370579979078427202721014263607600053486345321215999622640510746102239749 : Int) * 1099511627776 ≤ (-1884918713344 : Int) * 70923458606595756738545992738094722768331726486509671972725114379893003565063974405782441471449696883231180491037141879810084987132123383491805540370087936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69448868882913727385182858615729179892422848777073022678268122703018715630307997598800460058684976596918121311226815709008101750903567086082643423527851729726893873742399668224 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082E2LogY) * q11EdgeS002G009082E2LogP6) / ((1 : Rat) - (q11EdgeS002G009082E2LogY ^ 2))))) + ((q11EdgeS002G009082E2LogUp - q11EdgeS002G009082E2LogDown) / q11EdgeS002G009082E2LogDown)) + ((q11EdgeS002G009082E2LogK : Rat) * L2.lo))) = N3.frac (-1884918713344) 1099511627776 := root129_rup_cert (-1884918713344 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G009082E2LogPositive.lo = N3.frac (-1884918713597) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G009082E2LogPositive.hi = N3.frac (-1840740931) (1073741824) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1884918713597 : Int) * 1099511627776 = (-1884918713597 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082E2LogY) * q11EdgeS002G009082E2LogP6) / ((1 : Rat) - (q11EdgeS002G009082E2LogY ^ 2))))) + ((q11EdgeS002G009082E2LogK : Rat) * L2.hi))) = q11EdgeS002G009082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1884918713344 : Int) * 1073741824 = (-1840740931 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G009082E2LogY * q11EdgeS002G009082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082E2LogY) * q11EdgeS002G009082E2LogP6) / ((1 : Rat) - (q11EdgeS002G009082E2LogY ^ 2))))) + ((q11EdgeS002G009082E2LogUp - q11EdgeS002G009082E2LogDown) / q11EdgeS002G009082E2LogDown)) + ((q11EdgeS002G009082E2LogK : Rat) * L2.lo))) = q11EdgeS002G009082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G009082E2LogValue : QI := ⟨((-1884918713597 : Rat) / 1099511627776), ((-1840740931 : Rat) / 1073741824)⟩
theorem q11EdgeS002G009082E2LogValue_exact : logI q11EdgeS002G009082E2LogArgument = q11EdgeS002G009082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G009082E2LogArgument q11EdgeS002G009082E2LogK q11EdgeS002G009082E2LogPositive q11EdgeS002G009082E2LogValue q11EdgeS002G009082E2LogK_exact q11EdgeS002G009082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082E2LogArgument = N3.frac (17753131713524462429546287790740568024321) (98581687391410157710469410639008025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98581687391410157710469410639008025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98581687391410157710469410639008024999999 rfl
  have hInt7 : (0 : Int) * 98581687391410157710469410639008025000000 < (17753131713524462429546287790740568024321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17753131713524462429546287790740568024320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G009082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082E2LogPositive.lo = N3.frac (-1884918713597) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G009082E2LogPositive.hi = N3.frac (-1840740931) (1073741824) := rfl
  have hBridge11 : q11EdgeS002G009082E2LogValue.lo = N3.frac (-1884918713597) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G009082E2LogValue.hi = N3.frac (-1840740931) (1073741824) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1884918713597 : Int) * 1099511627776 = (-1884918713597 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G009082E2LogPositive.lo = q11EdgeS002G009082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1840740931 : Int) * 1073741824 = (-1840740931 : Int) * 1073741824 := rfl
  have hBridge20 : q11EdgeS002G009082E2LogPositive.hi = q11EdgeS002G009082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G009082E2AtanMagnitude : Rat := ((123823706509437727361 : Rat) / 49201843662500000000)
def q11EdgeS002G009082E2AtanReduced : Rat := ((49201843662500000000 : Rat) / 123823706509437727361)
def q11EdgeS002G009082E2AtanRatio : Rat := ((-25420019184437727361 : Rat) / 296849256681375454722)
def q11EdgeS002G009082E2AtanDown : Rat := ((-94154208045 : Rat) / 1099511627776)
def q11EdgeS002G009082E2AtanUp : Rat := ((-23538552011 : Rat) / 274877906944)
def q11EdgeS002G009082E2AtanIndex : Nat := 2
theorem q11EdgeS002G009082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G009082E2AtanArgument = q11EdgeS002G009082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G009082E2AtanArgument = N3.frac (123823706509437727361) (49201843662500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt5 : (0 : Int) * 49201843662500000000 ≤ (123823706509437727361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123823706509437727361 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G009082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G009082E2AtanMagnitude = N3.frac (123823706509437727361) (49201843662500000000) := rfl
  have hInt8 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (123823706509437727361 : Int) * 49201843662500000000 = (123823706509437727361 : Int) * 49201843662500000000 := rfl
  have hBridge11 : q11EdgeS002G009082E2AtanArgument = q11EdgeS002G009082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G009082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G009082E2AtanMagnitude = q11EdgeS002G009082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G009082E2AtanMagnitude = N3.frac (123823706509437727361) (49201843662500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt5 : (1 : Int) * 49201843662500000000 < (123823706509437727361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74621862846937727360 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G009082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (123823706509437727361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (123823706509437727361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 49201843662500000000 * (123823706509437727361 : Int) = (49201843662500000000 : Int) * 1 * (123823706509437727361 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G009082E2AtanMagnitude) = N3.frac (49201843662500000000) (123823706509437727361) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G009082E2AtanReduced = N3.frac (49201843662500000000) (123823706509437727361) := rfl
  have hInt14 : (123823706509437727361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (123823706509437727361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (49201843662500000000 : Int) * 123823706509437727361 = (49201843662500000000 : Int) * 123823706509437727361 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G009082E2AtanMagnitude) = q11EdgeS002G009082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G009082E2AtanIndex_exact : atIdx q11EdgeS002G009082E2AtanReduced = q11EdgeS002G009082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G009082E2AtanReduced = N3.frac (49201843662500000000) (123823706509437727361) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (123823706509437727361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123823706509437727360 rfl
  have hInt12 : (1 : Int) * 123823706509437727361 ≤ (49201843662500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 269791042790562272639 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G009082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (123823706509437727361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123823706509437727360 rfl
  have hInt24 : (3 : Int) * 123823706509437727361 ≤ (49201843662500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22143629771686817917 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G009082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (123823706509437727361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123823706509437727360 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (49201843662500000000 : Int) * 8 < (5 : Int) * 123823706509437727361 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225503783247188636804 rfl
  have hBridge37 : q11EdgeS002G009082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G009082E2AtanIndex]
theorem q11EdgeS002G009082E2AtanRatio_exact : (q11EdgeS002G009082E2AtanReduced - (q11EdgeS002G009082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G009082E2AtanReduced * ((q11EdgeS002G009082E2AtanIndex : Rat) / 4)) = q11EdgeS002G009082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G009082E2AtanReduced = N3.frac (49201843662500000000) (123823706509437727361) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G009082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G009082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G009082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G009082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (123823706509437727361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (247647413018875454722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((49201843662500000000 : Int) * 2 - (1 : Int) * 123823706509437727361) * (247647413018875454722 : Int) = (-25420019184437727361 : Int) * 123823706509437727361 * 2 := rfl
  have hBridge16 : (q11EdgeS002G009082E2AtanReduced - ((q11EdgeS002G009082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-25420019184437727361) (247647413018875454722) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (123823706509437727361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123823706509437727361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49201843662500000000 : Int) * (1 : Int) * (123823706509437727361 : Int) = (24600921831250000000 : Int) * 123823706509437727361 * 2 := rfl
  have hBridge22 : (q11EdgeS002G009082E2AtanReduced * ((q11EdgeS002G009082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (24600921831250000000) (123823706509437727361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (123823706509437727361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (123823706509437727361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 123823706509437727361 + (24600921831250000000 : Int) * 1) * (123823706509437727361 : Int) = (148424628340687727361 : Int) * 1 * 123823706509437727361 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G009082E2AtanReduced * ((q11EdgeS002G009082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (148424628340687727361) (123823706509437727361) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (247647413018875454722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (123823706509437727361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (296849256681375454722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (148424628340687727361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-25420019184437727361 : Int) * 123823706509437727361 * (296849256681375454722 : Int) = (-25420019184437727361 : Int) * 247647413018875454722 * (148424628340687727361 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082E2AtanReduced - ((q11EdgeS002G009082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082E2AtanReduced * ((q11EdgeS002G009082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-25420019184437727361) (296849256681375454722) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G009082E2AtanRatio = N3.frac (-25420019184437727361) (296849256681375454722) := rfl
  have hInt35 : (296849256681375454722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (296849256681375454722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-25420019184437727361 : Int) * 296849256681375454722 = (-25420019184437727361 : Int) * 296849256681375454722 := rfl
  have hBridge38 : ((q11EdgeS002G009082E2AtanReduced - ((q11EdgeS002G009082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082E2AtanReduced * ((q11EdgeS002G009082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G009082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G009082E2AtanDown_exact : rdn q11EdgeS002G009082E2AtanRatio = q11EdgeS002G009082E2AtanDown := by
  have hBridge1 : q11EdgeS002G009082E2AtanRatio = N3.frac (-25420019184437727361) (296849256681375454722) := rfl
  have hInt2 : 0 < (296849256681375454722 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-94154208045 : Int) * 296849256681375454722 ≤ (-25420019184437727361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3557262652462859354 rfl
  have hInt4 : (-25420019184437727361 : Int) * 1099511627776 < ((-94154208045 : Int)+1) * 296849256681375454722 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293291994028912595367 rfl
  have hBridge5 : (rdn q11EdgeS002G009082E2AtanRatio) = N3.frac (-94154208045) 1099511627776 := root129_rdn_cert (-94154208045 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082E2AtanDown = N3.frac (-94154208045) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-94154208045 : Int) * 1099511627776 = (-94154208045 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G009082E2AtanRatio) = q11EdgeS002G009082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G009082E2AtanUp_exact : rup q11EdgeS002G009082E2AtanRatio = q11EdgeS002G009082E2AtanUp := by
  have hBridge1 : q11EdgeS002G009082E2AtanRatio = N3.frac (-25420019184437727361) (296849256681375454722) := rfl
  have hInt2 : 0 < (296849256681375454722 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-94154208044 : Int)-1) * 296849256681375454722 < (-25420019184437727361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3557262652462859353 rfl
  have hInt4 : (-25420019184437727361 : Int) * 1099511627776 ≤ (-94154208044 : Int) * 296849256681375454722 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293291994028912595368 rfl
  have hBridge5 : (rup q11EdgeS002G009082E2AtanRatio) = N3.frac (-94154208044) 1099511627776 := root129_rup_cert (-94154208044 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082E2AtanUp = N3.frac (-23538552011) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-94154208044 : Int) * 274877906944 = (-23538552011 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G009082E2AtanRatio) = q11EdgeS002G009082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G009082E2AtanH0 : Rat := ((198349355198339858323681507722565727450329184063361851175755335777450356679956907024553102475879013200385504293106668246977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS002G009082E2AtanH1 : Rat := ((163751134165736769709765798457701762181487557569383162108597144239353260069198717834099414768591797 : Rat) / (231 * 2 ^ 320))
def q11EdgeS002G009082E2AtanH2 : Rat := ((135338670962215304170285865452473339875548831936974318539674946798810773877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G009082E2AtanH3 : Rat := ((15985376997240136844299896400895660586064994017911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G009082E2AtanH4 : Rat := ((13218398881727690637269711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G009082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082E2AtanP1 : Rat := ((8865014892581142722025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G009082E2AtanP2 : Rat := ((78588489045685449434595809655962626420100625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G009082E2AtanP3 : Rat := ((696688125775451506029246369267262585838749588252952958386903765625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G009082E2AtanP4 : Rat := ((6176150610483821882788738303228435885830268694376067392515027226517744494967035125390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G009082E2AtanP5 : Rat := ((54751667140763197293410577299200003681306096836079828559228176310366289283269293733443579647600795003916015625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G009082E2AtanP6 : Rat := ((485374344596511337129208734538759907808817133456486008800912358816503964785045181972177315669121836433921293102059461354804931640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G009082E2AtanH6_exact : hsum (-q11EdgeS002G009082E2AtanDown ^ 2) 6 0 = q11EdgeS002G009082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G009082E2AtanDown = N3.frac (-94154208045) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94154208045 : Int) * (-94154208045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8865014892581142722025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanDown) = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E2AtanDown ^ 2) = (q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanDown) := pow_two q11EdgeS002G009082E2AtanDown
  have hBridge8 : (q11EdgeS002G009082E2AtanDown ^ 2) = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082E2AtanDown ^ 2)) = N3.frac (-8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G009082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G009082E2AtanH5_exact : hsum (-q11EdgeS002G009082E2AtanDown ^ 2) 5 1 = q11EdgeS002G009082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G009082E2AtanDown = N3.frac (-94154208045) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94154208045 : Int) * (-94154208045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8865014892581142722025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanDown) = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E2AtanDown ^ 2) = (q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanDown) := pow_two q11EdgeS002G009082E2AtanDown
  have hBridge8 : (q11EdgeS002G009082E2AtanDown ^ 2) = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082E2AtanDown ^ 2)) = N3.frac (-8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8865014892581142722025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082E2AtanDown ^ 2)) * q11EdgeS002G009082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082E2AtanDown ^ 2)) * q11EdgeS002G009082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082E2AtanDown ^ 2)) * q11EdgeS002G009082E2AtanH6)) = q11EdgeS002G009082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082E2AtanDown ^ 2) 5 0 q11EdgeS002G009082E2AtanH6 q11EdgeS002G009082E2AtanH5 q11EdgeS002G009082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2940f1bc4b3fe6ad : q11EdgeS002G009082E2AtanH4 = N3.frac (13218398881727690637269711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G009082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082E2AtanH4_exact : hsum (-q11EdgeS002G009082E2AtanDown ^ 2) 4 2 = q11EdgeS002G009082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G009082E2AtanDown = N3.frac (-94154208045) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94154208045 : Int) * (-94154208045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8865014892581142722025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanDown) = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E2AtanDown ^ 2) = (q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanDown) := pow_two q11EdgeS002G009082E2AtanDown
  have hBridge8 : (q11EdgeS002G009082E2AtanDown ^ 2) = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082E2AtanDown ^ 2)) = N3.frac (-8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082E2AtanH4 = N3.frac (13218398881727690637269711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2940f1bc4b3fe6ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8865014892581142722025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8865014892581142722025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082E2AtanDown ^ 2)) * q11EdgeS002G009082E2AtanH5) = N3.frac (-8865014892581142722025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8865014892581142722025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13218398881727690637269711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082E2AtanDown ^ 2)) * q11EdgeS002G009082E2AtanH5)) = N3.frac (13218398881727690637269711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13218398881727690637269711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13218398881727690637269711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082E2AtanDown ^ 2)) * q11EdgeS002G009082E2AtanH5)) = q11EdgeS002G009082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082E2AtanDown ^ 2) 4 1 q11EdgeS002G009082E2AtanH5 q11EdgeS002G009082E2AtanH4 q11EdgeS002G009082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a31c0023d5ec0466 : q11EdgeS002G009082E2AtanH3 = N3.frac (15985376997240136844299896400895660586064994017911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G009082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082E2AtanH3_exact : hsum (-q11EdgeS002G009082E2AtanDown ^ 2) 3 3 = q11EdgeS002G009082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G009082E2AtanDown = N3.frac (-94154208045) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94154208045 : Int) * (-94154208045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8865014892581142722025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanDown) = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E2AtanDown ^ 2) = (q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanDown) := pow_two q11EdgeS002G009082E2AtanDown
  have hBridge8 : (q11EdgeS002G009082E2AtanDown ^ 2) = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082E2AtanDown ^ 2)) = N3.frac (-8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082E2AtanH3 = N3.frac (15985376997240136844299896400895660586064994017911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a31c0023d5ec0466
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082E2AtanH4 = N3.frac (13218398881727690637269711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2940f1bc4b3fe6ad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8865014892581142722025 : Int) * (13218398881727690637269711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-13020144771399322277233822711921804307180564975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082E2AtanDown ^ 2)) * q11EdgeS002G009082E2AtanH4) = N3.frac (-13020144771399322277233822711921804307180564975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-13020144771399322277233822711921804307180564975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15985376997240136844299896400895660586064994017911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082E2AtanDown ^ 2)) * q11EdgeS002G009082E2AtanH4)) = N3.frac (15985376997240136844299896400895660586064994017911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15985376997240136844299896400895660586064994017911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15985376997240136844299896400895660586064994017911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082E2AtanDown ^ 2)) * q11EdgeS002G009082E2AtanH4)) = q11EdgeS002G009082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082E2AtanDown ^ 2) 3 2 q11EdgeS002G009082E2AtanH4 q11EdgeS002G009082E2AtanH3 q11EdgeS002G009082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a2c4756668de3a06 : q11EdgeS002G009082E2AtanH2 = N3.frac (135338670962215304170285865452473339875548831936974318539674946798810773877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G009082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082E2AtanH2_exact : hsum (-q11EdgeS002G009082E2AtanDown ^ 2) 2 4 = q11EdgeS002G009082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G009082E2AtanDown = N3.frac (-94154208045) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94154208045 : Int) * (-94154208045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8865014892581142722025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanDown) = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E2AtanDown ^ 2) = (q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanDown) := pow_two q11EdgeS002G009082E2AtanDown
  have hBridge8 : (q11EdgeS002G009082E2AtanDown ^ 2) = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082E2AtanDown ^ 2)) = N3.frac (-8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082E2AtanH2 = N3.frac (135338670962215304170285865452473339875548831936974318539674946798810773877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a2c4756668de3a06
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082E2AtanH3 = N3.frac (15985376997240136844299896400895660586064994017911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a31c0023d5ec0466
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-8865014892581142722025 : Int) * (15985376997240136844299896400895660586064994017911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-141710605144057841525608420946277168633485624489668247137746140144189775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082E2AtanDown ^ 2)) * q11EdgeS002G009082E2AtanH3) = N3.frac (-141710605144057841525608420946277168633485624489668247137746140144189775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-141710605144057841525608420946277168633485624489668247137746140144189775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135338670962215304170285865452473339875548831936974318539674946798810773877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082E2AtanDown ^ 2)) * q11EdgeS002G009082E2AtanH3)) = N3.frac (135338670962215304170285865452473339875548831936974318539674946798810773877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135338670962215304170285865452473339875548831936974318539674946798810773877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135338670962215304170285865452473339875548831936974318539674946798810773877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082E2AtanDown ^ 2)) * q11EdgeS002G009082E2AtanH3)) = q11EdgeS002G009082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082E2AtanDown ^ 2) 2 3 q11EdgeS002G009082E2AtanH3 q11EdgeS002G009082E2AtanH2 q11EdgeS002G009082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4eae12cdaf60e7e2 : q11EdgeS002G009082E2AtanH1 = N3.frac (163751134165736769709765798457701762181487557569383162108597144239353260069198717834099414768591797) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G009082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082E2AtanH1_exact : hsum (-q11EdgeS002G009082E2AtanDown ^ 2) 1 5 = q11EdgeS002G009082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G009082E2AtanDown = N3.frac (-94154208045) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94154208045 : Int) * (-94154208045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8865014892581142722025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanDown) = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E2AtanDown ^ 2) = (q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanDown) := pow_two q11EdgeS002G009082E2AtanDown
  have hBridge8 : (q11EdgeS002G009082E2AtanDown ^ 2) = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082E2AtanDown ^ 2)) = N3.frac (-8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082E2AtanH1 = N3.frac (163751134165736769709765798457701762181487557569383162108597144239353260069198717834099414768591797) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4eae12cdaf60e7e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082E2AtanH2 = N3.frac (135338670962215304170285865452473339875548831936974318539674946798810773877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a2c4756668de3a06
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-8865014892581142722025 : Int) * (135338670962215304170285865452473339875548831936974318539674946798810773877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-239955866724435544883624305784583547640230217359700392441686520985886271970201505889555308508185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082E2AtanDown ^ 2)) * q11EdgeS002G009082E2AtanH2) = N3.frac (-239955866724435544883624305784583547640230217359700392441686520985886271970201505889555308508185) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-239955866724435544883624305784583547640230217359700392441686520985886271970201505889555308508185 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163751134165736769709765798457701762181487557569383162108597144239353260069198717834099414768591797 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082E2AtanDown ^ 2)) * q11EdgeS002G009082E2AtanH2)) = N3.frac (163751134165736769709765798457701762181487557569383162108597144239353260069198717834099414768591797) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163751134165736769709765798457701762181487557569383162108597144239353260069198717834099414768591797 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163751134165736769709765798457701762181487557569383162108597144239353260069198717834099414768591797 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082E2AtanDown ^ 2)) * q11EdgeS002G009082E2AtanH2)) = q11EdgeS002G009082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082E2AtanDown ^ 2) 1 4 q11EdgeS002G009082E2AtanH2 q11EdgeS002G009082E2AtanH1 q11EdgeS002G009082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d6939f5724243803 : q11EdgeS002G009082E2AtanH0 = N3.frac (198349355198339858323681507722565727450329184063361851175755335777450356679956907024553102475879013200385504293106668246977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G009082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082E2AtanH0_exact : hsum (-q11EdgeS002G009082E2AtanDown ^ 2) 0 6 = q11EdgeS002G009082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G009082E2AtanDown = N3.frac (-94154208045) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94154208045 : Int) * (-94154208045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8865014892581142722025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanDown) = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082E2AtanDown ^ 2) = (q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanDown) := pow_two q11EdgeS002G009082E2AtanDown
  have hBridge8 : (q11EdgeS002G009082E2AtanDown ^ 2) = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082E2AtanDown ^ 2)) = N3.frac (-8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082E2AtanH0 = N3.frac (198349355198339858323681507722565727450329184063361851175755335777450356679956907024553102475879013200385504293106668246977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d6939f5724243803
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082E2AtanH1 = N3.frac (163751134165736769709765798457701762181487557569383162108597144239353260069198717834099414768591797) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4eae12cdaf60e7e2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-8865014892581142722025 : Int) * (163751134165736769709765798457701762181487557569383162108597144239353260069198717834099414768591797 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-483885414352103079824268521666186873058161984488359312205434676179510215339864961929589726691599820179039948794888742975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082E2AtanDown ^ 2)) * q11EdgeS002G009082E2AtanH1) = N3.frac (-483885414352103079824268521666186873058161984488359312205434676179510215339864961929589726691599820179039948794888742975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-483885414352103079824268521666186873058161984488359312205434676179510215339864961929589726691599820179039948794888742975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198349355198339858323681507722565727450329184063361851175755335777450356679956907024553102475879013200385504293106668246977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082E2AtanDown ^ 2)) * q11EdgeS002G009082E2AtanH1)) = N3.frac (198349355198339858323681507722565727450329184063361851175755335777450356679956907024553102475879013200385504293106668246977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198349355198339858323681507722565727450329184063361851175755335777450356679956907024553102475879013200385504293106668246977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198349355198339858323681507722565727450329184063361851175755335777450356679956907024553102475879013200385504293106668246977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082E2AtanDown ^ 2)) * q11EdgeS002G009082E2AtanH1)) = q11EdgeS002G009082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082E2AtanDown ^ 2) 0 5 q11EdgeS002G009082E2AtanH1 q11EdgeS002G009082E2AtanH0 q11EdgeS002G009082E2AtanH1_exact hBridge33
theorem q11EdgeS002G009082E2AtanP0_exact : (q11EdgeS002G009082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G009082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G009082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3c25c85c73342110 : q11EdgeS002G009082E2AtanP1 = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G009082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082E2AtanP1_exact : (q11EdgeS002G009082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G009082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G009082E2AtanP1 = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3c25c85c73342110
  have hBridge2 : q11EdgeS002G009082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082E2AtanDown = N3.frac (-94154208045) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94154208045 : Int) * (-94154208045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8865014892581142722025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanDown) = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082E2AtanDown ^ 2) = (q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanDown) := pow_two q11EdgeS002G009082E2AtanDown
  have hBridge10 : (q11EdgeS002G009082E2AtanDown ^ 2) = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8865014892581142722025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8865014892581142722025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082E2AtanP0 * (q11EdgeS002G009082E2AtanDown ^ 2)) = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8865014892581142722025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8865014892581142722025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082E2AtanP0 * (q11EdgeS002G009082E2AtanDown ^ 2)) = q11EdgeS002G009082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082E2AtanDown ^ 2) 0 q11EdgeS002G009082E2AtanP0 q11EdgeS002G009082E2AtanP1 q11EdgeS002G009082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8a3f095303045940 : q11EdgeS002G009082E2AtanP2 = N3.frac (78588489045685449434595809655962626420100625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G009082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082E2AtanP2_exact : (q11EdgeS002G009082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G009082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G009082E2AtanP2 = N3.frac (78588489045685449434595809655962626420100625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8a3f095303045940
  have hBridge2 : q11EdgeS002G009082E2AtanP1 = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3c25c85c73342110
  have hBridge3 : q11EdgeS002G009082E2AtanDown = N3.frac (-94154208045) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94154208045 : Int) * (-94154208045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8865014892581142722025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanDown) = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082E2AtanDown ^ 2) = (q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanDown) := pow_two q11EdgeS002G009082E2AtanDown
  have hBridge10 : (q11EdgeS002G009082E2AtanDown ^ 2) = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8865014892581142722025 : Int) * (8865014892581142722025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (78588489045685449434595809655962626420100625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082E2AtanP1 * (q11EdgeS002G009082E2AtanDown ^ 2)) = N3.frac (78588489045685449434595809655962626420100625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78588489045685449434595809655962626420100625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (78588489045685449434595809655962626420100625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082E2AtanP1 * (q11EdgeS002G009082E2AtanDown ^ 2)) = q11EdgeS002G009082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082E2AtanDown ^ 2) 1 q11EdgeS002G009082E2AtanP1 q11EdgeS002G009082E2AtanP2 q11EdgeS002G009082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cbbe67a98c64be77 : q11EdgeS002G009082E2AtanP3 = N3.frac (696688125775451506029246369267262585838749588252952958386903765625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G009082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082E2AtanP3_exact : (q11EdgeS002G009082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G009082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G009082E2AtanP3 = N3.frac (696688125775451506029246369267262585838749588252952958386903765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cbbe67a98c64be77
  have hBridge2 : q11EdgeS002G009082E2AtanP2 = N3.frac (78588489045685449434595809655962626420100625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8a3f095303045940
  have hBridge3 : q11EdgeS002G009082E2AtanDown = N3.frac (-94154208045) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94154208045 : Int) * (-94154208045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8865014892581142722025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanDown) = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082E2AtanDown ^ 2) = (q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanDown) := pow_two q11EdgeS002G009082E2AtanDown
  have hBridge10 : (q11EdgeS002G009082E2AtanDown ^ 2) = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78588489045685449434595809655962626420100625 : Int) * (8865014892581142722025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (696688125775451506029246369267262585838749588252952958386903765625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082E2AtanP2 * (q11EdgeS002G009082E2AtanDown ^ 2)) = N3.frac (696688125775451506029246369267262585838749588252952958386903765625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (696688125775451506029246369267262585838749588252952958386903765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (696688125775451506029246369267262585838749588252952958386903765625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082E2AtanP2 * (q11EdgeS002G009082E2AtanDown ^ 2)) = q11EdgeS002G009082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082E2AtanDown ^ 2) 2 q11EdgeS002G009082E2AtanP2 q11EdgeS002G009082E2AtanP3 q11EdgeS002G009082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_155491714b3f47fb : q11EdgeS002G009082E2AtanP4 = N3.frac (6176150610483821882788738303228435885830268694376067392515027226517744494967035125390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G009082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082E2AtanP4_exact : (q11EdgeS002G009082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G009082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G009082E2AtanP4 = N3.frac (6176150610483821882788738303228435885830268694376067392515027226517744494967035125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_155491714b3f47fb
  have hBridge2 : q11EdgeS002G009082E2AtanP3 = N3.frac (696688125775451506029246369267262585838749588252952958386903765625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cbbe67a98c64be77
  have hBridge3 : q11EdgeS002G009082E2AtanDown = N3.frac (-94154208045) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94154208045 : Int) * (-94154208045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8865014892581142722025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanDown) = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082E2AtanDown ^ 2) = (q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanDown) := pow_two q11EdgeS002G009082E2AtanDown
  have hBridge10 : (q11EdgeS002G009082E2AtanDown ^ 2) = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (696688125775451506029246369267262585838749588252952958386903765625 : Int) * (8865014892581142722025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6176150610483821882788738303228435885830268694376067392515027226517744494967035125390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082E2AtanP3 * (q11EdgeS002G009082E2AtanDown ^ 2)) = N3.frac (6176150610483821882788738303228435885830268694376067392515027226517744494967035125390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6176150610483821882788738303228435885830268694376067392515027226517744494967035125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6176150610483821882788738303228435885830268694376067392515027226517744494967035125390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082E2AtanP3 * (q11EdgeS002G009082E2AtanDown ^ 2)) = q11EdgeS002G009082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082E2AtanDown ^ 2) 3 q11EdgeS002G009082E2AtanP3 q11EdgeS002G009082E2AtanP4 q11EdgeS002G009082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_19ae2a275ec78b4e : q11EdgeS002G009082E2AtanP5 = N3.frac (54751667140763197293410577299200003681306096836079828559228176310366289283269293733443579647600795003916015625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G009082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082E2AtanP5_exact : (q11EdgeS002G009082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G009082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G009082E2AtanP5 = N3.frac (54751667140763197293410577299200003681306096836079828559228176310366289283269293733443579647600795003916015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_19ae2a275ec78b4e
  have hBridge2 : q11EdgeS002G009082E2AtanP4 = N3.frac (6176150610483821882788738303228435885830268694376067392515027226517744494967035125390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_155491714b3f47fb
  have hBridge3 : q11EdgeS002G009082E2AtanDown = N3.frac (-94154208045) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94154208045 : Int) * (-94154208045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8865014892581142722025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanDown) = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082E2AtanDown ^ 2) = (q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanDown) := pow_two q11EdgeS002G009082E2AtanDown
  have hBridge10 : (q11EdgeS002G009082E2AtanDown ^ 2) = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6176150610483821882788738303228435885830268694376067392515027226517744494967035125390625 : Int) * (8865014892581142722025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (54751667140763197293410577299200003681306096836079828559228176310366289283269293733443579647600795003916015625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082E2AtanP4 * (q11EdgeS002G009082E2AtanDown ^ 2)) = N3.frac (54751667140763197293410577299200003681306096836079828559228176310366289283269293733443579647600795003916015625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54751667140763197293410577299200003681306096836079828559228176310366289283269293733443579647600795003916015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (54751667140763197293410577299200003681306096836079828559228176310366289283269293733443579647600795003916015625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082E2AtanP4 * (q11EdgeS002G009082E2AtanDown ^ 2)) = q11EdgeS002G009082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082E2AtanDown ^ 2) 4 q11EdgeS002G009082E2AtanP4 q11EdgeS002G009082E2AtanP5 q11EdgeS002G009082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0cfbf6887f6cd7bf : q11EdgeS002G009082E2AtanP6 = N3.frac (485374344596511337129208734538759907808817133456486008800912358816503964785045181972177315669121836433921293102059461354804931640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G009082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082E2AtanP6_exact : (q11EdgeS002G009082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G009082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G009082E2AtanP6 = N3.frac (485374344596511337129208734538759907808817133456486008800912358816503964785045181972177315669121836433921293102059461354804931640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0cfbf6887f6cd7bf
  have hBridge2 : q11EdgeS002G009082E2AtanP5 = N3.frac (54751667140763197293410577299200003681306096836079828559228176310366289283269293733443579647600795003916015625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_19ae2a275ec78b4e
  have hBridge3 : q11EdgeS002G009082E2AtanDown = N3.frac (-94154208045) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94154208045 : Int) * (-94154208045 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8865014892581142722025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanDown) = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082E2AtanDown ^ 2) = (q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanDown) := pow_two q11EdgeS002G009082E2AtanDown
  have hBridge10 : (q11EdgeS002G009082E2AtanDown ^ 2) = N3.frac (8865014892581142722025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54751667140763197293410577299200003681306096836079828559228176310366289283269293733443579647600795003916015625 : Int) * (8865014892581142722025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (485374344596511337129208734538759907808817133456486008800912358816503964785045181972177315669121836433921293102059461354804931640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082E2AtanP5 * (q11EdgeS002G009082E2AtanDown ^ 2)) = N3.frac (485374344596511337129208734538759907808817133456486008800912358816503964785045181972177315669121836433921293102059461354804931640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (485374344596511337129208734538759907808817133456486008800912358816503964785045181972177315669121836433921293102059461354804931640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (485374344596511337129208734538759907808817133456486008800912358816503964785045181972177315669121836433921293102059461354804931640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082E2AtanP5 * (q11EdgeS002G009082E2AtanDown ^ 2)) = q11EdgeS002G009082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082E2AtanDown ^ 2) 5 q11EdgeS002G009082E2AtanP5 q11EdgeS002G009082E2AtanP6 q11EdgeS002G009082E2AtanP5_exact hBridge19
def q11EdgeS002G009082E2AtanSeries : QI := ⟨((-293503668037926005012409557626765406029301574505280606933962635845836017350753532974273905622202871926304555093151895049758095430443472302310292816095838495545 : Rat) / (1001 * 2 ^ 520)), ((-293503668034794096907842039203849768445833964022294935189330801056727401222472991459856209707806152994115304049112320301211380844514005293726836397452972498119 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS002G009082E2AtanShifted : QI := ⟨((619655259213311081501277543233470346607778924539637566705626941348873197444107414277876831397984947508242484992201303618649385654030145620306997015912964518906501779517525107 : Rat) / (477313995361328125 * 2 ^ 520)), ((123931051842960898332650237274071675498486789606959906706019796224642034936140749220220376300586144869144662478499944786049904614725258934588346040683043436470794803722232809 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G009082E2AtanPositive : QI := ⟨((390766125456161255666749065567381623544389495147082905691486477701416124045741509726637533648300240719448155877007901756399633506602120963347293336619510877828870079214345239 : Rat) / (95462799072265625 * 2 ^ 520)), ((1953830627282299688503910630970056243636310506446887562160326575001640367100985817105073293171949678508316990191383504246868398879635972947071766055105885248707777275457778573 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS002G009082E2AtanValue : QI := ⟨((1311247960963 : Rat) / 1099511627776), ((1311247960965 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_668d5d83ce009705 : q11EdgeS002G009082E2AtanSeries.lo = N3.frac (-293503668037926005012409557626765406029301574505280606933962635845836017350753532974273905622202871926304555093151895049758095430443472302310292816095838495545) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c7614ab58d0e7b8d : q11EdgeS002G009082E2AtanSeries.hi = N3.frac (-293503668034794096907842039203849768445833964022294935189330801056727401222472991459856209707806152994115304049112320301211380844514005293726836397452972498119) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082E2AtanSeries_exact : atser q11EdgeS002G009082E2AtanRatio = q11EdgeS002G009082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G009082E2AtanRatio q11EdgeS002G009082E2AtanDown q11EdgeS002G009082E2AtanUp q11EdgeS002G009082E2AtanH0 q11EdgeS002G009082E2AtanP6 q11EdgeS002G009082E2AtanSeries
    q11EdgeS002G009082E2AtanDown_exact q11EdgeS002G009082E2AtanUp_exact q11EdgeS002G009082E2AtanH0_exact q11EdgeS002G009082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082E2AtanDown = N3.frac (-94154208045) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G009082E2AtanUp = N3.frac (-23538552011) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G009082E2AtanH0 = N3.frac (198349355198339858323681507722565727450329184063361851175755335777450356679956907024553102475879013200385504293106668246977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d6939f5724243803
  have hBridge7 : q11EdgeS002G009082E2AtanP6 = N3.frac (485374344596511337129208734538759907808817133456486008800912358816503964785045181972177315669121836433921293102059461354804931640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0cfbf6887f6cd7bf
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-94154208045 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94154208044 rfl
  have hBridge11 : q11EdgeS002G009082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-94154208045 : Int) * (198349355198339858323681507722565727450329184063361851175755335777450356679956907024553102475879013200385504293106668246977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (-18675426454936093259223733628429727643545061400036870197718395744808892702504118105624494733664117203118398045415405901502667900329965 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanH0) = N3.frac (-18675426454936093259223733628429727643545061400036870197718395744808892702504118105624494733664117203118398045415405901502667900329965) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G009082E2AtanDown) = N3.frac (94154208045) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-94154208045) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (94154208045 : Int) * (485374344596511337129208734538759907808817133456486008800912358816503964785045181972177315669121836433921293102059461354804931640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (45700037020845450017264652237993577476136388468822513627272803217820804279938497768133266381140135770051886325886729942360941094083409423828125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G009082E2AtanDown) * q11EdgeS002G009082E2AtanP6) = N3.frac (45700037020845450017264652237993577476136388468822513627272803217820804279938497768133266381140135770051886325886729942360941094083409423828125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (45700037020845450017264652237993577476136388468822513627272803217820804279938497768133266381140135770051886325886729942360941094083409423828125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (45700037020845450017264652237993577476136388468822513627272803217820804279938497768133266381140135770051886325886729942360941094083409423828125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G009082E2AtanDown) * q11EdgeS002G009082E2AtanP6) / (13 : Rat)) = N3.frac (45700037020845450017264652237993577476136388468822513627272803217820804279938497768133266381140135770051886325886729942360941094083409423828125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-18675426454936093259223733628429727643545061400036870197718395744808892702504118105624494733664117203118398045415405901502667900329965 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (45700037020845450017264652237993577476136388468822513627272803217820804279938497768133266381140135770051886325886729942360941094083409423828125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-293503668037926005012409557626765406029301574505280606933962635845836017350753532974273905622202871926304555093151895049758095430443472302310292816095838495545 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanH0) - (((-q11EdgeS002G009082E2AtanDown) * q11EdgeS002G009082E2AtanP6) / (13 : Rat))) = N3.frac (-293503668037926005012409557626765406029301574505280606933962635845836017350753532974273905622202871926304555093151895049758095430443472302310292816095838495545) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-18675426454936093259223733628429727643545061400036870197718395744808892702504118105624494733664117203118398045415405901502667900329965 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (45700037020845450017264652237993577476136388468822513627272803217820804279938497768133266381140135770051886325886729942360941094083409423828125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-293503668037918967206708347427462747272856923494349281930138437178737417339057988570414795093546579403281859512243307059263908874032348717381803971044568964295 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanH0) + (((-q11EdgeS002G009082E2AtanDown) * q11EdgeS002G009082E2AtanP6) / (13 : Rat))) = N3.frac (-293503668037918967206708347427462747272856923494349281930138437178737417339057988570414795093546579403281859512243307059263908874032348717381803971044568964295) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-23538552011 : Int) * 1099511627776 - (-94154208045 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G009082E2AtanUp - q11EdgeS002G009082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-293503668037918967206708347427462747272856923494349281930138437178737417339057988570414795093546579403281859512243307059263908874032348717381803971044568964295 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-293503668034794096907842039203849768445833964022294935189330801056727401222472991459856209707806152994115304049112320301211380844514005293726836397452972498119 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanH0) + (((-q11EdgeS002G009082E2AtanDown) * q11EdgeS002G009082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G009082E2AtanUp - q11EdgeS002G009082E2AtanDown)) = N3.frac (-293503668034794096907842039203849768445833964022294935189330801056727401222472991459856209707806152994115304049112320301211380844514005293726836397452972498119) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G009082E2AtanSeries.lo = N3.frac (-293503668037926005012409557626765406029301574505280606933962635845836017350753532974273905622202871926304555093151895049758095430443472302310292816095838495545) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_668d5d83ce009705
  have hBridge53 : q11EdgeS002G009082E2AtanSeries.hi = N3.frac (-293503668034794096907842039203849768445833964022294935189330801056727401222472991459856209707806152994115304049112320301211380844514005293726836397452972498119) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7614ab58d0e7b8d
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-293503668037926005012409557626765406029301574505280606933962635845836017350753532974273905622202871926304555093151895049758095430443472302310292816095838495545 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-293503668037926005012409557626765406029301574505280606933962635845836017350753532974273905622202871926304555093151895049758095430443472302310292816095838495545 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanH0) - (((-q11EdgeS002G009082E2AtanDown) * q11EdgeS002G009082E2AtanP6) / (13 : Rat))) = q11EdgeS002G009082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-293503668034794096907842039203849768445833964022294935189330801056727401222472991459856209707806152994115304049112320301211380844514005293726836397452972498119 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-293503668034794096907842039203849768445833964022294935189330801056727401222472991459856209707806152994115304049112320301211380844514005293726836397452972498119 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G009082E2AtanDown * q11EdgeS002G009082E2AtanH0) + (((-q11EdgeS002G009082E2AtanDown) * q11EdgeS002G009082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G009082E2AtanUp - q11EdgeS002G009082E2AtanDown)) = q11EdgeS002G009082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_84583207bee75da2 : q11EdgeS002G009082E2AtanShifted.lo = N3.frac (619655259213311081501277543233470346607778924539637566705626941348873197444107414277876831397984947508242484992201303618649385654030145620306997015912964518906501779517525107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d6b4065a6c42f4cf : q11EdgeS002G009082E2AtanShifted.hi = N3.frac (123931051842960898332650237274071675498486789606959906706019796224642034936140749220220376300586144869144662478499944786049904614725258934588346040683043436470794803722232809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082E2AtanShifted_exact : atanS q11EdgeS002G009082E2AtanReduced = q11EdgeS002G009082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G009082E2AtanReduced q11EdgeS002G009082E2AtanRatio q11EdgeS002G009082E2AtanIndex q11EdgeS002G009082E2AtanSeries q11EdgeS002G009082E2AtanShifted
    q11EdgeS002G009082E2AtanIndex_exact q11EdgeS002G009082E2AtanRatio_exact q11EdgeS002G009082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G009082E2AtanSeries.lo = N3.frac (-293503668037926005012409557626765406029301574505280606933962635845836017350753532974273905622202871926304555093151895049758095430443472302310292816095838495545) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_668d5d83ce009705
  have hBridge9 : q11EdgeS002G009082E2AtanSeries.hi = N3.frac (-293503668034794096907842039203849768445833964022294935189330801056727401222472991459856209707806152994115304049112320301211380844514005293726836397452972498119) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7614ab58d0e7b8d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-293503668037926005012409557626765406029301574505280606933962635845836017350753532974273905622202871926304555093151895049758095430443472302310292816095838495545 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (619655259213311081501277543233470346607778924539637566705626941348873197444107414277876831397984947508242484992201303618649385654030145620306997015912964518906501779517525107 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G009082E2AtanSeries.lo) = N3.frac (619655259213311081501277543233470346607778924539637566705626941348873197444107414277876831397984947508242484992201303618649385654030145620306997015912964518906501779517525107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-293503668034794096907842039203849768445833964022294935189330801056727401222472991459856209707806152994115304049112320301211380844514005293726836397452972498119 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (123931051842960898332650237274071675498486789606959906706019796224642034936140749220220376300586144869144662478499944786049904614725258934588346040683043436470794803722232809 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G009082E2AtanSeries.hi) = N3.frac (123931051842960898332650237274071675498486789606959906706019796224642034936140749220220376300586144869144662478499944786049904614725258934588346040683043436470794803722232809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G009082E2AtanShifted.lo = N3.frac (619655259213311081501277543233470346607778924539637566705626941348873197444107414277876831397984947508242484992201303618649385654030145620306997015912964518906501779517525107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84583207bee75da2
  have hBridge21 : q11EdgeS002G009082E2AtanShifted.hi = N3.frac (123931051842960898332650237274071675498486789606959906706019796224642034936140749220220376300586144869144662478499944786049904614725258934588346040683043436470794803722232809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6b4065a6c42f4cf
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (619655259213311081501277543233470346607778924539637566705626941348873197444107414277876831397984947508242484992201303618649385654030145620306997015912964518906501779517525107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (619655259213311081501277543233470346607778924539637566705626941348873197444107414277876831397984947508242484992201303618649385654030145620306997015912964518906501779517525107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G009082E2AtanSeries.lo) = q11EdgeS002G009082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (123931051842960898332650237274071675498486789606959906706019796224642034936140749220220376300586144869144662478499944786049904614725258934588346040683043436470794803722232809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (123931051842960898332650237274071675498486789606959906706019796224642034936140749220220376300586144869144662478499944786049904614725258934588346040683043436470794803722232809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G009082E2AtanSeries.hi) = q11EdgeS002G009082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G009082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0c77177b40377d03 : q11EdgeS002G009082E2AtanPositive.lo = N3.frac (390766125456161255666749065567381623544389495147082905691486477701416124045741509726637533648300240719448155877007901756399633506602120963347293336619510877828870079214345239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1208cb8aeb14695f : q11EdgeS002G009082E2AtanPositive.hi = N3.frac (1953830627282299688503910630970056243636310506446887562160326575001640367100985817105073293171949678508316990191383504246868398879635972947071766055105885248707777275457778573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082E2AtanPositive_exact : atanP q11EdgeS002G009082E2AtanMagnitude = q11EdgeS002G009082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G009082E2AtanMagnitude q11EdgeS002G009082E2AtanReduced q11EdgeS002G009082E2AtanShifted q11EdgeS002G009082E2AtanPositive
    q11EdgeS002G009082E2AtanReduced_exact q11EdgeS002G009082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082E2AtanMagnitude = N3.frac (123823706509437727361) (49201843662500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt7 : (1 : Int) * 49201843662500000000 < (123823706509437727361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74621862846937727360 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G009082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G009082E2AtanShifted.lo = N3.frac (619655259213311081501277543233470346607778924539637566705626941348873197444107414277876831397984947508242484992201303618649385654030145620306997015912964518906501779517525107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84583207bee75da2
  have hBridge24 : q11EdgeS002G009082E2AtanShifted.hi = N3.frac (123931051842960898332650237274071675498486789606959906706019796224642034936140749220220376300586144869144662478499944786049904614725258934588346040683043436470794803722232809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6b4065a6c42f4cf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (123931051842960898332650237274071675498486789606959906706019796224642034936140749220220376300586144869144662478499944786049904614725258934588346040683043436470794803722232809 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (390766125456161255666749065567381623544389495147082905691486477701416124045741509726637533648300240719448155877007901756399633506602120963347293336619510877828870079214345239 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082E2AtanShifted.hi) = N3.frac (390766125456161255666749065567381623544389495147082905691486477701416124045741509726637533648300240719448155877007901756399633506602120963347293336619510877828870079214345239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (619655259213311081501277543233470346607778924539637566705626941348873197444107414277876831397984947508242484992201303618649385654030145620306997015912964518906501779517525107 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1953830627282299688503910630970056243636310506446887562160326575001640367100985817105073293171949678508316990191383504246868398879635972947071766055105885248707777275457778573 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082E2AtanShifted.lo) = N3.frac (1953830627282299688503910630970056243636310506446887562160326575001640367100985817105073293171949678508316990191383504246868398879635972947071766055105885248707777275457778573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G009082E2AtanPositive.lo = N3.frac (390766125456161255666749065567381623544389495147082905691486477701416124045741509726637533648300240719448155877007901756399633506602120963347293336619510877828870079214345239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c77177b40377d03
  have hBridge46 : q11EdgeS002G009082E2AtanPositive.hi = N3.frac (1953830627282299688503910630970056243636310506446887562160326575001640367100985817105073293171949678508316990191383504246868398879635972947071766055105885248707777275457778573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1208cb8aeb14695f
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (390766125456161255666749065567381623544389495147082905691486477701416124045741509726637533648300240719448155877007901756399633506602120963347293336619510877828870079214345239 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (390766125456161255666749065567381623544389495147082905691486477701416124045741509726637533648300240719448155877007901756399633506602120963347293336619510877828870079214345239 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082E2AtanShifted.hi) = q11EdgeS002G009082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1953830627282299688503910630970056243636310506446887562160326575001640367100985817105073293171949678508316990191383504246868398879635972947071766055105885248707777275457778573 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1953830627282299688503910630970056243636310506446887562160326575001640367100985817105073293171949678508316990191383504246868398879635972947071766055105885248707777275457778573 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082E2AtanShifted.lo) = q11EdgeS002G009082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G009082E2AtanValue_exact : atanI q11EdgeS002G009082E2AtanArgument = q11EdgeS002G009082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G009082E2AtanArgument q11EdgeS002G009082E2AtanMagnitude q11EdgeS002G009082E2AtanPositive q11EdgeS002G009082E2AtanValue
    q11EdgeS002G009082E2AtanMagnitude_exact q11EdgeS002G009082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082E2AtanArgument = N3.frac (123823706509437727361) (49201843662500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt7 : (0 : Int) * 49201843662500000000 ≤ (123823706509437727361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123823706509437727361 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G009082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082E2AtanPositive.lo = N3.frac (390766125456161255666749065567381623544389495147082905691486477701416124045741509726637533648300240719448155877007901756399633506602120963347293336619510877828870079214345239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c77177b40377d03
  have hBridge10 : q11EdgeS002G009082E2AtanPositive.hi = N3.frac (1953830627282299688503910630970056243636310506446887562160326575001640367100985817105073293171949678508316990191383504246868398879635972947071766055105885248707777275457778573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1208cb8aeb14695f
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1311247960963 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (390766125456161255666749065567381623544389495147082905691486477701416124045741509726637533648300240719448155877007901756399633506602120963347293336619510877828870079214345239 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 95460206121954413639677150994728015990989298373800019891950848749886822187987350081917298053604671788225802309775577844973745708885794325266903315497900763786796942925758464 rfl
  have hInt13 : (390766125456161255666749065567381623544389495147082905691486477701416124045741509726637533648300240719448155877007901756399633506602120963347293336619510877828870079214345239 : Int) * 1099511627776 < ((1311247960963 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 232206193728449387548643137657714659145896570435110765535326617196536170832120572861898038188218334342577954771393185263048901671357333519371282296198636836213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS002G009082E2AtanPositive.lo) = N3.frac (1311247960963) 1099511627776 := root129_rdn_cert (1311247960963 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1311247960965 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1953830627282299688503910630970056243636310506446887562160326575001640367100985817105073293171949678508316990191383504246868398879635972947071766055105885248707777275457778573 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 480990878493438661180953099136530980038911833222541927244069566042522882993100695062919244233009723960518187126063966218514489083412069592294022150363560689444454360204443647 rfl
  have hInt17 : (1953830627282299688503910630970056243636310506446887562160326575001640367100985817105073293171949678508316990191383504246868398879635972947071766055105885248707777275457778573 : Int) * 1099511627776 ≤ (1311247960965 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1157341120758580344760648344125682395645517510822011999892317763689592082107438919656157436976105306693500598279779849321598747817803569630896905908119127310555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS002G009082E2AtanPositive.hi) = N3.frac (1311247960965) 1099511627776 := root129_rup_cert (1311247960965 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G009082E2AtanValue.lo = N3.frac (1311247960963) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G009082E2AtanValue.hi = N3.frac (1311247960965) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1311247960963 : Int) * 1099511627776 = (1311247960963 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G009082E2AtanPositive.lo) = q11EdgeS002G009082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1311247960965 : Int) * 1099511627776 = (1311247960965 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G009082E2AtanPositive.hi) = q11EdgeS002G009082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G009082E2 : EV := ⟨⟨((-599816144871 : Rat) / 1099511627776), ((-149954036205 : Rat) / 274877906944)⟩, ⟨((-1884918713597 : Rat) / 2199023255552), ((-1840740931 : Rat) / 2147483648)⟩, ⟨((1311247960963 : Rat) / 1099511627776), ((1311247960965 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G009082E2AtU_exact : edge q11EdgeS002G009082E2U q11EdgeS002G009082Y = q11EdgeS002G009082E2 := by
  refine q11Edge082_exact q11EdgeS002G009082E2U q11EdgeS002G009082Y q11EdgeS002G009082E2LogArgument q11EdgeS002G009082E2AtanArgument q11EdgeS002G009082E2LogValue q11EdgeS002G009082E2AtanValue q11EdgeS002G009082E2
    q11EdgeS002G009082E2LogArgument_exact q11EdgeS002G009082E2AtanArgument_exact q11EdgeS002G009082E2LogValue_exact q11EdgeS002G009082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082E2U = N3.frac (123823706509437727361) (313977208394829445000) := rfl
  have hBridge5 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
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
  have hInt17 : 0 < (313977208394829445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313977208394829444999 rfl
  have hInt18 : (0 : Int) * 313977208394829445000 ≤ (123823706509437727361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123823706509437727361 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G009082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62795441678965889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62795441678965888 rfl
  have hInt22 : (0 : Int) * 62795441678965889 ≤ (9840368732500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9840368732500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G009082E2LogValue.lo = N3.frac (-1884918713597) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G009082E2LogValue.hi = N3.frac (-1840740931) (1073741824) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1884918713597 : Int) * (2199023255552 : Int) = (-1884918713597 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082E2LogValue.lo) = N3.frac (-1884918713597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1840740931 : Int) * (2147483648 : Int) = (-1840740931 : Int) * 2 * 1073741824 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082E2LogValue.hi) = N3.frac (-1840740931) (2147483648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G009082E2AtanValue.lo = N3.frac (1311247960963) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G009082E2AtanValue.hi = N3.frac (1311247960965) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1884918713597 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4083941969149 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4083941969149) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (123823706509437727361 : Int) * (-4083941969149 : Int) * (690443182973526590347689328640000 : Int) = (-505688831789480961631473735185789 : Int) * 313977208394829445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082E2LogValue.lo) - (1 : Rat))) = N3.frac (-505688831789480961631473735185789) (690443182973526590347689328640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9840368732500000 : Int) * (1311247960963 : Int) * (2157634946792270594836529152 : Int) = (403223857362958930918671875 : Int) * 62795441678965889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G009082Y * q11EdgeS002G009082E2AtanValue.lo) = N3.frac (403223857362958930918671875) (2157634946792270594836529152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (690443182973526590347689328640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-505688831789480961631473735185789 : Int) * 2157634946792270594836529152 + (403223857362958930918671875 : Int) * 690443182973526590347689328640000) * (690443182973526590347689328640000 : Int) = (-376657197433334103737498735185789 : Int) * 690443182973526590347689328640000 * 2157634946792270594836529152 := rfl
  have hBridge57 : ((q11EdgeS002G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082E2AtanValue.lo)) = N3.frac (-376657197433334103737498735185789) (690443182973526590347689328640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1840740931 : Int) * 1 - (1 : Int) * 2147483648) * (2147483648 : Int) = (-3988224579 : Int) * 2147483648 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082E2LogValue.hi) - (1 : Rat)) = N3.frac (-3988224579) (2147483648) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (674260920872584560886415360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (123823706509437727361 : Int) * (-3988224579 : Int) * (674260920872584560886415360000 : Int) = (-493836749763821839731041006019 : Int) * 313977208394829445000 * 2147483648 := rfl
  have hBridge67 : (q11EdgeS002G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082E2LogValue.hi) - (1 : Rat))) = N3.frac (-493836749763821839731041006019) (674260920872584560886415360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9840368732500000 : Int) * (1311247960965 : Int) * (2157634946792270594836529152 : Int) = (403223857363573953964453125 : Int) * 62795441678965889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G009082Y * q11EdgeS002G009082E2AtanValue.hi) = N3.frac (403223857363573953964453125) (2157634946792270594836529152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (674260920872584560886415360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1348521841745169121772830720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-493836749763821839731041006019 : Int) * 2157634946792270594836529152 + (403223857363573953964453125 : Int) * 674260920872584560886415360000) * (1348521841745169121772830720000 : Int) = (-735658588675409958234298808913 : Int) * 674260920872584560886415360000 * 2157634946792270594836529152 := rfl
  have hBridge77 : ((q11EdgeS002G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082E2AtanValue.hi)) = N3.frac (-735658588675409958234298808913) (1348521841745169121772830720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (690443182973526590347689328640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-599816144871 : Int) * 690443182973526590347689328640000 ≤ (-376657197433334103737498735185789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171796230489012872762940232564736 rfl
  have hInt80 : (-376657197433334103737498735185789 : Int) * 1099511627776 < ((-599816144871 : Int)+1) * 690443182973526590347689328640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 518646952484513717584749096075263 rfl
  have hBridge81 : (rdn ((q11EdgeS002G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082E2AtanValue.lo))) = N3.frac (-599816144871) 1099511627776 := root129_rdn_cert (-599816144871 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1348521841745169121772830720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-599816144820 : Int)-1) * 1348521841745169121772830720000 < (-735658588675409958234298808913 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 607162440115557228727093952511 rfl
  have hInt84 : (-735658588675409958234298808913 : Int) * 1099511627776 ≤ (-599816144820 : Int) * 1348521841745169121772830720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 741359401629611893045736767488 rfl
  have hBridge85 : (rup ((q11EdgeS002G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082E2AtanValue.hi))) = N3.frac (-599816144820) 1099511627776 := root129_rup_cert (-599816144820 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G009082E2.g.lo = N3.frac (-599816144871) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-599816144871 : Int) * 1099511627776 = (-599816144871 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082E2AtanValue.lo))) = q11EdgeS002G009082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G009082E2.g.hi = N3.frac (-149954036205) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-599816144820 : Int) * 274877906944 = (-149954036205 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082E2AtanValue.hi))) = q11EdgeS002G009082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G009082E2.l.lo = N3.frac (-1884918713597) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1884918713597 : Int) * 2199023255552 = (-1884918713597 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082E2LogValue.lo) = q11EdgeS002G009082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G009082E2.l.hi = N3.frac (-1840740931) (2147483648) := rfl
  have hInt102 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1840740931 : Int) * 2147483648 = (-1840740931 : Int) * 2147483648 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082E2LogValue.hi) = q11EdgeS002G009082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G009082E2.a.lo = N3.frac (1311247960963) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1311247960963 : Int) * 1099511627776 = (1311247960963 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G009082E2AtanValue.lo = q11EdgeS002G009082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G009082E2.a.hi = N3.frac (1311247960965) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1311247960965 : Int) * 1099511627776 = (1311247960965 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G009082E2AtanValue.hi = q11EdgeS002G009082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G009082E2_exact : edge (q11EdgeS002G009082X - 2) q11EdgeS002G009082Y = q11EdgeS002G009082E2 := by
  rw [q11EdgeS002G009082E2U_exact]
  exact q11EdgeS002G009082E2AtU_exact

end Li2Lean.P0.Q11Data
end
