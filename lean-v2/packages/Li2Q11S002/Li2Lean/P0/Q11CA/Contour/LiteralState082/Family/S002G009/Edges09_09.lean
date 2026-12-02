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
def q11EdgeS002G009082F00U : Rat := ((908766727496511339861 : Rat) / 313977208394829445000)
def q11EdgeS002G009082F00LogArgument : Rat := ((828277786424507591148160970504565447499321 : Rat) / 98581687391410157710469410639008025000000)
def q11EdgeS002G009082F00AtanArgument : Rat := ((908766727496511339861 : Rat) / 49201843662500000000)
theorem q11EdgeS002G009082F00U_exact : q11EdgeS002G009082X + frequencyEdge 0 = q11EdgeS002G009082F00U := by
  have hBridge1 : q11EdgeS002G009082X = N3.frac (751778123299096617361) (313977208394829445000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751778123299096617361 : Int) * 2 + (1 : Int) * 313977208394829445000) * (313977208394829445000 : Int) = (908766727496511339861 : Int) * 313977208394829445000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G009082X + frequencyEdge 0) = N3.frac (908766727496511339861) (313977208394829445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G009082F00U = N3.frac (908766727496511339861) (313977208394829445000) := rfl
  have hInt9 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (908766727496511339861 : Int) * 313977208394829445000 = (908766727496511339861 : Int) * 313977208394829445000 := rfl
  have hBridge12 : (q11EdgeS002G009082X + frequencyEdge 0) = q11EdgeS002G009082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G009082F00LogArgument_exact : q11EdgeS002G009082F00U ^ 2 + q11EdgeS002G009082Y ^ 2 = q11EdgeS002G009082F00LogArgument := by
  have hBridge1 : q11EdgeS002G009082F00U = N3.frac (908766727496511339861) (313977208394829445000) := rfl
  have hInt2 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (908766727496511339861 : Int) * (908766727496511339861 : Int) * (98581687391410157710469410639008025000000 : Int) = (825856965004718499734254720504565447499321 : Int) * 313977208394829445000 * 313977208394829445000 := rfl
  have hBridge6 : (q11EdgeS002G009082F00U * q11EdgeS002G009082F00U) = N3.frac (825856965004718499734254720504565447499321) (98581687391410157710469410639008025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F00U ^ 2) = (q11EdgeS002G009082F00U * q11EdgeS002G009082F00U) := pow_two q11EdgeS002G009082F00U
  have hBridge8 : (q11EdgeS002G009082F00U ^ 2) = N3.frac (825856965004718499734254720504565447499321) (98581687391410157710469410639008025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((825856965004718499734254720504565447499321 : Int) * 3943267495656406308418776425560321 + (96832856791563656556250000000000 : Int) * 98581687391410157710469410639008025000000) * (98581687391410157710469410639008025000000 : Int) = (828277786424507591148160970504565447499321 : Int) * 98581687391410157710469410639008025000000 * 3943267495656406308418776425560321 := rfl
  have hBridge21 : ((q11EdgeS002G009082F00U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = N3.frac (828277786424507591148160970504565447499321) (98581687391410157710469410639008025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G009082F00LogArgument = N3.frac (828277786424507591148160970504565447499321) (98581687391410157710469410639008025000000) := rfl
  have hInt23 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (828277786424507591148160970504565447499321 : Int) * 98581687391410157710469410639008025000000 = (828277786424507591148160970504565447499321 : Int) * 98581687391410157710469410639008025000000 := rfl
  have hBridge26 : ((q11EdgeS002G009082F00U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = q11EdgeS002G009082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G009082F00AtanArgument_exact : q11EdgeS002G009082F00U / q11EdgeS002G009082Y = q11EdgeS002G009082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G009082F00U = N3.frac (908766727496511339861) (313977208394829445000) := rfl
  have hBridge2 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9840368732500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (908766727496511339861 : Int) * 62795441678965889 * (49201843662500000000 : Int) = (908766727496511339861 : Int) * 313977208394829445000 * (9840368732500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G009082F00U / q11EdgeS002G009082Y) = N3.frac (908766727496511339861) (49201843662500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G009082F00AtanArgument = N3.frac (908766727496511339861) (49201843662500000000) := rfl
  have hInt10 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (908766727496511339861 : Int) * 49201843662500000000 = (908766727496511339861 : Int) * 49201843662500000000 := rfl
  have hBridge13 : (q11EdgeS002G009082F00U / q11EdgeS002G009082Y) = q11EdgeS002G009082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G009082F00LogK : Int := 3
def q11EdgeS002G009082F00LogDown : Rat := ((1154754348019 : Rat) / 1099511627776)
def q11EdgeS002G009082F00LogUp : Rat := ((288688587005 : Rat) / 274877906944)
def q11EdgeS002G009082F00LogY : Rat := ((55242720243 : Rat) / 2254265975795)
theorem q11EdgeS002G009082F00LogK_exact : logRed q11EdgeS002G009082F00LogArgument = q11EdgeS002G009082F00LogK := by
  have hBridge1 : q11EdgeS002G009082F00LogArgument = N3.frac (828277786424507591148160970504565447499321) (98581687391410157710469410639008025000000) := rfl
  have hInt2 : (98581687391410157710469410639008025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (20504505222444902168132820454859356955081 : Int) * 828277786424507591148160970504565447499321 + (-172277698290405378603719660628540736429615 : Int) * 98581687391410157710469410639008025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G009082F00LogArgument.num = (828277786424507591148160970504565447499321 : Int) ∧ q11EdgeS002G009082F00LogArgument.den = (98581687391410157710469410639008025000000 : Nat) := N3.canonical hInt2 (20504505222444902168132820454859356955081) (-172277698290405378603719660628540736429615) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 828277786424507591148160970504565447499321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (828277786424507591148160970504565447499321 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 828277786424507591148160970504565447499321 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98581687391410157710469410639008025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98581687391410157710469410639008025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98581687391410157710469410639008025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (788653499131281261683755285112064200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (828277786424507591148160970504565447499321 : Int) * 1 * (788653499131281261683755285112064200000000 : Int) = (828277786424507591148160970504565447499321 : Int) * 98581687391410157710469410639008025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G009082F00LogArgument / pow2z (3 : Int)) = N3.frac (828277786424507591148160970504565447499321) (788653499131281261683755285112064200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (788653499131281261683755285112064200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 788653499131281261683755285112064199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (828277786424507591148160970504565447499321 : Int) * 3 ≤ (4 : Int) * 788653499131281261683755285112064200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 669780637251602273290538228934560457502037 rfl
  have hBridge42 : (q11EdgeS002G009082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (788653499131281261683755285112064200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 788653499131281261683755285112064199999999 rfl
  have hInt45 : (2 : Int) * 788653499131281261683755285112064200000000 ≤ (828277786424507591148160970504565447499321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 907526361010960250076972341289567942497963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G009082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 136 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G009082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G009082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 828277786424507591148160970504565447499321 : Int) - (Nat.log2 98581687391410157710469410639008025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G009082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G009082F00LogDown_exact : rdn (q11EdgeS002G009082F00LogArgument / pow2z q11EdgeS002G009082F00LogK) = q11EdgeS002G009082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G009082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G009082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F00LogArgument = N3.frac (828277786424507591148160970504565447499321) (98581687391410157710469410639008025000000) := rfl
  have hInt10 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (788653499131281261683755285112064200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (828277786424507591148160970504565447499321 : Int) * 1 * (788653499131281261683755285112064200000000 : Int) = (828277786424507591148160970504565447499321 : Int) * 98581687391410157710469410639008025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F00LogArgument / pow2z q11EdgeS002G009082F00LogK) = N3.frac (828277786424507591148160970504565447499321) (788653499131281261683755285112064200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (788653499131281261683755285112064200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1154754348019 : Int) * 788653499131281261683755285112064200000000 ≤ (828277786424507591148160970504565447499321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66740258846597045219526597233481564740096 rfl
  have hInt18 : (828277786424507591148160970504565447499321 : Int) * 1099511627776 < ((1154754348019 : Int)+1) * 788653499131281261683755285112064200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 721913240284684216464228687878582635259903 rfl
  have hBridge19 : (rdn (q11EdgeS002G009082F00LogArgument / pow2z q11EdgeS002G009082F00LogK)) = N3.frac (1154754348019) 1099511627776 := root129_rdn_cert (1154754348019 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082F00LogDown = N3.frac (1154754348019) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1154754348019 : Int) * 1099511627776 = (1154754348019 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G009082F00LogArgument / pow2z q11EdgeS002G009082F00LogK)) = q11EdgeS002G009082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082F00LogUp_exact : rup (q11EdgeS002G009082F00LogArgument / pow2z q11EdgeS002G009082F00LogK) = q11EdgeS002G009082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G009082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G009082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F00LogArgument = N3.frac (828277786424507591148160970504565447499321) (98581687391410157710469410639008025000000) := rfl
  have hInt10 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (788653499131281261683755285112064200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (828277786424507591148160970504565447499321 : Int) * 1 * (788653499131281261683755285112064200000000 : Int) = (828277786424507591148160970504565447499321 : Int) * 98581687391410157710469410639008025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F00LogArgument / pow2z q11EdgeS002G009082F00LogK) = N3.frac (828277786424507591148160970504565447499321) (788653499131281261683755285112064200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (788653499131281261683755285112064200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1154754348020 : Int)-1) * 788653499131281261683755285112064200000000 < (828277786424507591148160970504565447499321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66740258846597045219526597233481564740095 rfl
  have hInt18 : (828277786424507591148160970504565447499321 : Int) * 1099511627776 ≤ (1154754348020 : Int) * 788653499131281261683755285112064200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 721913240284684216464228687878582635259904 rfl
  have hBridge19 : (rup (q11EdgeS002G009082F00LogArgument / pow2z q11EdgeS002G009082F00LogK)) = N3.frac (1154754348020) 1099511627776 := root129_rup_cert (1154754348020 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082F00LogUp = N3.frac (288688587005) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1154754348020 : Int) * 274877906944 = (288688587005 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G009082F00LogArgument / pow2z q11EdgeS002G009082F00LogK)) = q11EdgeS002G009082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082F00LogY_exact : logCoordinate q11EdgeS002G009082F00LogDown = q11EdgeS002G009082F00LogY := by
  have hBridge1 : q11EdgeS002G009082F00LogDown = N3.frac (1154754348019) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1154754348019 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (55242720243 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G009082F00LogDown - (1 : Rat)) = N3.frac (55242720243) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1154754348019 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2254265975795 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G009082F00LogDown + (1 : Rat)) = N3.frac (2254265975795) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55242720243 : Int) * 1099511627776 * (2254265975795 : Int) = (55242720243 : Int) * 1099511627776 * (2254265975795 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G009082F00LogDown - (1 : Rat)) / (q11EdgeS002G009082F00LogDown + (1 : Rat))) = N3.frac (55242720243) (2254265975795) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G009082F00LogDown = ((q11EdgeS002G009082F00LogDown - (1 : Rat)) / (q11EdgeS002G009082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G009082F00LogDown = N3.frac (55242720243) (2254265975795) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G009082F00LogY = N3.frac (55242720243) (2254265975795) := rfl
  have hInt23 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55242720243 : Int) * 2254265975795 = (55242720243 : Int) * 2254265975795 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G009082F00LogDown = q11EdgeS002G009082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G009082F00LogH0 : Rat := ((260993232376191624627723450788230137645900041634049484164934202690085773639453111443055891155537853541053464491786687196499068 : Rat) / 260940978639043223373080168278295022025148443288013750281856196418176922273005003504530241939834065695628090024445223408203125)
def q11EdgeS002G009082F00LogH1 : Rat := ((51367508256435998640295429586381042299248850024610030618501932946863295925098440404592755251889582221 : Rat) / 154046994392712350352581756255669581256179490430176878319569011293217456201588885269141323386465234375)
def q11EdgeS002G009082F00LogH2 : Rat := ((2021799094561027012498602328739905988823073612280961853683394247036429222368 : Rat) / 10104659002965339612859819424541211588777344426289524993031519172096314953125)
def q11EdgeS002G009082F00LogH3 : Rat := ((284194856936714212228709965031227890692509889101607 : Rat) / 1988434775414978753127752047674798755305174793748125)
def q11EdgeS002G009082F00LogH4 : Rat := ((55926331809155436042513716 : Rat) / 503089793873071369062320475)
def q11EdgeS002G009082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082F00LogP1 : Rat := ((3051758139846361979049 : Rat) / 5081715089626983525882025)
def q11EdgeS002G009082F00LogP2 : Rat := ((9313227744118527437922195059201739914944401 : Rat) / 25823828252142581209451325294477905913054218100625)
def q11EdgeS002G009082F00LogP3 : Rat := ((28421718576356687354220086673051933131180937796786259161161854649 : Rat) / 131229337700848566400776875643392358295809667873889934974435313923328765625)
def q11EdgeS002G009082F00LogP4 : Rat := ((86736211013819075582578498231015133141277725944656704282630786717111092149934921248801 : Rat) / 666870105596157360833687256518050135308136322208557914803329053217391585288263572593685382625390625)
def q11EdgeS002G009082F00LogP5 : Rat := ((264697937980854036591457682080596385185259250688737605098496560979470212517812869905361223926030176878370249 : Rat) / 3388843878429132771078963224393441844482447315428750003660470083352947042506558487071821323893948905138027143174613291015625)
def q11EdgeS002G009082F00LogP6 : Rat := ((807794086833618802978649884644280858556561761601987865909759552379240214884400027138754988589408025065435770530079575905402913201 : Rat) / 17221139073403354903537564377251808541936932610993553559344151212437606356519803326332355839353641098419660175082886875521716819937040680586181640625)
theorem q11EdgeS002G009082F00LogH6_exact : hsum (q11EdgeS002G009082F00LogY ^ 2) 6 0 = q11EdgeS002G009082F00LogH6 := by
  have hBridge1 : q11EdgeS002G009082F00LogY = N3.frac (55242720243) (2254265975795) := rfl
  have hInt2 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55242720243 : Int) * (55242720243 : Int) * (5081715089626983525882025 : Int) = (3051758139846361979049 : Int) * 2254265975795 * 2254265975795 := rfl
  have hBridge6 : (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogY) = N3.frac (3051758139846361979049) (5081715089626983525882025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F00LogY ^ 2) = (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogY) := pow_two q11EdgeS002G009082F00LogY
  have hBridge8 : (q11EdgeS002G009082F00LogY ^ 2) = N3.frac (3051758139846361979049) (5081715089626983525882025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G009082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G009082F00LogH5_exact : hsum (q11EdgeS002G009082F00LogY ^ 2) 5 1 = q11EdgeS002G009082F00LogH5 := by
  have hBridge1 : q11EdgeS002G009082F00LogY = N3.frac (55242720243) (2254265975795) := rfl
  have hInt2 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55242720243 : Int) * (55242720243 : Int) * (5081715089626983525882025 : Int) = (3051758139846361979049 : Int) * 2254265975795 * 2254265975795 := rfl
  have hBridge6 : (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogY) = N3.frac (3051758139846361979049) (5081715089626983525882025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F00LogY ^ 2) = (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogY) := pow_two q11EdgeS002G009082F00LogY
  have hBridge8 : (q11EdgeS002G009082F00LogY ^ 2) = N3.frac (3051758139846361979049) (5081715089626983525882025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3051758139846361979049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5081715089626983525882025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G009082F00LogY ^ 2) * q11EdgeS002G009082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082F00LogY ^ 2) * q11EdgeS002G009082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082F00LogY ^ 2) * q11EdgeS002G009082F00LogH6)) = q11EdgeS002G009082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F00LogY ^ 2) 5 0 q11EdgeS002G009082F00LogH6 q11EdgeS002G009082F00LogH5 q11EdgeS002G009082F00LogH6_exact hBridge32
theorem q11EdgeS002G009082F00LogH4_exact : hsum (q11EdgeS002G009082F00LogY ^ 2) 4 2 = q11EdgeS002G009082F00LogH4 := by
  have hBridge1 : q11EdgeS002G009082F00LogY = N3.frac (55242720243) (2254265975795) := rfl
  have hInt2 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55242720243 : Int) * (55242720243 : Int) * (5081715089626983525882025 : Int) = (3051758139846361979049 : Int) * 2254265975795 * 2254265975795 := rfl
  have hBridge6 : (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogY) = N3.frac (3051758139846361979049) (5081715089626983525882025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F00LogY ^ 2) = (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogY) := pow_two q11EdgeS002G009082F00LogY
  have hBridge8 : (q11EdgeS002G009082F00LogY ^ 2) = N3.frac (3051758139846361979049) (5081715089626983525882025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F00LogH4 = N3.frac (55926331809155436042513716) (503089793873071369062320475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55898865985896818784702275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3051758139846361979049 : Int) * (1 : Int) * (55898865985896818784702275 : Int) = (3051758139846361979049 : Int) * 5081715089626983525882025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G009082F00LogY ^ 2) * q11EdgeS002G009082F00LogH5) = N3.frac (3051758139846361979049) (55898865985896818784702275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55898865985896818784702275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (503089793873071369062320475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55898865985896818784702275 + (3051758139846361979049 : Int) * 9) * (503089793873071369062320475 : Int) = (55926331809155436042513716 : Int) * 9 * 55898865985896818784702275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082F00LogY ^ 2) * q11EdgeS002G009082F00LogH5)) = N3.frac (55926331809155436042513716) (503089793873071369062320475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (503089793873071369062320475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (503089793873071369062320475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55926331809155436042513716 : Int) * 503089793873071369062320475 = (55926331809155436042513716 : Int) * 503089793873071369062320475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082F00LogY ^ 2) * q11EdgeS002G009082F00LogH5)) = q11EdgeS002G009082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F00LogY ^ 2) 4 1 q11EdgeS002G009082F00LogH5 q11EdgeS002G009082F00LogH4 q11EdgeS002G009082F00LogH5_exact hBridge32
theorem q11EdgeS002G009082F00LogH3_exact : hsum (q11EdgeS002G009082F00LogY ^ 2) 3 3 = q11EdgeS002G009082F00LogH3 := by
  have hBridge1 : q11EdgeS002G009082F00LogY = N3.frac (55242720243) (2254265975795) := rfl
  have hInt2 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55242720243 : Int) * (55242720243 : Int) * (5081715089626983525882025 : Int) = (3051758139846361979049 : Int) * 2254265975795 * 2254265975795 := rfl
  have hBridge6 : (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogY) = N3.frac (3051758139846361979049) (5081715089626983525882025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F00LogY ^ 2) = (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogY) := pow_two q11EdgeS002G009082F00LogY
  have hBridge8 : (q11EdgeS002G009082F00LogY ^ 2) = N3.frac (3051758139846361979049) (5081715089626983525882025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F00LogH3 = N3.frac (284194856936714212228709965031227890692509889101607) (1988434775414978753127752047674798755305174793748125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F00LogH4 = N3.frac (55926331809155436042513716) (503089793873071369062320475) := rfl
  have hInt19 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (503089793873071369062320475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (284062110773568393303964578239256965043596399106875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3051758139846361979049 : Int) * (55926331809155436042513716 : Int) * (284062110773568393303964578239256965043596399106875 : Int) = (18963737592259846392198113138703664130498570676 : Int) * 5081715089626983525882025 * 503089793873071369062320475 := rfl
  have hBridge23 : ((q11EdgeS002G009082F00LogY ^ 2) * q11EdgeS002G009082F00LogH4) = N3.frac (18963737592259846392198113138703664130498570676) (284062110773568393303964578239256965043596399106875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (284062110773568393303964578239256965043596399106875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1988434775414978753127752047674798755305174793748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 284062110773568393303964578239256965043596399106875 + (18963737592259846392198113138703664130498570676 : Int) * 7) * (1988434775414978753127752047674798755305174793748125 : Int) = (284194856936714212228709965031227890692509889101607 : Int) * 7 * 284062110773568393303964578239256965043596399106875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082F00LogY ^ 2) * q11EdgeS002G009082F00LogH4)) = N3.frac (284194856936714212228709965031227890692509889101607) (1988434775414978753127752047674798755305174793748125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1988434775414978753127752047674798755305174793748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1988434775414978753127752047674798755305174793748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (284194856936714212228709965031227890692509889101607 : Int) * 1988434775414978753127752047674798755305174793748125 = (284194856936714212228709965031227890692509889101607 : Int) * 1988434775414978753127752047674798755305174793748125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082F00LogY ^ 2) * q11EdgeS002G009082F00LogH4)) = q11EdgeS002G009082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F00LogY ^ 2) 3 2 q11EdgeS002G009082F00LogH4 q11EdgeS002G009082F00LogH3 q11EdgeS002G009082F00LogH4_exact hBridge32
theorem q11EdgeS002G009082F00LogH2_exact : hsum (q11EdgeS002G009082F00LogY ^ 2) 2 4 = q11EdgeS002G009082F00LogH2 := by
  have hBridge1 : q11EdgeS002G009082F00LogY = N3.frac (55242720243) (2254265975795) := rfl
  have hInt2 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55242720243 : Int) * (55242720243 : Int) * (5081715089626983525882025 : Int) = (3051758139846361979049 : Int) * 2254265975795 * 2254265975795 := rfl
  have hBridge6 : (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogY) = N3.frac (3051758139846361979049) (5081715089626983525882025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F00LogY ^ 2) = (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogY) := pow_two q11EdgeS002G009082F00LogY
  have hBridge8 : (q11EdgeS002G009082F00LogY ^ 2) = N3.frac (3051758139846361979049) (5081715089626983525882025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F00LogH2 = N3.frac (2021799094561027012498602328739905988823073612280961853683394247036429222368) (10104659002965339612859819424541211588777344426289524993031519172096314953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F00LogH3 = N3.frac (284194856936714212228709965031227890692509889101607) (1988434775414978753127752047674798755305174793748125) := rfl
  have hInt19 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1988434775414978753127752047674798755305174793748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10104659002965339612859819424541211588777344426289524993031519172096314953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3051758139846361979049 : Int) * (284194856936714212228709965031227890692509889101607 : Int) * (10104659002965339612859819424541211588777344426289524993031519172096314953125 : Int) = (867293967959089926638443831663671067604727023056855077090412617166231743 : Int) * 5081715089626983525882025 * 1988434775414978753127752047674798755305174793748125 := rfl
  have hBridge23 : ((q11EdgeS002G009082F00LogY ^ 2) * q11EdgeS002G009082F00LogH3) = N3.frac (867293967959089926638443831663671067604727023056855077090412617166231743) (10104659002965339612859819424541211588777344426289524993031519172096314953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10104659002965339612859819424541211588777344426289524993031519172096314953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10104659002965339612859819424541211588777344426289524993031519172096314953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10104659002965339612859819424541211588777344426289524993031519172096314953125 + (867293967959089926638443831663671067604727023056855077090412617166231743 : Int) * 5) * (10104659002965339612859819424541211588777344426289524993031519172096314953125 : Int) = (2021799094561027012498602328739905988823073612280961853683394247036429222368 : Int) * 5 * 10104659002965339612859819424541211588777344426289524993031519172096314953125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082F00LogY ^ 2) * q11EdgeS002G009082F00LogH3)) = N3.frac (2021799094561027012498602328739905988823073612280961853683394247036429222368) (10104659002965339612859819424541211588777344426289524993031519172096314953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10104659002965339612859819424541211588777344426289524993031519172096314953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10104659002965339612859819424541211588777344426289524993031519172096314953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2021799094561027012498602328739905988823073612280961853683394247036429222368 : Int) * 10104659002965339612859819424541211588777344426289524993031519172096314953125 = (2021799094561027012498602328739905988823073612280961853683394247036429222368 : Int) * 10104659002965339612859819424541211588777344426289524993031519172096314953125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082F00LogY ^ 2) * q11EdgeS002G009082F00LogH3)) = q11EdgeS002G009082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F00LogY ^ 2) 2 3 q11EdgeS002G009082F00LogH3 q11EdgeS002G009082F00LogH2 q11EdgeS002G009082F00LogH3_exact hBridge32
theorem q11EdgeS002G009082F00LogH1_exact : hsum (q11EdgeS002G009082F00LogY ^ 2) 1 5 = q11EdgeS002G009082F00LogH1 := by
  have hBridge1 : q11EdgeS002G009082F00LogY = N3.frac (55242720243) (2254265975795) := rfl
  have hInt2 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55242720243 : Int) * (55242720243 : Int) * (5081715089626983525882025 : Int) = (3051758139846361979049 : Int) * 2254265975795 * 2254265975795 := rfl
  have hBridge6 : (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogY) = N3.frac (3051758139846361979049) (5081715089626983525882025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F00LogY ^ 2) = (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogY) := pow_two q11EdgeS002G009082F00LogY
  have hBridge8 : (q11EdgeS002G009082F00LogY ^ 2) = N3.frac (3051758139846361979049) (5081715089626983525882025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F00LogH1 = N3.frac (51367508256435998640295429586381042299248850024610030618501932946863295925098440404592755251889582221) (154046994392712350352581756255669581256179490430176878319569011293217456201588885269141323386465234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F00LogH2 = N3.frac (2021799094561027012498602328739905988823073612280961853683394247036429222368) (10104659002965339612859819424541211588777344426289524993031519172096314953125) := rfl
  have hInt19 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10104659002965339612859819424541211588777344426289524993031519172096314953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51348998130904116784193918751889860418726496810058959439856337097739152067196295089713774462155078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3051758139846361979049 : Int) * (2021799094561027012498602328739905988823073612280961853683394247036429222368 : Int) * (51348998130904116784193918751889860418726496810058959439856337097739152067196295089713774462155078125 : Int) = (6170041843960618700503611497060626840784404850357059548531949708047952634048438292993596578168032 : Int) * 5081715089626983525882025 * 10104659002965339612859819424541211588777344426289524993031519172096314953125 := rfl
  have hBridge23 : ((q11EdgeS002G009082F00LogY ^ 2) * q11EdgeS002G009082F00LogH2) = N3.frac (6170041843960618700503611497060626840784404850357059548531949708047952634048438292993596578168032) (51348998130904116784193918751889860418726496810058959439856337097739152067196295089713774462155078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51348998130904116784193918751889860418726496810058959439856337097739152067196295089713774462155078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (154046994392712350352581756255669581256179490430176878319569011293217456201588885269141323386465234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51348998130904116784193918751889860418726496810058959439856337097739152067196295089713774462155078125 + (6170041843960618700503611497060626840784404850357059548531949708047952634048438292993596578168032 : Int) * 3) * (154046994392712350352581756255669581256179490430176878319569011293217456201588885269141323386465234375 : Int) = (51367508256435998640295429586381042299248850024610030618501932946863295925098440404592755251889582221 : Int) * 3 * 51348998130904116784193918751889860418726496810058959439856337097739152067196295089713774462155078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082F00LogY ^ 2) * q11EdgeS002G009082F00LogH2)) = N3.frac (51367508256435998640295429586381042299248850024610030618501932946863295925098440404592755251889582221) (154046994392712350352581756255669581256179490430176878319569011293217456201588885269141323386465234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (154046994392712350352581756255669581256179490430176878319569011293217456201588885269141323386465234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (154046994392712350352581756255669581256179490430176878319569011293217456201588885269141323386465234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51367508256435998640295429586381042299248850024610030618501932946863295925098440404592755251889582221 : Int) * 154046994392712350352581756255669581256179490430176878319569011293217456201588885269141323386465234375 = (51367508256435998640295429586381042299248850024610030618501932946863295925098440404592755251889582221 : Int) * 154046994392712350352581756255669581256179490430176878319569011293217456201588885269141323386465234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082F00LogY ^ 2) * q11EdgeS002G009082F00LogH2)) = q11EdgeS002G009082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F00LogY ^ 2) 1 4 q11EdgeS002G009082F00LogH2 q11EdgeS002G009082F00LogH1 q11EdgeS002G009082F00LogH2_exact hBridge32
theorem q11EdgeS002G009082F00LogH0_exact : hsum (q11EdgeS002G009082F00LogY ^ 2) 0 6 = q11EdgeS002G009082F00LogH0 := by
  have hBridge1 : q11EdgeS002G009082F00LogY = N3.frac (55242720243) (2254265975795) := rfl
  have hInt2 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55242720243 : Int) * (55242720243 : Int) * (5081715089626983525882025 : Int) = (3051758139846361979049 : Int) * 2254265975795 * 2254265975795 := rfl
  have hBridge6 : (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogY) = N3.frac (3051758139846361979049) (5081715089626983525882025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F00LogY ^ 2) = (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogY) := pow_two q11EdgeS002G009082F00LogY
  have hBridge8 : (q11EdgeS002G009082F00LogY ^ 2) = N3.frac (3051758139846361979049) (5081715089626983525882025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082F00LogH0 = N3.frac (260993232376191624627723450788230137645900041634049484164934202690085773639453111443055891155537853541053464491786687196499068) (260940978639043223373080168278295022025148443288013750281856196418176922273005003504530241939834065695628090024445223408203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082F00LogH1 = N3.frac (51367508256435998640295429586381042299248850024610030618501932946863295925098440404592755251889582221) (154046994392712350352581756255669581256179490430176878319569011293217456201588885269141323386465234375) := rfl
  have hInt19 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (154046994392712350352581756255669581256179490430176878319569011293217456201588885269141323386465234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (260940978639043223373080168278295022025148443288013750281856196418176922273005003504530241939834065695628090024445223408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3051758139846361979049 : Int) * (51367508256435998640295429586381042299248850024610030618501932946863295925098440404592755251889582221 : Int) * (260940978639043223373080168278295022025148443288013750281856196418176922273005003504530241939834065695628090024445223408203125 : Int) = (52253737148401254643282509935115620751598346035733883078006271908851366448107938525649215703787845425374467341463788295943 : Int) * 5081715089626983525882025 * 154046994392712350352581756255669581256179490430176878319569011293217456201588885269141323386465234375 := rfl
  have hBridge23 : ((q11EdgeS002G009082F00LogY ^ 2) * q11EdgeS002G009082F00LogH1) = N3.frac (52253737148401254643282509935115620751598346035733883078006271908851366448107938525649215703787845425374467341463788295943) (260940978639043223373080168278295022025148443288013750281856196418176922273005003504530241939834065695628090024445223408203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (260940978639043223373080168278295022025148443288013750281856196418176922273005003504530241939834065695628090024445223408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (260940978639043223373080168278295022025148443288013750281856196418176922273005003504530241939834065695628090024445223408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 260940978639043223373080168278295022025148443288013750281856196418176922273005003504530241939834065695628090024445223408203125 + (52253737148401254643282509935115620751598346035733883078006271908851366448107938525649215703787845425374467341463788295943 : Int) * 1) * (260940978639043223373080168278295022025148443288013750281856196418176922273005003504530241939834065695628090024445223408203125 : Int) = (260993232376191624627723450788230137645900041634049484164934202690085773639453111443055891155537853541053464491786687196499068 : Int) * 1 * 260940978639043223373080168278295022025148443288013750281856196418176922273005003504530241939834065695628090024445223408203125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082F00LogY ^ 2) * q11EdgeS002G009082F00LogH1)) = N3.frac (260993232376191624627723450788230137645900041634049484164934202690085773639453111443055891155537853541053464491786687196499068) (260940978639043223373080168278295022025148443288013750281856196418176922273005003504530241939834065695628090024445223408203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (260940978639043223373080168278295022025148443288013750281856196418176922273005003504530241939834065695628090024445223408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (260940978639043223373080168278295022025148443288013750281856196418176922273005003504530241939834065695628090024445223408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (260993232376191624627723450788230137645900041634049484164934202690085773639453111443055891155537853541053464491786687196499068 : Int) * 260940978639043223373080168278295022025148443288013750281856196418176922273005003504530241939834065695628090024445223408203125 = (260993232376191624627723450788230137645900041634049484164934202690085773639453111443055891155537853541053464491786687196499068 : Int) * 260940978639043223373080168278295022025148443288013750281856196418176922273005003504530241939834065695628090024445223408203125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082F00LogY ^ 2) * q11EdgeS002G009082F00LogH1)) = q11EdgeS002G009082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082F00LogY ^ 2) 0 5 q11EdgeS002G009082F00LogH1 q11EdgeS002G009082F00LogH0 q11EdgeS002G009082F00LogH1_exact hBridge32
theorem q11EdgeS002G009082F00LogP0_exact : (q11EdgeS002G009082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G009082F00LogP0 := by
  have hBridge1 : q11EdgeS002G009082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G009082F00LogP1_exact : (q11EdgeS002G009082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G009082F00LogP1 := by
  have hBridge1 : q11EdgeS002G009082F00LogP1 = N3.frac (3051758139846361979049) (5081715089626983525882025) := rfl
  have hBridge2 : q11EdgeS002G009082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082F00LogY = N3.frac (55242720243) (2254265975795) := rfl
  have hInt4 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55242720243 : Int) * (55242720243 : Int) * (5081715089626983525882025 : Int) = (3051758139846361979049 : Int) * 2254265975795 * 2254265975795 := rfl
  have hBridge8 : (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogY) = N3.frac (3051758139846361979049) (5081715089626983525882025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F00LogY ^ 2) = (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogY) := pow_two q11EdgeS002G009082F00LogY
  have hBridge10 : (q11EdgeS002G009082F00LogY ^ 2) = N3.frac (3051758139846361979049) (5081715089626983525882025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3051758139846361979049 : Int) * (5081715089626983525882025 : Int) = (3051758139846361979049 : Int) * 1 * 5081715089626983525882025 := rfl
  have hBridge15 : (q11EdgeS002G009082F00LogP0 * (q11EdgeS002G009082F00LogY ^ 2)) = N3.frac (3051758139846361979049) (5081715089626983525882025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3051758139846361979049 : Int) * 5081715089626983525882025 = (3051758139846361979049 : Int) * 5081715089626983525882025 := rfl
  have hBridge19 : (q11EdgeS002G009082F00LogP0 * (q11EdgeS002G009082F00LogY ^ 2)) = q11EdgeS002G009082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F00LogY ^ 2) 0 q11EdgeS002G009082F00LogP0 q11EdgeS002G009082F00LogP1 q11EdgeS002G009082F00LogP0_exact hBridge19
theorem q11EdgeS002G009082F00LogP2_exact : (q11EdgeS002G009082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G009082F00LogP2 := by
  have hBridge1 : q11EdgeS002G009082F00LogP2 = N3.frac (9313227744118527437922195059201739914944401) (25823828252142581209451325294477905913054218100625) := rfl
  have hBridge2 : q11EdgeS002G009082F00LogP1 = N3.frac (3051758139846361979049) (5081715089626983525882025) := rfl
  have hBridge3 : q11EdgeS002G009082F00LogY = N3.frac (55242720243) (2254265975795) := rfl
  have hInt4 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55242720243 : Int) * (55242720243 : Int) * (5081715089626983525882025 : Int) = (3051758139846361979049 : Int) * 2254265975795 * 2254265975795 := rfl
  have hBridge8 : (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogY) = N3.frac (3051758139846361979049) (5081715089626983525882025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F00LogY ^ 2) = (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogY) := pow_two q11EdgeS002G009082F00LogY
  have hBridge10 : (q11EdgeS002G009082F00LogY ^ 2) = N3.frac (3051758139846361979049) (5081715089626983525882025) := hBridge9.trans hBridge8
  have hInt11 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25823828252142581209451325294477905913054218100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3051758139846361979049 : Int) * (3051758139846361979049 : Int) * (25823828252142581209451325294477905913054218100625 : Int) = (9313227744118527437922195059201739914944401 : Int) * 5081715089626983525882025 * 5081715089626983525882025 := rfl
  have hBridge15 : (q11EdgeS002G009082F00LogP1 * (q11EdgeS002G009082F00LogY ^ 2)) = N3.frac (9313227744118527437922195059201739914944401) (25823828252142581209451325294477905913054218100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25823828252142581209451325294477905913054218100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25823828252142581209451325294477905913054218100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9313227744118527437922195059201739914944401 : Int) * 25823828252142581209451325294477905913054218100625 = (9313227744118527437922195059201739914944401 : Int) * 25823828252142581209451325294477905913054218100625 := rfl
  have hBridge19 : (q11EdgeS002G009082F00LogP1 * (q11EdgeS002G009082F00LogY ^ 2)) = q11EdgeS002G009082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F00LogY ^ 2) 1 q11EdgeS002G009082F00LogP1 q11EdgeS002G009082F00LogP2 q11EdgeS002G009082F00LogP1_exact hBridge19
theorem q11EdgeS002G009082F00LogP3_exact : (q11EdgeS002G009082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G009082F00LogP3 := by
  have hBridge1 : q11EdgeS002G009082F00LogP3 = N3.frac (28421718576356687354220086673051933131180937796786259161161854649) (131229337700848566400776875643392358295809667873889934974435313923328765625) := rfl
  have hBridge2 : q11EdgeS002G009082F00LogP2 = N3.frac (9313227744118527437922195059201739914944401) (25823828252142581209451325294477905913054218100625) := rfl
  have hBridge3 : q11EdgeS002G009082F00LogY = N3.frac (55242720243) (2254265975795) := rfl
  have hInt4 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55242720243 : Int) * (55242720243 : Int) * (5081715089626983525882025 : Int) = (3051758139846361979049 : Int) * 2254265975795 * 2254265975795 := rfl
  have hBridge8 : (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogY) = N3.frac (3051758139846361979049) (5081715089626983525882025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F00LogY ^ 2) = (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogY) := pow_two q11EdgeS002G009082F00LogY
  have hBridge10 : (q11EdgeS002G009082F00LogY ^ 2) = N3.frac (3051758139846361979049) (5081715089626983525882025) := hBridge9.trans hBridge8
  have hInt11 : (25823828252142581209451325294477905913054218100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (131229337700848566400776875643392358295809667873889934974435313923328765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9313227744118527437922195059201739914944401 : Int) * (3051758139846361979049 : Int) * (131229337700848566400776875643392358295809667873889934974435313923328765625 : Int) = (28421718576356687354220086673051933131180937796786259161161854649 : Int) * 25823828252142581209451325294477905913054218100625 * 5081715089626983525882025 := rfl
  have hBridge15 : (q11EdgeS002G009082F00LogP2 * (q11EdgeS002G009082F00LogY ^ 2)) = N3.frac (28421718576356687354220086673051933131180937796786259161161854649) (131229337700848566400776875643392358295809667873889934974435313923328765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (131229337700848566400776875643392358295809667873889934974435313923328765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (131229337700848566400776875643392358295809667873889934974435313923328765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28421718576356687354220086673051933131180937796786259161161854649 : Int) * 131229337700848566400776875643392358295809667873889934974435313923328765625 = (28421718576356687354220086673051933131180937796786259161161854649 : Int) * 131229337700848566400776875643392358295809667873889934974435313923328765625 := rfl
  have hBridge19 : (q11EdgeS002G009082F00LogP2 * (q11EdgeS002G009082F00LogY ^ 2)) = q11EdgeS002G009082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F00LogY ^ 2) 2 q11EdgeS002G009082F00LogP2 q11EdgeS002G009082F00LogP3 q11EdgeS002G009082F00LogP2_exact hBridge19
theorem q11EdgeS002G009082F00LogP4_exact : (q11EdgeS002G009082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G009082F00LogP4 := by
  have hBridge1 : q11EdgeS002G009082F00LogP4 = N3.frac (86736211013819075582578498231015133141277725944656704282630786717111092149934921248801) (666870105596157360833687256518050135308136322208557914803329053217391585288263572593685382625390625) := rfl
  have hBridge2 : q11EdgeS002G009082F00LogP3 = N3.frac (28421718576356687354220086673051933131180937796786259161161854649) (131229337700848566400776875643392358295809667873889934974435313923328765625) := rfl
  have hBridge3 : q11EdgeS002G009082F00LogY = N3.frac (55242720243) (2254265975795) := rfl
  have hInt4 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55242720243 : Int) * (55242720243 : Int) * (5081715089626983525882025 : Int) = (3051758139846361979049 : Int) * 2254265975795 * 2254265975795 := rfl
  have hBridge8 : (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogY) = N3.frac (3051758139846361979049) (5081715089626983525882025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F00LogY ^ 2) = (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogY) := pow_two q11EdgeS002G009082F00LogY
  have hBridge10 : (q11EdgeS002G009082F00LogY ^ 2) = N3.frac (3051758139846361979049) (5081715089626983525882025) := hBridge9.trans hBridge8
  have hInt11 : (131229337700848566400776875643392358295809667873889934974435313923328765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (666870105596157360833687256518050135308136322208557914803329053217391585288263572593685382625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28421718576356687354220086673051933131180937796786259161161854649 : Int) * (3051758139846361979049 : Int) * (666870105596157360833687256518050135308136322208557914803329053217391585288263572593685382625390625 : Int) = (86736211013819075582578498231015133141277725944656704282630786717111092149934921248801 : Int) * 131229337700848566400776875643392358295809667873889934974435313923328765625 * 5081715089626983525882025 := rfl
  have hBridge15 : (q11EdgeS002G009082F00LogP3 * (q11EdgeS002G009082F00LogY ^ 2)) = N3.frac (86736211013819075582578498231015133141277725944656704282630786717111092149934921248801) (666870105596157360833687256518050135308136322208557914803329053217391585288263572593685382625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (666870105596157360833687256518050135308136322208557914803329053217391585288263572593685382625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (666870105596157360833687256518050135308136322208557914803329053217391585288263572593685382625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86736211013819075582578498231015133141277725944656704282630786717111092149934921248801 : Int) * 666870105596157360833687256518050135308136322208557914803329053217391585288263572593685382625390625 = (86736211013819075582578498231015133141277725944656704282630786717111092149934921248801 : Int) * 666870105596157360833687256518050135308136322208557914803329053217391585288263572593685382625390625 := rfl
  have hBridge19 : (q11EdgeS002G009082F00LogP3 * (q11EdgeS002G009082F00LogY ^ 2)) = q11EdgeS002G009082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F00LogY ^ 2) 3 q11EdgeS002G009082F00LogP3 q11EdgeS002G009082F00LogP4 q11EdgeS002G009082F00LogP3_exact hBridge19
theorem q11EdgeS002G009082F00LogP5_exact : (q11EdgeS002G009082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G009082F00LogP5 := by
  have hBridge1 : q11EdgeS002G009082F00LogP5 = N3.frac (264697937980854036591457682080596385185259250688737605098496560979470212517812869905361223926030176878370249) (3388843878429132771078963224393441844482447315428750003660470083352947042506558487071821323893948905138027143174613291015625) := rfl
  have hBridge2 : q11EdgeS002G009082F00LogP4 = N3.frac (86736211013819075582578498231015133141277725944656704282630786717111092149934921248801) (666870105596157360833687256518050135308136322208557914803329053217391585288263572593685382625390625) := rfl
  have hBridge3 : q11EdgeS002G009082F00LogY = N3.frac (55242720243) (2254265975795) := rfl
  have hInt4 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55242720243 : Int) * (55242720243 : Int) * (5081715089626983525882025 : Int) = (3051758139846361979049 : Int) * 2254265975795 * 2254265975795 := rfl
  have hBridge8 : (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogY) = N3.frac (3051758139846361979049) (5081715089626983525882025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F00LogY ^ 2) = (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogY) := pow_two q11EdgeS002G009082F00LogY
  have hBridge10 : (q11EdgeS002G009082F00LogY ^ 2) = N3.frac (3051758139846361979049) (5081715089626983525882025) := hBridge9.trans hBridge8
  have hInt11 : (666870105596157360833687256518050135308136322208557914803329053217391585288263572593685382625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3388843878429132771078963224393441844482447315428750003660470083352947042506558487071821323893948905138027143174613291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86736211013819075582578498231015133141277725944656704282630786717111092149934921248801 : Int) * (3051758139846361979049 : Int) * (3388843878429132771078963224393441844482447315428750003660470083352947042506558487071821323893948905138027143174613291015625 : Int) = (264697937980854036591457682080596385185259250688737605098496560979470212517812869905361223926030176878370249 : Int) * 666870105596157360833687256518050135308136322208557914803329053217391585288263572593685382625390625 * 5081715089626983525882025 := rfl
  have hBridge15 : (q11EdgeS002G009082F00LogP4 * (q11EdgeS002G009082F00LogY ^ 2)) = N3.frac (264697937980854036591457682080596385185259250688737605098496560979470212517812869905361223926030176878370249) (3388843878429132771078963224393441844482447315428750003660470083352947042506558487071821323893948905138027143174613291015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3388843878429132771078963224393441844482447315428750003660470083352947042506558487071821323893948905138027143174613291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3388843878429132771078963224393441844482447315428750003660470083352947042506558487071821323893948905138027143174613291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (264697937980854036591457682080596385185259250688737605098496560979470212517812869905361223926030176878370249 : Int) * 3388843878429132771078963224393441844482447315428750003660470083352947042506558487071821323893948905138027143174613291015625 = (264697937980854036591457682080596385185259250688737605098496560979470212517812869905361223926030176878370249 : Int) * 3388843878429132771078963224393441844482447315428750003660470083352947042506558487071821323893948905138027143174613291015625 := rfl
  have hBridge19 : (q11EdgeS002G009082F00LogP4 * (q11EdgeS002G009082F00LogY ^ 2)) = q11EdgeS002G009082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F00LogY ^ 2) 4 q11EdgeS002G009082F00LogP4 q11EdgeS002G009082F00LogP5 q11EdgeS002G009082F00LogP4_exact hBridge19
theorem q11EdgeS002G009082F00LogP6_exact : (q11EdgeS002G009082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G009082F00LogP6 := by
  have hBridge1 : q11EdgeS002G009082F00LogP6 = N3.frac (807794086833618802978649884644280858556561761601987865909759552379240214884400027138754988589408025065435770530079575905402913201) (17221139073403354903537564377251808541936932610993553559344151212437606356519803326332355839353641098419660175082886875521716819937040680586181640625) := rfl
  have hBridge2 : q11EdgeS002G009082F00LogP5 = N3.frac (264697937980854036591457682080596385185259250688737605098496560979470212517812869905361223926030176878370249) (3388843878429132771078963224393441844482447315428750003660470083352947042506558487071821323893948905138027143174613291015625) := rfl
  have hBridge3 : q11EdgeS002G009082F00LogY = N3.frac (55242720243) (2254265975795) := rfl
  have hInt4 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55242720243 : Int) * (55242720243 : Int) * (5081715089626983525882025 : Int) = (3051758139846361979049 : Int) * 2254265975795 * 2254265975795 := rfl
  have hBridge8 : (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogY) = N3.frac (3051758139846361979049) (5081715089626983525882025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F00LogY ^ 2) = (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogY) := pow_two q11EdgeS002G009082F00LogY
  have hBridge10 : (q11EdgeS002G009082F00LogY ^ 2) = N3.frac (3051758139846361979049) (5081715089626983525882025) := hBridge9.trans hBridge8
  have hInt11 : (3388843878429132771078963224393441844482447315428750003660470083352947042506558487071821323893948905138027143174613291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17221139073403354903537564377251808541936932610993553559344151212437606356519803326332355839353641098419660175082886875521716819937040680586181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (264697937980854036591457682080596385185259250688737605098496560979470212517812869905361223926030176878370249 : Int) * (3051758139846361979049 : Int) * (17221139073403354903537564377251808541936932610993553559344151212437606356519803326332355839353641098419660175082886875521716819937040680586181640625 : Int) = (807794086833618802978649884644280858556561761601987865909759552379240214884400027138754988589408025065435770530079575905402913201 : Int) * 3388843878429132771078963224393441844482447315428750003660470083352947042506558487071821323893948905138027143174613291015625 * 5081715089626983525882025 := rfl
  have hBridge15 : (q11EdgeS002G009082F00LogP5 * (q11EdgeS002G009082F00LogY ^ 2)) = N3.frac (807794086833618802978649884644280858556561761601987865909759552379240214884400027138754988589408025065435770530079575905402913201) (17221139073403354903537564377251808541936932610993553559344151212437606356519803326332355839353641098419660175082886875521716819937040680586181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17221139073403354903537564377251808541936932610993553559344151212437606356519803326332355839353641098419660175082886875521716819937040680586181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17221139073403354903537564377251808541936932610993553559344151212437606356519803326332355839353641098419660175082886875521716819937040680586181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (807794086833618802978649884644280858556561761601987865909759552379240214884400027138754988589408025065435770530079575905402913201 : Int) * 17221139073403354903537564377251808541936932610993553559344151212437606356519803326332355839353641098419660175082886875521716819937040680586181640625 = (807794086833618802978649884644280858556561761601987865909759552379240214884400027138754988589408025065435770530079575905402913201 : Int) * 17221139073403354903537564377251808541936932610993553559344151212437606356519803326332355839353641098419660175082886875521716819937040680586181640625 := rfl
  have hBridge19 : (q11EdgeS002G009082F00LogP5 * (q11EdgeS002G009082F00LogY ^ 2)) = q11EdgeS002G009082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F00LogY ^ 2) 5 q11EdgeS002G009082F00LogP5 q11EdgeS002G009082F00LogP6 q11EdgeS002G009082F00LogP5_exact hBridge19
def q11EdgeS002G009082F00LogPositive : QI := ⟨((585067473927 : Rat) / 274877906944), ((1170134947855 : Rat) / 549755813888)⟩
theorem q11EdgeS002G009082F00LogPositive_exact : logPos q11EdgeS002G009082F00LogArgument q11EdgeS002G009082F00LogK = q11EdgeS002G009082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G009082F00LogArgument q11EdgeS002G009082F00LogK q11EdgeS002G009082F00LogDown q11EdgeS002G009082F00LogUp q11EdgeS002G009082F00LogY q11EdgeS002G009082F00LogH0 q11EdgeS002G009082F00LogP6 q11EdgeS002G009082F00LogPositive
    q11EdgeS002G009082F00LogDown_exact q11EdgeS002G009082F00LogUp_exact q11EdgeS002G009082F00LogY_exact q11EdgeS002G009082F00LogH0_exact q11EdgeS002G009082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F00LogDown = N3.frac (1154754348019) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G009082F00LogUp = N3.frac (288688587005) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G009082F00LogY = N3.frac (55242720243) (2254265975795) := rfl
  have hBridge7 : q11EdgeS002G009082F00LogH0 = N3.frac (260993232376191624627723450788230137645900041634049484164934202690085773639453111443055891155537853541053464491786687196499068) (260940978639043223373080168278295022025148443288013750281856196418176922273005003504530241939834065695628090024445223408203125) := rfl
  have hBridge8 : q11EdgeS002G009082F00LogP6 = N3.frac (807794086833618802978649884644280858556561761601987865909759552379240214884400027138754988589408025065435770530079575905402913201) (17221139073403354903537564377251808541936932610993553559344151212437606356519803326332355839353641098419660175082886875521716819937040680586181640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1154754348019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1154754348018 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G009082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2254265975795 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2254265975794 rfl
  have hInt15 : (0 : Int) * 2254265975795 ≤ (55242720243 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55242720243 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G009082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (260940978639043223373080168278295022025148443288013750281856196418176922273005003504530241939834065695628090024445223408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (588230369836645023022298716878633532944412272538379535006506014902488783562705493612057260549587473785737191824368116949819793185693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55242720243 : Int) * (260993232376191624627723450788230137645900041634049484164934202690085773639453111443055891155537853541053464491786687196499068 : Int) * (588230369836645023022298716878633532944412272538379535006506014902488783562705493612057260549587473785737191824368116949819793185693359375 : Int) = (14417976121474244053068995613864775331073838595931848236941918629710666422838532182964638620118435643365123454425706132027947982534233524 : Int) * 2254265975795 * 260940978639043223373080168278295022025148443288013750281856196418176922273005003504530241939834065695628090024445223408203125 := rfl
  have hBridge21 : (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogH0) = N3.frac (14417976121474244053068995613864775331073838595931848236941918629710666422838532182964638620118435643365123454425706132027947982534233524) (588230369836645023022298716878633532944412272538379535006506014902488783562705493612057260549587473785737191824368116949819793185693359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (588230369836645023022298716878633532944412272538379535006506014902488783562705493612057260549587473785737191824368116949819793185693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (588230369836645023022298716878633532944412272538379535006506014902488783562705493612057260549587473785737191824368116949819793185693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (14417976121474244053068995613864775331073838595931848236941918629710666422838532182964638620118435643365123454425706132027947982534233524 : Int) * (588230369836645023022298716878633532944412272538379535006506014902488783562705493612057260549587473785737191824368116949819793185693359375 : Int) = (28835952242948488106137991227729550662147677191863696473883837259421332845677064365929277240236871286730246908851412264055895965068467048 : Int) * 1 * 588230369836645023022298716878633532944412272538379535006506014902488783562705493612057260549587473785737191824368116949819793185693359375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogH0)) = N3.frac (28835952242948488106137991227729550662147677191863696473883837259421332845677064365929277240236871286730246908851412264055895965068467048) (588230369836645023022298716878633532944412272538379535006506014902488783562705493612057260549587473785737191824368116949819793185693359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17221139073403354903537564377251808541936932610993553559344151212437606356519803326332355839353641098419660175082886875521716819937040680586181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (38821027877607015973249805658323179683217975571670540158909538473131693033834209105676094954681702012815210876995524527453561666809037320286219668696629638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55242720243 : Int) * (807794086833618802978649884644280858556561761601987865909759552379240214884400027138754988589408025065435770530079575905402913201 : Int) * (38821027877607015973249805658323179683217975571670540158909538473131693033834209105676094954681702012815210876995524527453561666809037320286219668696629638671875 : Int) = (44624742752899253220254090679248229039159994188129875189133443635483272231754115284127849577965324721669000040278329828270256566160054627843 : Int) * 2254265975795 * 17221139073403354903537564377251808541936932610993553559344151212437606356519803326332355839353641098419660175082886875521716819937040680586181640625 := rfl
  have hBridge31 : (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogP6) = N3.frac (44624742752899253220254090679248229039159994188129875189133443635483272231754115284127849577965324721669000040278329828270256566160054627843) (38821027877607015973249805658323179683217975571670540158909538473131693033834209105676094954681702012815210876995524527453561666809037320286219668696629638671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2254265975795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (55242720243 : Int) * (55242720243 : Int) * (5081715089626983525882025 : Int) = (3051758139846361979049 : Int) * 2254265975795 * 2254265975795 := rfl
  have hBridge36 : (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogY) = N3.frac (3051758139846361979049) (5081715089626983525882025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G009082F00LogY ^ 2) = (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogY) := pow_two q11EdgeS002G009082F00LogY
  have hBridge38 : (q11EdgeS002G009082F00LogY ^ 2) = N3.frac (3051758139846361979049) (5081715089626983525882025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5081715089626983525882025 - (3051758139846361979049 : Int) * 1) * (5081715089626983525882025 : Int) = (5078663331487137163902976 : Int) * 1 * 5081715089626983525882025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G009082F00LogY ^ 2)) = N3.frac (5078663331487137163902976) (5081715089626983525882025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (38821027877607015973249805658323179683217975571670540158909538473131693033834209105676094954681702012815210876995524527453561666809037320286219668696629638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5081715089626983525882025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38797714412421901461958717209436799482326597800187733231027475010703294173542556006966974639149513799870988397710084831384787740176267405878226635980800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5078663331487137163902976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (44624742752899253220254090679248229039159994188129875189133443635483272231754115284127849577965324721669000040278329828270256566160054627843 : Int) * 5081715089626983525882025 * (38797714412421901461958717209436799482326597800187733231027475010703294173542556006966974639149513799870988397710084831384787740176267405878226635980800000000000 : Int) = (44624742752899253220254090679248229039159994188129875189133443635483272231754115284127849577965324721669000040278329828270256566160054627843 : Int) * 38821027877607015973249805658323179683217975571670540158909538473131693033834209105676094954681702012815210876995524527453561666809037320286219668696629638671875 * (5078663331487137163902976 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogP6) / ((1 : Rat) - (q11EdgeS002G009082F00LogY ^ 2))) = N3.frac (44624742752899253220254090679248229039159994188129875189133443635483272231754115284127849577965324721669000040278329828270256566160054627843) (38797714412421901461958717209436799482326597800187733231027475010703294173542556006966974639149513799870988397710084831384787740176267405878226635980800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38797714412421901461958717209436799482326597800187733231027475010703294173542556006966974639149513799870988397710084831384787740176267405878226635980800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19398857206210950730979358604718399741163298900093866615513737505351647086771278003483487319574756899935494198855042415692393870088133702939113317990400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (44624742752899253220254090679248229039159994188129875189133443635483272231754115284127849577965324721669000040278329828270256566160054627843 : Int) * (19398857206210950730979358604718399741163298900093866615513737505351647086771278003483487319574756899935494198855042415692393870088133702939113317990400000000000 : Int) = (44624742752899253220254090679248229039159994188129875189133443635483272231754115284127849577965324721669000040278329828270256566160054627843 : Int) * 1 * 38797714412421901461958717209436799482326597800187733231027475010703294173542556006966974639149513799870988397710084831384787740176267405878226635980800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogP6) / ((1 : Rat) - (q11EdgeS002G009082F00LogY ^ 2)))) = N3.frac (44624742752899253220254090679248229039159994188129875189133443635483272231754115284127849577965324721669000040278329828270256566160054627843) (19398857206210950730979358604718399741163298900093866615513737505351647086771278003483487319574756899935494198855042415692393870088133702939113317990400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G009082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G009082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G009082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G009082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((288688587005 : Int) * 1099511627776 - (1154754348019 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G009082F00LogUp - q11EdgeS002G009082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1154754348019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1154754348019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1154754348019 : Int) = (1 : Int) * 1099511627776 * (1154754348019 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G009082F00LogUp - q11EdgeS002G009082F00LogDown) / q11EdgeS002G009082F00LogDown) = N3.frac (1) (1154754348019) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (588230369836645023022298716878633532944412272538379535006506014902488783562705493612057260549587473785737191824368116949819793185693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19398857206210950730979358604718399741163298900093866615513737505351647086771278003483487319574756899935494198855042415692393870088133702939113317990400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1493712004878243206285410612563316780069574015307227729394557787912076825681388406268228523607256281295033053311838266008314327996786295126311725485260800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((28835952242948488106137991227729550662147677191863696473883837259421332845677064365929277240236871286730246908851412264055895965068467048 : Int) * 19398857206210950730979358604718399741163298900093866615513737505351647086771278003483487319574756899935494198855042415692393870088133702939113317990400000000000 - (44624742752899253220254090679248229039159994188129875189133443635483272231754115284127849577965324721669000040278329828270256566160054627843 : Int) * 588230369836645023022298716878633532944412272538379535006506014902488783562705493612057260549587473785737191824368116949819793185693359375) * (1493712004878243206285410612563316780069574015307227729394557787912076825681388406268228523607256281295033053311838266008314327996786295126311725485260800000000000 : Int) = (73224046642388376926866013877007606133180083452106344626492476540501922942334686640196220766339508525333408500723583949180635078781913290950267115143360256223513 : Int) * 588230369836645023022298716878633532944412272538379535006506014902488783562705493612057260549587473785737191824368116949819793185693359375 * 19398857206210950730979358604718399741163298900093866615513737505351647086771278003483487319574756899935494198855042415692393870088133702939113317990400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogP6) / ((1 : Rat) - (q11EdgeS002G009082F00LogY ^ 2))))) = N3.frac (73224046642388376926866013877007606133180083452106344626492476540501922942334686640196220766339508525333408500723583949180635078781913290950267115143360256223513) (1493712004878243206285410612563316780069574015307227729394557787912076825681388406268228523607256281295033053311838266008314327996786295126311725485260800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G009082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1493712004878243206285410612563316780069574015307227729394557787912076825681388406268228523607256281295033053311838266008314327996786295126311725485260800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (14587031297639093811380963013313640430366933743234645794868728397578875250794808654963169175852112122021807161248420566487444609343616163342887944192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((73224046642388376926866013877007606133180083452106344626492476540501922942334686640196220766339508525333408500723583949180635078781913290950267115143360256223513 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1493712004878243206285410612563316780069574015307227729394557787912076825681388406268228523607256281295033053311838266008314327996786295126311725485260800000000000) * (14587031297639093811380963013313640430366933743234645794868728397578875250794808654963169175852112122021807161248420566487444609343616163342887944192000000000000000000000 : Int) = (31047957430586728853064881389283218874832833464317273727882628578245491814653293995610035195177715176946687084754754546428301146872492983726242182584515822113028148308817 : Int) * 1493712004878243206285410612563316780069574015307227729394557787912076825681388406268228523607256281295033053311838266008314327996786295126311725485260800000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogP6) / ((1 : Rat) - (q11EdgeS002G009082F00LogY ^ 2))))) + ((q11EdgeS002G009082F00LogK : Rat) * L2.lo)) = N3.frac (31047957430586728853064881389283218874832833464317273727882628578245491814653293995610035195177715176946687084754754546428301146872492983726242182584515822113028148308817) (14587031297639093811380963013313640430366933743234645794868728397578875250794808654963169175852112122021807161248420566487444609343616163342887944192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (588230369836645023022298716878633532944412272538379535006506014902488783562705493612057260549587473785737191824368116949819793185693359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19398857206210950730979358604718399741163298900093866615513737505351647086771278003483487319574756899935494198855042415692393870088133702939113317990400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (298742400975648641257082122512663356013914803061445545878911557582415365136277681253645704721451256259006610662367653201662865599357259025262345097052160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((28835952242948488106137991227729550662147677191863696473883837259421332845677064365929277240236871286730246908851412264055895965068467048 : Int) * 19398857206210950730979358604718399741163298900093866615513737505351647086771278003483487319574756899935494198855042415692393870088133702939113317990400000000000 + (44624742752899253220254090679248229039159994188129875189133443635483272231754115284127849577965324721669000040278329828270256566160054627843 : Int) * 588230369836645023022298716878633532944412272538379535006506014902488783562705493612057260549587473785737191824368116949819793185693359375) * (298742400975648641257082122512663356013914803061445545878911557582415365136277681253645704721451256259006610662367653201662865599357259025262345097052160000000000 : Int) = (14644809328477675386747644852190818225819842683342114379704623129094784744292247392012128938005928455817819467146048791263532216996955216900777325266401733782267 : Int) * 588230369836645023022298716878633532944412272538379535006506014902488783562705493612057260549587473785737191824368116949819793185693359375 * 19398857206210950730979358604718399741163298900093866615513737505351647086771278003483487319574756899935494198855042415692393870088133702939113317990400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogP6) / ((1 : Rat) - (q11EdgeS002G009082F00LogY ^ 2))))) = N3.frac (14644809328477675386747644852190818225819842683342114379704623129094784744292247392012128938005928455817819467146048791263532216996955216900777325266401733782267) (298742400975648641257082122512663356013914803061445545878911557582415365136277681253645704721451256259006610662367653201662865599357259025262345097052160000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (298742400975648641257082122512663356013914803061445545878911557582415365136277681253645704721451256259006610662367653201662865599357259025262345097052160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1154754348019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (298742400975648641257082122512663356013914803061445545878911557582415365136277681253645704721451256259006610662367653201662865599357259025262345097052160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((14644809328477675386747644852190818225819842683342114379704623129094784744292247392012128938005928455817819467146048791263532216996955216900777325266401733782267 : Int) * 1154754348019 + (1 : Int) * 298742400975648641257082122512663356013914803061445545878911557582415365136277681253645704721451256259006610662367653201662865599357259025262345097052160000000000) * (298742400975648641257082122512663356013914803061445545878911557582415365136277681253645704721451256259006610662367653201662865599357259025262345097052160000000000 : Int) = (14644809328736381839326192076381992888756059691999029763665545139482100505570555534543573925945084715180617975813031042797513875945008135666963476547041733782267 : Int) * 298742400975648641257082122512663356013914803061445545878911557582415365136277681253645704721451256259006610662367653201662865599357259025262345097052160000000000 * 1154754348019 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogP6) / ((1 : Rat) - (q11EdgeS002G009082F00LogY ^ 2))))) + ((q11EdgeS002G009082F00LogUp - q11EdgeS002G009082F00LogDown) / q11EdgeS002G009082F00LogDown)) = N3.frac (14644809328736381839326192076381992888756059691999029763665545139482100505570555534543573925945084715180617975813031042797513875945008135666963476547041733782267) (298742400975648641257082122512663356013914803061445545878911557582415365136277681253645704721451256259006610662367653201662865599357259025262345097052160000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G009082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (298742400975648641257082122512663356013914803061445545878911557582415365136277681253645704721451256259006610662367653201662865599357259025262345097052160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (14587031297639093811380963013313640430366933743234645794868728397578875250794808654963169175852112122021807161248420566487444609343616163342887944192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((14644809328736381839326192076381992888756059691999029763665545139482100505570555534543573925945084715180617975813031042797513875945008135666963476547041733782267 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 298742400975648641257082122512663356013914803061445545878911557582415365136277681253645704721451256259006610662367653201662865599357259025262345097052160000000000) * (14587031297639093811380963013313640430366933743234645794868728397578875250794808654963169175852112122021807161248420566487444609343616163342887944192000000000000000000000 : Int) = (31047957430599361004180565788888073249143931578043628752609620484523131099552725288542241048111602679577296136992677789677246786138885973818131765119498315258211323860143 : Int) * 298742400975648641257082122512663356013914803061445545878911557582415365136277681253645704721451256259006610662367653201662865599357259025262345097052160000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogP6) / ((1 : Rat) - (q11EdgeS002G009082F00LogY ^ 2))))) + ((q11EdgeS002G009082F00LogUp - q11EdgeS002G009082F00LogDown) / q11EdgeS002G009082F00LogDown)) + ((q11EdgeS002G009082F00LogK : Rat) * L2.hi)) = N3.frac (31047957430599361004180565788888073249143931578043628752609620484523131099552725288542241048111602679577296136992677789677246786138885973818131765119498315258211323860143) (14587031297639093811380963013313640430366933743234645794868728397578875250794808654963169175852112122021807161248420566487444609343616163342887944192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (14587031297639093811380963013313640430366933743234645794868728397578875250794808654963169175852112122021807161248420566487444609343616163342887944192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2340269895708 : Int) * 14587031297639093811380963013313640430366933743234645794868728397578875250794808654963169175852112122021807161248420566487444609343616163342887944192000000000000000000000 ≤ (31047957430586728853064881389283218874832833464317273727882628578245491814653293995610035195177715176946687084754754546428301146872492983726242182584515822113028148308817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9194791392358728247041601479699654790320284129028857387824944381618175135005111817916731969654570772687506885423685072091011133936158343353625936386435203534521202900992 rfl
  have hInt114 : (31047957430586728853064881389283218874832833464317273727882628578245491814653293995610035195177715176946687084754754546428301146872492983726242182584515822113028148308817 : Int) * 1099511627776 < ((2340269895708 : Int)+1) * 14587031297639093811380963013313640430366933743234645794868728397578875250794808654963169175852112122021807161248420566487444609343616163342887944192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5392239905280365564339361533613985640046649614205788407043784015960700115789696837046437206197541349334300275824735494396433475407457819989262007805564796465478797099007 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogP6) / ((1 : Rat) - (q11EdgeS002G009082F00LogY ^ 2))))) + ((q11EdgeS002G009082F00LogK : Rat) * L2.lo))) = N3.frac (2340269895708) 1099511627776 := root129_rdn_cert (2340269895708 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (14587031297639093811380963013313640430366933743234645794868728397578875250794808654963169175852112122021807161248420566487444609343616163342887944192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2340269895710 : Int)-1) * 14587031297639093811380963013313640430366933743234645794868728397578875250794808654963169175852112122021807161248420566487444609343616163342887944192000000000000000000000 < (31047957430599361004180565788888073249143931578043628752609620484523131099552725288542241048111602679577296136992677789677246786138885973818131765119498315258211323860143 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8496957130238203129483322756615500005261132654645812468260619114377617232772244536606676122846899719065300546568687131132225552641896888706439493917550447661737698131967 rfl
  have hInt118 : (31047957430599361004180565788888073249143931578043628752609620484523131099552725288542241048111602679577296136992677789677246786138885973818131765119498315258211323860143 : Int) * 1099511627776 ≤ (2340269895710 : Int) * 14587031297639093811380963013313640430366933743234645794868728397578875250794808654963169175852112122021807161248420566487444609343616163342887944192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6090074167400890681897640256698140425105801088588833326608109283201258018022564118356493053005212402956506614679733435355219056701719274636448450274449552338262301868032 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogP6) / ((1 : Rat) - (q11EdgeS002G009082F00LogY ^ 2))))) + ((q11EdgeS002G009082F00LogUp - q11EdgeS002G009082F00LogDown) / q11EdgeS002G009082F00LogDown)) + ((q11EdgeS002G009082F00LogK : Rat) * L2.hi))) = N3.frac (2340269895710) 1099511627776 := root129_rup_cert (2340269895710 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G009082F00LogPositive.lo = N3.frac (585067473927) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G009082F00LogPositive.hi = N3.frac (1170134947855) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2340269895708 : Int) * 274877906944 = (585067473927 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogP6) / ((1 : Rat) - (q11EdgeS002G009082F00LogY ^ 2))))) + ((q11EdgeS002G009082F00LogK : Rat) * L2.lo))) = q11EdgeS002G009082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2340269895710 : Int) * 549755813888 = (1170134947855 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G009082F00LogY * q11EdgeS002G009082F00LogP6) / ((1 : Rat) - (q11EdgeS002G009082F00LogY ^ 2))))) + ((q11EdgeS002G009082F00LogUp - q11EdgeS002G009082F00LogDown) / q11EdgeS002G009082F00LogDown)) + ((q11EdgeS002G009082F00LogK : Rat) * L2.hi))) = q11EdgeS002G009082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G009082F00LogValue : QI := ⟨((585067473927 : Rat) / 274877906944), ((1170134947855 : Rat) / 549755813888)⟩
theorem q11EdgeS002G009082F00LogValue_exact : logI q11EdgeS002G009082F00LogArgument = q11EdgeS002G009082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G009082F00LogArgument q11EdgeS002G009082F00LogK q11EdgeS002G009082F00LogPositive q11EdgeS002G009082F00LogValue q11EdgeS002G009082F00LogK_exact q11EdgeS002G009082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F00LogArgument = N3.frac (828277786424507591148160970504565447499321) (98581687391410157710469410639008025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98581687391410157710469410639008025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98581687391410157710469410639008024999999 rfl
  have hInt7 : (0 : Int) * 98581687391410157710469410639008025000000 < (828277786424507591148160970504565447499321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 828277786424507591148160970504565447499320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G009082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082F00LogPositive.lo = N3.frac (585067473927) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G009082F00LogPositive.hi = N3.frac (1170134947855) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G009082F00LogValue.lo = N3.frac (585067473927) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G009082F00LogValue.hi = N3.frac (1170134947855) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (585067473927 : Int) * 274877906944 = (585067473927 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G009082F00LogPositive.lo = q11EdgeS002G009082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1170134947855 : Int) * 549755813888 = (1170134947855 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G009082F00LogPositive.hi = q11EdgeS002G009082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G009082F00AtanMagnitude : Rat := ((908766727496511339861 : Rat) / 49201843662500000000)
def q11EdgeS002G009082F00AtanReduced : Rat := ((49201843662500000000 : Rat) / 908766727496511339861)
def q11EdgeS002G009082F00AtanRatio : Rat := ((49201843662500000000 : Rat) / 908766727496511339861)
def q11EdgeS002G009082F00AtanDown : Rat := ((14882256793 : Rat) / 274877906944)
def q11EdgeS002G009082F00AtanUp : Rat := ((59529027173 : Rat) / 1099511627776)
def q11EdgeS002G009082F00AtanIndex : Nat := 0
theorem q11EdgeS002G009082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G009082F00AtanArgument = q11EdgeS002G009082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G009082F00AtanArgument = N3.frac (908766727496511339861) (49201843662500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt5 : (0 : Int) * 49201843662500000000 ≤ (908766727496511339861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908766727496511339861 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G009082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G009082F00AtanMagnitude = N3.frac (908766727496511339861) (49201843662500000000) := rfl
  have hInt8 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (908766727496511339861 : Int) * 49201843662500000000 = (908766727496511339861 : Int) * 49201843662500000000 := rfl
  have hBridge11 : q11EdgeS002G009082F00AtanArgument = q11EdgeS002G009082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G009082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G009082F00AtanMagnitude = q11EdgeS002G009082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G009082F00AtanMagnitude = N3.frac (908766727496511339861) (49201843662500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt5 : (1 : Int) * 49201843662500000000 < (908766727496511339861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 859564883834011339860 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G009082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (49201843662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (908766727496511339861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (908766727496511339861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 49201843662500000000 * (908766727496511339861 : Int) = (49201843662500000000 : Int) * 1 * (908766727496511339861 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G009082F00AtanMagnitude) = N3.frac (49201843662500000000) (908766727496511339861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G009082F00AtanReduced = N3.frac (49201843662500000000) (908766727496511339861) := rfl
  have hInt14 : (908766727496511339861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (908766727496511339861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (49201843662500000000 : Int) * 908766727496511339861 = (49201843662500000000 : Int) * 908766727496511339861 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G009082F00AtanMagnitude) = q11EdgeS002G009082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G009082F00AtanIndex_exact : atIdx q11EdgeS002G009082F00AtanReduced = q11EdgeS002G009082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G009082F00AtanReduced = N3.frac (49201843662500000000) (908766727496511339861) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (908766727496511339861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 908766727496511339860 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (49201843662500000000 : Int) * 8 < (1 : Int) * 908766727496511339861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 515151978196511339860 rfl
  have hBridge13 : q11EdgeS002G009082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G009082F00AtanIndex]
theorem q11EdgeS002G009082F00AtanRatio_exact : (q11EdgeS002G009082F00AtanReduced - (q11EdgeS002G009082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G009082F00AtanReduced * ((q11EdgeS002G009082F00AtanIndex : Rat) / 4)) = q11EdgeS002G009082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G009082F00AtanReduced = N3.frac (49201843662500000000) (908766727496511339861) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G009082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G009082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G009082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G009082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (908766727496511339861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (908766727496511339861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((49201843662500000000 : Int) * 1 - (0 : Int) * 908766727496511339861) * (908766727496511339861 : Int) = (49201843662500000000 : Int) * 908766727496511339861 * 1 := rfl
  have hBridge16 : (q11EdgeS002G009082F00AtanReduced - ((q11EdgeS002G009082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (49201843662500000000) (908766727496511339861) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (908766727496511339861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49201843662500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 908766727496511339861 * 1 := rfl
  have hBridge22 : (q11EdgeS002G009082F00AtanReduced * ((q11EdgeS002G009082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G009082F00AtanReduced * ((q11EdgeS002G009082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (908766727496511339861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (908766727496511339861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (49201843662500000000 : Int) * 1 * (908766727496511339861 : Int) = (49201843662500000000 : Int) * 908766727496511339861 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082F00AtanReduced - ((q11EdgeS002G009082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082F00AtanReduced * ((q11EdgeS002G009082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (49201843662500000000) (908766727496511339861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G009082F00AtanRatio = N3.frac (49201843662500000000) (908766727496511339861) := rfl
  have hInt35 : (908766727496511339861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (908766727496511339861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (49201843662500000000 : Int) * 908766727496511339861 = (49201843662500000000 : Int) * 908766727496511339861 := rfl
  have hBridge38 : ((q11EdgeS002G009082F00AtanReduced - ((q11EdgeS002G009082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082F00AtanReduced * ((q11EdgeS002G009082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G009082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G009082F00AtanDown_exact : rdn q11EdgeS002G009082F00AtanRatio = q11EdgeS002G009082F00AtanDown := by
  have hBridge1 : q11EdgeS002G009082F00AtanRatio = N3.frac (49201843662500000000) (908766727496511339861) := rfl
  have hInt2 : 0 < (908766727496511339861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (59529027172 : Int) * 908766727496511339861 ≤ (49201843662500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 786301483808404296908 rfl
  have hInt4 : (49201843662500000000 : Int) * 1099511627776 < ((59529027172 : Int)+1) * 908766727496511339861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122465243688107042952 rfl
  have hBridge5 : (rdn q11EdgeS002G009082F00AtanRatio) = N3.frac (59529027172) 1099511627776 := root129_rdn_cert (59529027172 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082F00AtanDown = N3.frac (14882256793) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59529027172 : Int) * 274877906944 = (14882256793 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G009082F00AtanRatio) = q11EdgeS002G009082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G009082F00AtanUp_exact : rup q11EdgeS002G009082F00AtanRatio = q11EdgeS002G009082F00AtanUp := by
  have hBridge1 : q11EdgeS002G009082F00AtanRatio = N3.frac (49201843662500000000) (908766727496511339861) := rfl
  have hInt2 : 0 < (908766727496511339861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((59529027173 : Int)-1) * 908766727496511339861 < (49201843662500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 786301483808404296907 rfl
  have hInt4 : (49201843662500000000 : Int) * 1099511627776 ≤ (59529027173 : Int) * 908766727496511339861 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122465243688107042953 rfl
  have hBridge5 : (rup q11EdgeS002G009082F00AtanRatio) = N3.frac (59529027173) 1099511627776 := root129_rup_cert (59529027173 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082F00AtanUp = N3.frac (59529027173) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59529027173 : Int) * 1099511627776 = (59529027173 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G009082F00AtanRatio) = q11EdgeS002G009082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G009082F00AtanH0 : Rat := ((8524674053891440776954273790706261834634256474612958386939902240694111664755966368178449051115465389720863488472789173 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G009082F00AtanH1 : Rat := ((37578355248583826778824114876933989879949042592319336079589453163915751840423374769135255221883 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G009082F00AtanH2 : Rat := ((298307416264873988661367105073489867570917021322933937160749342946330453 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G009082F00AtanH3 : Rat := ((563904606815017755277278870759527180072465183839 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G009082F00AtanH4 : Rat := ((829143166879782405806855 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G009082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082F00AtanP1 : Rat := ((221481567252794644849 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G009082F00AtanP2 : Rat := ((49054084632754197204635129230332042232801 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G009082F00AtanP3 : Rat := ((10864575544613629025839493960241290714441951613752797773492049 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G009082F00AtanP4 : Rat := ((2406303219157411482435347717313409485294230586454863034932211011790823473480305601 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G009082F00AtanP5 : Rat := ((532951808264428482479477037348845290717695845607614949118731924550713622642789199604063191400780499249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G009082F00AtanP6 : Rat := ((118039001764616533750825160880899197216577884301790703673421773374830866511207547304473795703147915884224660312055866218401 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G009082F00AtanH6_exact : hsum (-q11EdgeS002G009082F00AtanDown ^ 2) 6 0 = q11EdgeS002G009082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G009082F00AtanDown = N3.frac (14882256793) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14882256793 : Int) * (14882256793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (221481567252794644849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanDown) = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F00AtanDown ^ 2) = (q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanDown) := pow_two q11EdgeS002G009082F00AtanDown
  have hBridge8 : (q11EdgeS002G009082F00AtanDown ^ 2) = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F00AtanDown ^ 2)) = N3.frac (-221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G009082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G009082F00AtanH5_exact : hsum (-q11EdgeS002G009082F00AtanDown ^ 2) 5 1 = q11EdgeS002G009082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G009082F00AtanDown = N3.frac (14882256793) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14882256793 : Int) * (14882256793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (221481567252794644849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanDown) = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F00AtanDown ^ 2) = (q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanDown) := pow_two q11EdgeS002G009082F00AtanDown
  have hBridge8 : (q11EdgeS002G009082F00AtanDown ^ 2) = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F00AtanDown ^ 2)) = N3.frac (-221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-221481567252794644849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F00AtanDown ^ 2)) * q11EdgeS002G009082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082F00AtanDown ^ 2)) * q11EdgeS002G009082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082F00AtanDown ^ 2)) * q11EdgeS002G009082F00AtanH6)) = q11EdgeS002G009082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F00AtanDown ^ 2) 5 0 q11EdgeS002G009082F00AtanH6 q11EdgeS002G009082F00AtanH5 q11EdgeS002G009082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0db5e79c73c1b639 : q11EdgeS002G009082F00AtanH4 = N3.frac (829143166879782405806855) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G009082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F00AtanH4_exact : hsum (-q11EdgeS002G009082F00AtanDown ^ 2) 4 2 = q11EdgeS002G009082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G009082F00AtanDown = N3.frac (14882256793) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14882256793 : Int) * (14882256793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (221481567252794644849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanDown) = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F00AtanDown ^ 2) = (q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanDown) := pow_two q11EdgeS002G009082F00AtanDown
  have hBridge8 : (q11EdgeS002G009082F00AtanDown ^ 2) = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F00AtanDown ^ 2)) = N3.frac (-221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F00AtanH4 = N3.frac (829143166879782405806855) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0db5e79c73c1b639
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-221481567252794644849 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-221481567252794644849 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F00AtanDown ^ 2)) * q11EdgeS002G009082F00AtanH5) = N3.frac (-221481567252794644849) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-221481567252794644849 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829143166879782405806855 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082F00AtanDown ^ 2)) * q11EdgeS002G009082F00AtanH5)) = N3.frac (829143166879782405806855) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829143166879782405806855 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829143166879782405806855 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082F00AtanDown ^ 2)) * q11EdgeS002G009082F00AtanH5)) = q11EdgeS002G009082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F00AtanDown ^ 2) 4 1 q11EdgeS002G009082F00AtanH5 q11EdgeS002G009082F00AtanH4 q11EdgeS002G009082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fb8905804b35fb0d : q11EdgeS002G009082F00AtanH3 = N3.frac (563904606815017755277278870759527180072465183839) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G009082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F00AtanH3_exact : hsum (-q11EdgeS002G009082F00AtanDown ^ 2) 3 3 = q11EdgeS002G009082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G009082F00AtanDown = N3.frac (14882256793) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14882256793 : Int) * (14882256793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (221481567252794644849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanDown) = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F00AtanDown ^ 2) = (q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanDown) := pow_two q11EdgeS002G009082F00AtanDown
  have hBridge8 : (q11EdgeS002G009082F00AtanDown ^ 2) = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F00AtanDown ^ 2)) = N3.frac (-221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F00AtanH3 = N3.frac (563904606815017755277278870759527180072465183839) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fb8905804b35fb0d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F00AtanH4 = N3.frac (829143166879782405806855) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0db5e79c73c1b639
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-221481567252794644849 : Int) * (829143166879782405806855 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-183639928077479660257481877496127705014639895 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F00AtanDown ^ 2)) * q11EdgeS002G009082F00AtanH4) = N3.frac (-183639928077479660257481877496127705014639895) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-183639928077479660257481877496127705014639895 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563904606815017755277278870759527180072465183839 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082F00AtanDown ^ 2)) * q11EdgeS002G009082F00AtanH4)) = N3.frac (563904606815017755277278870759527180072465183839) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563904606815017755277278870759527180072465183839 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563904606815017755277278870759527180072465183839 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082F00AtanDown ^ 2)) * q11EdgeS002G009082F00AtanH4)) = q11EdgeS002G009082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F00AtanDown ^ 2) 3 2 q11EdgeS002G009082F00AtanH4 q11EdgeS002G009082F00AtanH3 q11EdgeS002G009082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_db9afea96aa3c3f8 : q11EdgeS002G009082F00AtanH2 = N3.frac (298307416264873988661367105073489867570917021322933937160749342946330453) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G009082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F00AtanH2_exact : hsum (-q11EdgeS002G009082F00AtanDown ^ 2) 2 4 = q11EdgeS002G009082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G009082F00AtanDown = N3.frac (14882256793) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14882256793 : Int) * (14882256793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (221481567252794644849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanDown) = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F00AtanDown ^ 2) = (q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanDown) := pow_two q11EdgeS002G009082F00AtanDown
  have hBridge8 : (q11EdgeS002G009082F00AtanDown ^ 2) = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F00AtanDown ^ 2)) = N3.frac (-221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F00AtanH2 = N3.frac (298307416264873988661367105073489867570917021322933937160749342946330453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_db9afea96aa3c3f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F00AtanH3 = N3.frac (563904606815017755277278870759527180072465183839) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fb8905804b35fb0d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-221481567252794644849 : Int) * (563904606815017755277278870759527180072465183839 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-124894476098461076380151642276759467674327206839186101945497499395311 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F00AtanDown ^ 2)) * q11EdgeS002G009082F00AtanH3) = N3.frac (-124894476098461076380151642276759467674327206839186101945497499395311) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-124894476098461076380151642276759467674327206839186101945497499395311 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298307416264873988661367105073489867570917021322933937160749342946330453 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082F00AtanDown ^ 2)) * q11EdgeS002G009082F00AtanH3)) = N3.frac (298307416264873988661367105073489867570917021322933937160749342946330453) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298307416264873988661367105073489867570917021322933937160749342946330453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298307416264873988661367105073489867570917021322933937160749342946330453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082F00AtanDown ^ 2)) * q11EdgeS002G009082F00AtanH3)) = q11EdgeS002G009082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F00AtanDown ^ 2) 2 3 q11EdgeS002G009082F00AtanH3 q11EdgeS002G009082F00AtanH2 q11EdgeS002G009082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ed787e65541477a4 : q11EdgeS002G009082F00AtanH1 = N3.frac (37578355248583826778824114876933989879949042592319336079589453163915751840423374769135255221883) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G009082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F00AtanH1_exact : hsum (-q11EdgeS002G009082F00AtanDown ^ 2) 1 5 = q11EdgeS002G009082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G009082F00AtanDown = N3.frac (14882256793) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14882256793 : Int) * (14882256793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (221481567252794644849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanDown) = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F00AtanDown ^ 2) = (q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanDown) := pow_two q11EdgeS002G009082F00AtanDown
  have hBridge8 : (q11EdgeS002G009082F00AtanDown ^ 2) = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F00AtanDown ^ 2)) = N3.frac (-221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F00AtanH1 = N3.frac (37578355248583826778824114876933989879949042592319336079589453163915751840423374769135255221883) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ed787e65541477a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F00AtanH2 = N3.frac (298307416264873988661367105073489867570917021322933937160749342946330453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_db9afea96aa3c3f8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-221481567252794644849 : Int) * (298307416264873988661367105073489867570917021322933937160749342946330453 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-66069594077476095416761444871318536282093322627165832166422340153214579203087561133928286597 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F00AtanDown ^ 2)) * q11EdgeS002G009082F00AtanH2) = N3.frac (-66069594077476095416761444871318536282093322627165832166422340153214579203087561133928286597) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-66069594077476095416761444871318536282093322627165832166422340153214579203087561133928286597 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37578355248583826778824114876933989879949042592319336079589453163915751840423374769135255221883 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082F00AtanDown ^ 2)) * q11EdgeS002G009082F00AtanH2)) = N3.frac (37578355248583826778824114876933989879949042592319336079589453163915751840423374769135255221883) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37578355248583826778824114876933989879949042592319336079589453163915751840423374769135255221883 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37578355248583826778824114876933989879949042592319336079589453163915751840423374769135255221883 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082F00AtanDown ^ 2)) * q11EdgeS002G009082F00AtanH2)) = q11EdgeS002G009082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F00AtanDown ^ 2) 1 4 q11EdgeS002G009082F00AtanH2 q11EdgeS002G009082F00AtanH1 q11EdgeS002G009082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3ad66862f591cda9 : q11EdgeS002G009082F00AtanH0 = N3.frac (8524674053891440776954273790706261834634256474612958386939902240694111664755966368178449051115465389720863488472789173) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G009082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F00AtanH0_exact : hsum (-q11EdgeS002G009082F00AtanDown ^ 2) 0 6 = q11EdgeS002G009082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G009082F00AtanDown = N3.frac (14882256793) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14882256793 : Int) * (14882256793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (221481567252794644849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanDown) = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082F00AtanDown ^ 2) = (q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanDown) := pow_two q11EdgeS002G009082F00AtanDown
  have hBridge8 : (q11EdgeS002G009082F00AtanDown ^ 2) = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082F00AtanDown ^ 2)) = N3.frac (-221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082F00AtanH0 = N3.frac (8524674053891440776954273790706261834634256474612958386939902240694111664755966368178449051115465389720863488472789173) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3ad66862f591cda9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082F00AtanH1 = N3.frac (37578355248583826778824114876933989879949042592319336079589453163915751840423374769135255221883) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ed787e65541477a4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-221481567252794644849 : Int) * (37578355248583826778824114876933989879949042592319336079589453163915751840423374769135255221883 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-8322913015238627454905830981089530028324561147214907087650049662852456383898304855952984708049153741321885678030667 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082F00AtanDown ^ 2)) * q11EdgeS002G009082F00AtanH1) = N3.frac (-8322913015238627454905830981089530028324561147214907087650049662852456383898304855952984708049153741321885678030667) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-8322913015238627454905830981089530028324561147214907087650049662852456383898304855952984708049153741321885678030667 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8524674053891440776954273790706261834634256474612958386939902240694111664755966368178449051115465389720863488472789173 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082F00AtanDown ^ 2)) * q11EdgeS002G009082F00AtanH1)) = N3.frac (8524674053891440776954273790706261834634256474612958386939902240694111664755966368178449051115465389720863488472789173) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8524674053891440776954273790706261834634256474612958386939902240694111664755966368178449051115465389720863488472789173 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8524674053891440776954273790706261834634256474612958386939902240694111664755966368178449051115465389720863488472789173 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082F00AtanDown ^ 2)) * q11EdgeS002G009082F00AtanH1)) = q11EdgeS002G009082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082F00AtanDown ^ 2) 0 5 q11EdgeS002G009082F00AtanH1 q11EdgeS002G009082F00AtanH0 q11EdgeS002G009082F00AtanH1_exact hBridge33
theorem q11EdgeS002G009082F00AtanP0_exact : (q11EdgeS002G009082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G009082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G009082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eee65e5df05bcd47 : q11EdgeS002G009082F00AtanP1 = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G009082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F00AtanP1_exact : (q11EdgeS002G009082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G009082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G009082F00AtanP1 = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_eee65e5df05bcd47
  have hBridge2 : q11EdgeS002G009082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082F00AtanDown = N3.frac (14882256793) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14882256793 : Int) * (14882256793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (221481567252794644849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanDown) = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F00AtanDown ^ 2) = (q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanDown) := pow_two q11EdgeS002G009082F00AtanDown
  have hBridge10 : (q11EdgeS002G009082F00AtanDown ^ 2) = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (221481567252794644849 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (221481567252794644849 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F00AtanP0 * (q11EdgeS002G009082F00AtanDown ^ 2)) = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (221481567252794644849 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (221481567252794644849 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F00AtanP0 * (q11EdgeS002G009082F00AtanDown ^ 2)) = q11EdgeS002G009082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F00AtanDown ^ 2) 0 q11EdgeS002G009082F00AtanP0 q11EdgeS002G009082F00AtanP1 q11EdgeS002G009082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1ceafd2871add944 : q11EdgeS002G009082F00AtanP2 = N3.frac (49054084632754197204635129230332042232801) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G009082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F00AtanP2_exact : (q11EdgeS002G009082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G009082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G009082F00AtanP2 = N3.frac (49054084632754197204635129230332042232801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1ceafd2871add944
  have hBridge2 : q11EdgeS002G009082F00AtanP1 = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_eee65e5df05bcd47
  have hBridge3 : q11EdgeS002G009082F00AtanDown = N3.frac (14882256793) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14882256793 : Int) * (14882256793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (221481567252794644849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanDown) = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F00AtanDown ^ 2) = (q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanDown) := pow_two q11EdgeS002G009082F00AtanDown
  have hBridge10 : (q11EdgeS002G009082F00AtanDown ^ 2) = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (221481567252794644849 : Int) * (221481567252794644849 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (49054084632754197204635129230332042232801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F00AtanP1 * (q11EdgeS002G009082F00AtanDown ^ 2)) = N3.frac (49054084632754197204635129230332042232801) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49054084632754197204635129230332042232801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (49054084632754197204635129230332042232801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F00AtanP1 * (q11EdgeS002G009082F00AtanDown ^ 2)) = q11EdgeS002G009082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F00AtanDown ^ 2) 1 q11EdgeS002G009082F00AtanP1 q11EdgeS002G009082F00AtanP2 q11EdgeS002G009082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_faaca7cfda8bbf50 : q11EdgeS002G009082F00AtanP3 = N3.frac (10864575544613629025839493960241290714441951613752797773492049) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G009082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F00AtanP3_exact : (q11EdgeS002G009082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G009082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G009082F00AtanP3 = N3.frac (10864575544613629025839493960241290714441951613752797773492049) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_faaca7cfda8bbf50
  have hBridge2 : q11EdgeS002G009082F00AtanP2 = N3.frac (49054084632754197204635129230332042232801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1ceafd2871add944
  have hBridge3 : q11EdgeS002G009082F00AtanDown = N3.frac (14882256793) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14882256793 : Int) * (14882256793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (221481567252794644849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanDown) = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F00AtanDown ^ 2) = (q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanDown) := pow_two q11EdgeS002G009082F00AtanDown
  have hBridge10 : (q11EdgeS002G009082F00AtanDown ^ 2) = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49054084632754197204635129230332042232801 : Int) * (221481567252794644849 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (10864575544613629025839493960241290714441951613752797773492049 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F00AtanP2 * (q11EdgeS002G009082F00AtanDown ^ 2)) = N3.frac (10864575544613629025839493960241290714441951613752797773492049) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10864575544613629025839493960241290714441951613752797773492049 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (10864575544613629025839493960241290714441951613752797773492049 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F00AtanP2 * (q11EdgeS002G009082F00AtanDown ^ 2)) = q11EdgeS002G009082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F00AtanDown ^ 2) 2 q11EdgeS002G009082F00AtanP2 q11EdgeS002G009082F00AtanP3 q11EdgeS002G009082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ec616f792af76142 : q11EdgeS002G009082F00AtanP4 = N3.frac (2406303219157411482435347717313409485294230586454863034932211011790823473480305601) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G009082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F00AtanP4_exact : (q11EdgeS002G009082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G009082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G009082F00AtanP4 = N3.frac (2406303219157411482435347717313409485294230586454863034932211011790823473480305601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ec616f792af76142
  have hBridge2 : q11EdgeS002G009082F00AtanP3 = N3.frac (10864575544613629025839493960241290714441951613752797773492049) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_faaca7cfda8bbf50
  have hBridge3 : q11EdgeS002G009082F00AtanDown = N3.frac (14882256793) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14882256793 : Int) * (14882256793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (221481567252794644849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanDown) = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F00AtanDown ^ 2) = (q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanDown) := pow_two q11EdgeS002G009082F00AtanDown
  have hBridge10 : (q11EdgeS002G009082F00AtanDown ^ 2) = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10864575544613629025839493960241290714441951613752797773492049 : Int) * (221481567252794644849 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (2406303219157411482435347717313409485294230586454863034932211011790823473480305601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F00AtanP3 * (q11EdgeS002G009082F00AtanDown ^ 2)) = N3.frac (2406303219157411482435347717313409485294230586454863034932211011790823473480305601) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2406303219157411482435347717313409485294230586454863034932211011790823473480305601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (2406303219157411482435347717313409485294230586454863034932211011790823473480305601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F00AtanP3 * (q11EdgeS002G009082F00AtanDown ^ 2)) = q11EdgeS002G009082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F00AtanDown ^ 2) 3 q11EdgeS002G009082F00AtanP3 q11EdgeS002G009082F00AtanP4 q11EdgeS002G009082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9a6e84f3f5a877c6 : q11EdgeS002G009082F00AtanP5 = N3.frac (532951808264428482479477037348845290717695845607614949118731924550713622642789199604063191400780499249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G009082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F00AtanP5_exact : (q11EdgeS002G009082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G009082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G009082F00AtanP5 = N3.frac (532951808264428482479477037348845290717695845607614949118731924550713622642789199604063191400780499249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9a6e84f3f5a877c6
  have hBridge2 : q11EdgeS002G009082F00AtanP4 = N3.frac (2406303219157411482435347717313409485294230586454863034932211011790823473480305601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ec616f792af76142
  have hBridge3 : q11EdgeS002G009082F00AtanDown = N3.frac (14882256793) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14882256793 : Int) * (14882256793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (221481567252794644849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanDown) = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F00AtanDown ^ 2) = (q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanDown) := pow_two q11EdgeS002G009082F00AtanDown
  have hBridge10 : (q11EdgeS002G009082F00AtanDown ^ 2) = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2406303219157411482435347717313409485294230586454863034932211011790823473480305601 : Int) * (221481567252794644849 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (532951808264428482479477037348845290717695845607614949118731924550713622642789199604063191400780499249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F00AtanP4 * (q11EdgeS002G009082F00AtanDown ^ 2)) = N3.frac (532951808264428482479477037348845290717695845607614949118731924550713622642789199604063191400780499249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (532951808264428482479477037348845290717695845607614949118731924550713622642789199604063191400780499249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (532951808264428482479477037348845290717695845607614949118731924550713622642789199604063191400780499249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F00AtanP4 * (q11EdgeS002G009082F00AtanDown ^ 2)) = q11EdgeS002G009082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F00AtanDown ^ 2) 4 q11EdgeS002G009082F00AtanP4 q11EdgeS002G009082F00AtanP5 q11EdgeS002G009082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7bf829e3c3ba8331 : q11EdgeS002G009082F00AtanP6 = N3.frac (118039001764616533750825160880899197216577884301790703673421773374830866511207547304473795703147915884224660312055866218401) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G009082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F00AtanP6_exact : (q11EdgeS002G009082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G009082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G009082F00AtanP6 = N3.frac (118039001764616533750825160880899197216577884301790703673421773374830866511207547304473795703147915884224660312055866218401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7bf829e3c3ba8331
  have hBridge2 : q11EdgeS002G009082F00AtanP5 = N3.frac (532951808264428482479477037348845290717695845607614949118731924550713622642789199604063191400780499249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9a6e84f3f5a877c6
  have hBridge3 : q11EdgeS002G009082F00AtanDown = N3.frac (14882256793) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14882256793 : Int) * (14882256793 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (221481567252794644849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanDown) = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082F00AtanDown ^ 2) = (q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanDown) := pow_two q11EdgeS002G009082F00AtanDown
  have hBridge10 : (q11EdgeS002G009082F00AtanDown ^ 2) = N3.frac (221481567252794644849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (532951808264428482479477037348845290717695845607614949118731924550713622642789199604063191400780499249 : Int) * (221481567252794644849 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (118039001764616533750825160880899197216577884301790703673421773374830866511207547304473795703147915884224660312055866218401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082F00AtanP5 * (q11EdgeS002G009082F00AtanDown ^ 2)) = N3.frac (118039001764616533750825160880899197216577884301790703673421773374830866511207547304473795703147915884224660312055866218401) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (118039001764616533750825160880899197216577884301790703673421773374830866511207547304473795703147915884224660312055866218401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (118039001764616533750825160880899197216577884301790703673421773374830866511207547304473795703147915884224660312055866218401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082F00AtanP5 * (q11EdgeS002G009082F00AtanDown ^ 2)) = q11EdgeS002G009082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082F00AtanDown ^ 2) 5 q11EdgeS002G009082F00AtanP5 q11EdgeS002G009082F00AtanP6 q11EdgeS002G009082F00AtanP5_exact hBridge19
def q11EdgeS002G009082F00AtanSeries : QI := ⟨((124614792667223345503087339278832476373878722765234169812118179529610808830734706366590857759096210203500599123023804939583566063172306467966355229857407 : Rat) / (45045 * 2 ^ 494)), ((124614792669318746498423737914754848414750326011535591569930407306011950625805083463971775016383309188559012609021884774811552299984974432691157515938177 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G009082F00AtanShifted : QI := ⟨((124614792667223345503087339278832476373878722765234169812118179529610808830734706366590857759096210203500599123023804939583566063172306467966355229857407 : Rat) / (45045 * 2 ^ 494)), ((124614792669318746498423737914754848414750326011535591569930407306011950625805083463971775016383309188559012609021884774811552299984974432691157515938177 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G009082F00AtanPositive : QI := ⟨((66649431900313070274540950969490311822518797896677549993515693306667031854926196093676050268396837033867535428107121681724295856773341474049926888574989471863165258563 : Rat) / (859165191650390625 * 2 ^ 494)), ((66649431900353036876997156728646789382111969748679481366264895493284204317298939709962515924785124924321864373281332609582916611429131942127419096732384690965797041341 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G009082F00AtanValue : QI := ⟨((1667637862417 : Rat) / 1099511627776), ((1667637862419 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_19be2ecad706fe1d : q11EdgeS002G009082F00AtanSeries.lo = N3.frac (124614792667223345503087339278832476373878722765234169812118179529610808830734706366590857759096210203500599123023804939583566063172306467966355229857407) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G009082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19006772244bd92b : q11EdgeS002G009082F00AtanSeries.hi = N3.frac (124614792669318746498423737914754848414750326011535591569930407306011950625805083463971775016383309188559012609021884774811552299984974432691157515938177) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G009082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F00AtanSeries_exact : atser q11EdgeS002G009082F00AtanRatio = q11EdgeS002G009082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G009082F00AtanRatio q11EdgeS002G009082F00AtanDown q11EdgeS002G009082F00AtanUp q11EdgeS002G009082F00AtanH0 q11EdgeS002G009082F00AtanP6 q11EdgeS002G009082F00AtanSeries
    q11EdgeS002G009082F00AtanDown_exact q11EdgeS002G009082F00AtanUp_exact q11EdgeS002G009082F00AtanH0_exact q11EdgeS002G009082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F00AtanDown = N3.frac (14882256793) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G009082F00AtanUp = N3.frac (59529027173) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G009082F00AtanH0 = N3.frac (8524674053891440776954273790706261834634256474612958386939902240694111664755966368178449051115465389720863488472789173) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3ad66862f591cda9
  have hBridge7 : q11EdgeS002G009082F00AtanP6 = N3.frac (118039001764616533750825160880899197216577884301790703673421773374830866511207547304473795703147915884224660312055866218401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7bf829e3c3ba8331
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (14882256793 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14882256793 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G009082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (14882256793 : Int) * (8524674053891440776954273790706261834634256474612958386939902240694111664755966368178449051115465389720863488472789173 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (126866388346636742587384938972120125456122306089812931999862682604325864357915019170103262427167539023529713025149843865536102189 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanH0) = N3.frac (126866388346636742587384938972120125456122306089812931999862682604325864357915019170103262427167539023529713025149843865536102189) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14882256793 : Int) * (118039001764616533750825160880899197216577884301790703673421773374830866511207547304473795703147915884224660312055866218401 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1756686735850403396453331519875079941724662910863892761808031240361683198362494731504873985393667282651795052467210914824297503847993 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanP6) = N3.frac (1756686735850403396453331519875079941724662910863892761808031240361683198362494731504873985393667282651795052467210914824297503847993) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1756686735850403396453331519875079941724662910863892761808031240361683198362494731504873985393667282651795052467210914824297503847993 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1756686735850403396453331519875079941724662910863892761808031240361683198362494731504873985393667282651795052467210914824297503847993 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanP6) / (13 : Rat)) = N3.frac (1756686735850403396453331519875079941724662910863892761808031240361683198362494731504873985393667282651795052467210914824297503847993) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((126866388346636742587384938972120125456122306089812931999862682604325864357915019170103262427167539023529713025149843865536102189 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1756686735850403396453331519875079941724662910863892761808031240361683198362494731504873985393667282651795052467210914824297503847993 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (124614792667223345503087339278832476373878722765234169812118179529610808830734706366590857759096210203500599123023804939583566063172306467966355229857407 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanH0) - ((q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanP6) / (13 : Rat))) = N3.frac (124614792667223345503087339278832476373878722765234169812118179529610808830734706366590857759096210203500599123023804939583566063172306467966355229857407) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((126866388346636742587384938972120125456122306089812931999862682604325864357915019170103262427167539023529713025149843865536102189 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1756686735850403396453331519875079941724662910863892761808031240361683198362494731504873985393667282651795052467210914824297503847993 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (124614792667223357676926418722128013795466155499538165964032151816387648160391202073055422411184699532277317901138073716523279660943946200348056896448897 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanH0) + ((q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanP6) / (13 : Rat))) = N3.frac (124614792667223357676926418722128013795466155499538165964032151816387648160391202073055422411184699532277317901138073716523279660943946200348056896448897) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((59529027173 : Int) * 274877906944 - (14882256793 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G009082F00AtanUp - q11EdgeS002G009082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((124614792667223357676926418722128013795466155499538165964032151816387648160391202073055422411184699532277317901138073716523279660943946200348056896448897 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (124614792669318746498423737914754848414750326011535591569930407306011950625805083463971775016383309188559012609021884774811552299984974432691157515938177 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanH0) + ((q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G009082F00AtanUp - q11EdgeS002G009082F00AtanDown)) = N3.frac (124614792669318746498423737914754848414750326011535591569930407306011950625805083463971775016383309188559012609021884774811552299984974432691157515938177) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G009082F00AtanSeries.lo = N3.frac (124614792667223345503087339278832476373878722765234169812118179529610808830734706366590857759096210203500599123023804939583566063172306467966355229857407) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_19be2ecad706fe1d
  have hBridge52 : q11EdgeS002G009082F00AtanSeries.hi = N3.frac (124614792669318746498423737914754848414750326011535591569930407306011950625805083463971775016383309188559012609021884774811552299984974432691157515938177) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_19006772244bd92b
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (124614792667223345503087339278832476373878722765234169812118179529610808830734706366590857759096210203500599123023804939583566063172306467966355229857407 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (124614792667223345503087339278832476373878722765234169812118179529610808830734706366590857759096210203500599123023804939583566063172306467966355229857407 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanH0) - ((q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanP6) / (13 : Rat))) = q11EdgeS002G009082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (124614792669318746498423737914754848414750326011535591569930407306011950625805083463971775016383309188559012609021884774811552299984974432691157515938177 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (124614792669318746498423737914754848414750326011535591569930407306011950625805083463971775016383309188559012609021884774811552299984974432691157515938177 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanH0) + ((q11EdgeS002G009082F00AtanDown * q11EdgeS002G009082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G009082F00AtanUp - q11EdgeS002G009082F00AtanDown)) = q11EdgeS002G009082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_801f034c74f72e53 : q11EdgeS002G009082F00AtanShifted.lo = N3.frac (124614792667223345503087339278832476373878722765234169812118179529610808830734706366590857759096210203500599123023804939583566063172306467966355229857407) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G009082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_54f47ef90876e895 : q11EdgeS002G009082F00AtanShifted.hi = N3.frac (124614792669318746498423737914754848414750326011535591569930407306011950625805083463971775016383309188559012609021884774811552299984974432691157515938177) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G009082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F00AtanShifted_exact : atanS q11EdgeS002G009082F00AtanReduced = q11EdgeS002G009082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G009082F00AtanReduced q11EdgeS002G009082F00AtanRatio q11EdgeS002G009082F00AtanIndex q11EdgeS002G009082F00AtanSeries q11EdgeS002G009082F00AtanShifted
    q11EdgeS002G009082F00AtanIndex_exact q11EdgeS002G009082F00AtanRatio_exact q11EdgeS002G009082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F00AtanSeries.lo = N3.frac (124614792667223345503087339278832476373878722765234169812118179529610808830734706366590857759096210203500599123023804939583566063172306467966355229857407) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_19be2ecad706fe1d
  have hBridge5 : q11EdgeS002G009082F00AtanSeries.hi = N3.frac (124614792669318746498423737914754848414750326011535591569930407306011950625805083463971775016383309188559012609021884774811552299984974432691157515938177) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_19006772244bd92b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (124614792667223345503087339278832476373878722765234169812118179529610808830734706366590857759096210203500599123023804939583566063172306467966355229857407 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (124614792667223345503087339278832476373878722765234169812118179529610808830734706366590857759096210203500599123023804939583566063172306467966355229857407 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G009082F00AtanSeries.lo) = N3.frac (124614792667223345503087339278832476373878722765234169812118179529610808830734706366590857759096210203500599123023804939583566063172306467966355229857407) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (124614792669318746498423737914754848414750326011535591569930407306011950625805083463971775016383309188559012609021884774811552299984974432691157515938177 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (124614792669318746498423737914754848414750326011535591569930407306011950625805083463971775016383309188559012609021884774811552299984974432691157515938177 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G009082F00AtanSeries.hi) = N3.frac (124614792669318746498423737914754848414750326011535591569930407306011950625805083463971775016383309188559012609021884774811552299984974432691157515938177) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G009082F00AtanShifted.lo = N3.frac (124614792667223345503087339278832476373878722765234169812118179529610808830734706366590857759096210203500599123023804939583566063172306467966355229857407) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_801f034c74f72e53
  have hBridge17 : q11EdgeS002G009082F00AtanShifted.hi = N3.frac (124614792669318746498423737914754848414750326011535591569930407306011950625805083463971775016383309188559012609021884774811552299984974432691157515938177) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_54f47ef90876e895
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (124614792667223345503087339278832476373878722765234169812118179529610808830734706366590857759096210203500599123023804939583566063172306467966355229857407 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (124614792667223345503087339278832476373878722765234169812118179529610808830734706366590857759096210203500599123023804939583566063172306467966355229857407 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G009082F00AtanSeries.lo) = q11EdgeS002G009082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (124614792669318746498423737914754848414750326011535591569930407306011950625805083463971775016383309188559012609021884774811552299984974432691157515938177 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (124614792669318746498423737914754848414750326011535591569930407306011950625805083463971775016383309188559012609021884774811552299984974432691157515938177 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G009082F00AtanSeries.hi) = q11EdgeS002G009082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G009082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ad08b2ce06bc5019 : q11EdgeS002G009082F00AtanPositive.lo = N3.frac (66649431900313070274540950969490311822518797896677549993515693306667031854926196093676050268396837033867535428107121681724295856773341474049926888574989471863165258563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G009082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c521ad03e87487e7 : q11EdgeS002G009082F00AtanPositive.hi = N3.frac (66649431900353036876997156728646789382111969748679481366264895493284204317298939709962515924785124924321864373281332609582916611429131942127419096732384690965797041341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G009082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082F00AtanPositive_exact : atanP q11EdgeS002G009082F00AtanMagnitude = q11EdgeS002G009082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G009082F00AtanMagnitude q11EdgeS002G009082F00AtanReduced q11EdgeS002G009082F00AtanShifted q11EdgeS002G009082F00AtanPositive
    q11EdgeS002G009082F00AtanReduced_exact q11EdgeS002G009082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F00AtanMagnitude = N3.frac (908766727496511339861) (49201843662500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt7 : (1 : Int) * 49201843662500000000 < (908766727496511339861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 859564883834011339860 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G009082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G009082F00AtanShifted.lo = N3.frac (124614792667223345503087339278832476373878722765234169812118179529610808830734706366590857759096210203500599123023804939583566063172306467966355229857407) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_801f034c74f72e53
  have hBridge24 : q11EdgeS002G009082F00AtanShifted.hi = N3.frac (124614792669318746498423737914754848414750326011535591569930407306011950625805083463971775016383309188559012609021884774811552299984974432691157515938177) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_54f47ef90876e895
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (124614792669318746498423737914754848414750326011535591569930407306011950625805083463971775016383309188559012609021884774811552299984974432691157515938177 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66649431900313070274540950969490311822518797896677549993515693306667031854926196093676050268396837033867535428107121681724295856773341474049926888574989471863165258563 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082F00AtanShifted.hi) = N3.frac (66649431900313070274540950969490311822518797896677549993515693306667031854926196093676050268396837033867535428107121681724295856773341474049926888574989471863165258563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (124614792667223345503087339278832476373878722765234169812118179529610808830734706366590857759096210203500599123023804939583566063172306467966355229857407 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66649431900353036876997156728646789382111969748679481366264895493284204317298939709962515924785124924321864373281332609582916611429131942127419096732384690965797041341 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082F00AtanShifted.lo) = N3.frac (66649431900353036876997156728646789382111969748679481366264895493284204317298939709962515924785124924321864373281332609582916611429131942127419096732384690965797041341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G009082F00AtanPositive.lo = N3.frac (66649431900313070274540950969490311822518797896677549993515693306667031854926196093676050268396837033867535428107121681724295856773341474049926888574989471863165258563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ad08b2ce06bc5019
  have hBridge46 : q11EdgeS002G009082F00AtanPositive.hi = N3.frac (66649431900353036876997156728646789382111969748679481366264895493284204317298939709962515924785124924321864373281332609582916611429131942127419096732384690965797041341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c521ad03e87487e7
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (66649431900313070274540950969490311822518797896677549993515693306667031854926196093676050268396837033867535428107121681724295856773341474049926888574989471863165258563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66649431900313070274540950969490311822518797896677549993515693306667031854926196093676050268396837033867535428107121681724295856773341474049926888574989471863165258563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082F00AtanShifted.hi) = q11EdgeS002G009082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (66649431900353036876997156728646789382111969748679481366264895493284204317298939709962515924785124924321864373281332609582916611429131942127419096732384690965797041341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66649431900353036876997156728646789382111969748679481366264895493284204317298939709962515924785124924321864373281332609582916611429131942127419096732384690965797041341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082F00AtanShifted.lo) = q11EdgeS002G009082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G009082F00AtanValue_exact : atanI q11EdgeS002G009082F00AtanArgument = q11EdgeS002G009082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G009082F00AtanArgument q11EdgeS002G009082F00AtanMagnitude q11EdgeS002G009082F00AtanPositive q11EdgeS002G009082F00AtanValue
    q11EdgeS002G009082F00AtanMagnitude_exact q11EdgeS002G009082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F00AtanArgument = N3.frac (908766727496511339861) (49201843662500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (49201843662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201843662499999999 rfl
  have hInt7 : (0 : Int) * 49201843662500000000 ≤ (908766727496511339861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908766727496511339861 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G009082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082F00AtanPositive.lo = N3.frac (66649431900313070274540950969490311822518797896677549993515693306667031854926196093676050268396837033867535428107121681724295856773341474049926888574989471863165258563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ad08b2ce06bc5019
  have hBridge10 : q11EdgeS002G009082F00AtanPositive.hi = N3.frac (66649431900353036876997156728646789382111969748679481366264895493284204317298939709962515924785124924321864373281332609582916611429131942127419096732384690965797041341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c521ad03e87487e7
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1667637862417 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (66649431900313070274540950969490311822518797896677549993515693306667031854926196093676050268396837033867535428107121681724295856773341474049926888574989471863165258563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18197892231381302025871240318518783915958336353795475224474288518773454876744097354085940219228048269636250676211649750275458106495701548125871615131384978296052645888 rfl
  have hInt13 : (66649431900313070274540950969490311822518797896677549993515693306667031854926196093676050268396837033867535428107121681724295856773341474049926888574989471863165258563 : Int) * 1099511627776 < ((1667637862417 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25745596346426157368686274436491583659805914688811907741291563120703066990486009632888806159676637930643250608902025664826246288652279955505953690468615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G009082F00AtanPositive.lo) = N3.frac (1667637862417) 1099511627776 := root129_rdn_cert (1667637862417 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1667637862419 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (66649431900353036876997156728646789382111969748679481366264895493284204317298939709962515924785124924321864373281332609582916611429131942127419096732384690965797041341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18198147776872916634238183806212843669742213258505596671494253937274377807758588540517905375471752763606466577297386281019461851216143143588289277226226466087675887615 rfl
  have hInt17 : (66649431900353036876997156728646789382111969748679481366264895493284204317298939709962515924785124924321864373281332609582916611429131942127419096732384690965797041341 : Int) * 1099511627776 ≤ (1667637862419 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25745340800934542760319330948797523906022037784101786294271597702202144059471518446456841003432933436673034707816289134082242543931838360043536028373773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G009082F00AtanPositive.hi) = N3.frac (1667637862419) 1099511627776 := root129_rup_cert (1667637862419 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G009082F00AtanValue.lo = N3.frac (1667637862417) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G009082F00AtanValue.hi = N3.frac (1667637862419) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1667637862417 : Int) * 1099511627776 = (1667637862417 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G009082F00AtanPositive.lo) = q11EdgeS002G009082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1667637862419 : Int) * 1099511627776 = (1667637862419 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G009082F00AtanPositive.hi) = q11EdgeS002G009082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G009082F00 : EV := ⟨⟨((232868783075 : Rat) / 549755813888), ((232868783077 : Rat) / 549755813888)⟩, ⟨((585067473927 : Rat) / 549755813888), ((1170134947855 : Rat) / 1099511627776)⟩, ⟨((1667637862417 : Rat) / 1099511627776), ((1667637862419 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G009082F00AtU_exact : edge q11EdgeS002G009082F00U q11EdgeS002G009082Y = q11EdgeS002G009082F00 := by
  refine q11Edge082_exact q11EdgeS002G009082F00U q11EdgeS002G009082Y q11EdgeS002G009082F00LogArgument q11EdgeS002G009082F00AtanArgument q11EdgeS002G009082F00LogValue q11EdgeS002G009082F00AtanValue q11EdgeS002G009082F00
    q11EdgeS002G009082F00LogArgument_exact q11EdgeS002G009082F00AtanArgument_exact q11EdgeS002G009082F00LogValue_exact q11EdgeS002G009082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082F00U = N3.frac (908766727496511339861) (313977208394829445000) := rfl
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
  have hInt18 : (0 : Int) * 313977208394829445000 ≤ (908766727496511339861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908766727496511339861 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G009082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62795441678965889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62795441678965888 rfl
  have hInt22 : (0 : Int) * 62795441678965889 ≤ (9840368732500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9840368732500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G009082F00LogValue.lo = N3.frac (585067473927) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G009082F00LogValue.hi = N3.frac (1170134947855) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (585067473927 : Int) * (549755813888 : Int) = (585067473927 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F00LogValue.lo) = N3.frac (585067473927) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1170134947855 : Int) * (1099511627776 : Int) = (1170134947855 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F00LogValue.hi) = N3.frac (1170134947855) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G009082F00AtanValue.lo = N3.frac (1667637862417) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G009082F00AtanValue.hi = N3.frac (1667637862419) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((585067473927 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (35311660039 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F00LogValue.lo) - (1 : Rat)) = N3.frac (35311660039) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172610795743381647586922332160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (908766727496511339861 : Int) * (35311660039 : Int) * (172610795743381647586922332160000 : Int) = (32090061736111361991680021514579 : Int) * 313977208394829445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F00LogValue.lo) - (1 : Rat))) = N3.frac (32090061736111361991680021514579) (172610795743381647586922332160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9840368732500000 : Int) * (1667637862417 : Int) * (2157634946792270594836529152 : Int) = (512817858701918239889140625 : Int) * 62795441678965889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G009082Y * q11EdgeS002G009082F00AtanValue.lo) = N3.frac (512817858701918239889140625) (2157634946792270594836529152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172610795743381647586922332160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172610795743381647586922332160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((32090061736111361991680021514579 : Int) * 2157634946792270594836529152 + (512817858701918239889140625 : Int) * 172610795743381647586922332160000) * (172610795743381647586922332160000 : Int) = (73115490432264821182811271514579 : Int) * 172610795743381647586922332160000 * 2157634946792270594836529152 := rfl
  have hBridge57 : ((q11EdgeS002G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F00AtanValue.lo)) = N3.frac (73115490432264821182811271514579) (172610795743381647586922332160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1170134947855 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (70623320079 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F00LogValue.hi) - (1 : Rat)) = N3.frac (70623320079) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (345221591486763295173844664320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (908766727496511339861 : Int) * (70623320079 : Int) * (345221591486763295173844664320000 : Int) = (64180123473131490710856554369019 : Int) * 313977208394829445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F00LogValue.hi) - (1 : Rat))) = N3.frac (64180123473131490710856554369019) (345221591486763295173844664320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9840368732500000 : Int) * (1667637862419 : Int) * (2157634946792270594836529152 : Int) = (512817858702533262934921875 : Int) * 62795441678965889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G009082Y * q11EdgeS002G009082F00AtanValue.hi) = N3.frac (512817858702533262934921875) (2157634946792270594836529152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (345221591486763295173844664320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (345221591486763295173844664320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((64180123473131490710856554369019 : Int) * 2157634946792270594836529152 + (512817858702533262934921875 : Int) * 345221591486763295173844664320000) * (345221591486763295173844664320000 : Int) = (146230980865536812780444054369019 : Int) * 345221591486763295173844664320000 * 2157634946792270594836529152 := rfl
  have hBridge77 : ((q11EdgeS002G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F00AtanValue.hi)) = N3.frac (146230980865536812780444054369019) (345221591486763295173844664320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172610795743381647586922332160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (465737566150 : Int) * 172610795743381647586922332160000 ≤ (73115490432264821182811271514579 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82698891304159265514784821346304 rfl
  have hInt80 : (73115490432264821182811271514579 : Int) * 1099511627776 < ((465737566150 : Int)+1) * 172610795743381647586922332160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89911904439222382072137510813695 rfl
  have hBridge81 : (rdn ((q11EdgeS002G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F00AtanValue.lo))) = N3.frac (465737566150) 1099511627776 := root129_rdn_cert (465737566150 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (345221591486763295173844664320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((465737566154 : Int)-1) * 345221591486763295173844664320000 < (146230980865536812780444054369019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237128590396257735299046513311743 rfl
  have hInt84 : (146230980865536812780444054369019 : Int) * 1099511627776 ≤ (465737566154 : Int) * 345221591486763295173844664320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108093001090505559874798151008256 rfl
  have hBridge85 : (rup ((q11EdgeS002G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F00AtanValue.hi))) = N3.frac (465737566154) 1099511627776 := root129_rup_cert (465737566154 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G009082F00.g.lo = N3.frac (232868783075) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (465737566150 : Int) * 549755813888 = (232868783075 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F00AtanValue.lo))) = q11EdgeS002G009082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G009082F00.g.hi = N3.frac (232868783077) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (465737566154 : Int) * 549755813888 = (232868783077 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082F00AtanValue.hi))) = q11EdgeS002G009082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G009082F00.l.lo = N3.frac (585067473927) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (585067473927 : Int) * 549755813888 = (585067473927 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F00LogValue.lo) = q11EdgeS002G009082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G009082F00.l.hi = N3.frac (1170134947855) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1170134947855 : Int) * 1099511627776 = (1170134947855 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082F00LogValue.hi) = q11EdgeS002G009082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G009082F00.a.lo = N3.frac (1667637862417) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1667637862417 : Int) * 1099511627776 = (1667637862417 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G009082F00AtanValue.lo = q11EdgeS002G009082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G009082F00.a.hi = N3.frac (1667637862419) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1667637862419 : Int) * 1099511627776 = (1667637862419 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G009082F00AtanValue.hi = q11EdgeS002G009082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G009082F00_exact : edge (q11EdgeS002G009082X + frequencyEdge 0) q11EdgeS002G009082Y = q11EdgeS002G009082F00 := by
  rw [q11EdgeS002G009082F00U_exact]
  exact q11EdgeS002G009082F00AtU_exact

end Li2Lean.P0.Q11Data
end
