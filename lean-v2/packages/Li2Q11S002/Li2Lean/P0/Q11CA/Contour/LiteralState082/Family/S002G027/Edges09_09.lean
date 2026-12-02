/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G027.Coordinates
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
def q11EdgeS002G027082F00U : Rat := ((14543944226035595116989 : Rat) / 5034145872028573805000)
def q11EdgeS002G027082F00LogArgument : Rat := ((212421635487559345322415689123381460596426121 : Rat) / 25342624660862329788976982382332178025000000)
def q11EdgeS002G027082F00AtanArgument : Rat := ((4847981408678531705663 : Rat) / 315404825850000000000)
theorem q11EdgeS002G027082F00U_exact : q11EdgeS002G027082X + frequencyEdge 0 = q11EdgeS002G027082F00U := by
  have hBridge1 : q11EdgeS002G027082X = N3.frac (12026871290021308214489) (5034145872028573805000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026871290021308214489 : Int) * 2 + (1 : Int) * 5034145872028573805000) * (5034145872028573805000 : Int) = (14543944226035595116989 : Int) * 5034145872028573805000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G027082X + frequencyEdge 0) = N3.frac (14543944226035595116989) (5034145872028573805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G027082F00U = N3.frac (14543944226035595116989) (5034145872028573805000) := rfl
  have hInt9 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14543944226035595116989 : Int) * 5034145872028573805000 = (14543944226035595116989 : Int) * 5034145872028573805000 := rfl
  have hBridge12 : (q11EdgeS002G027082X + frequencyEdge 0) = q11EdgeS002G027082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G027082F00LogArgument_exact : q11EdgeS002G027082F00U ^ 2 + q11EdgeS002G027082Y ^ 2 = q11EdgeS002G027082F00LogArgument := by
  have hBridge1 : q11EdgeS002G027082F00U = N3.frac (14543944226035595116989) (5034145872028573805000) := rfl
  have hInt2 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14543944226035595116989 : Int) * (14543944226035595116989 : Int) * (25342624660862329788976982382332178025000000 : Int) = (211526313650034125868413189123381460596426121 : Int) * 5034145872028573805000 * 5034145872028573805000 := rfl
  have hBridge6 : (q11EdgeS002G027082F00U * q11EdgeS002G027082F00U) = N3.frac (211526313650034125868413189123381460596426121) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F00U ^ 2) = (q11EdgeS002G027082F00U * q11EdgeS002G027082F00U) := pow_two q11EdgeS002G027082F00U
  have hBridge8 : (q11EdgeS002G027082F00U ^ 2) = N3.frac (211526313650034125868413189123381460596426121) (25342624660862329788976982382332178025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt10 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1013704986434493191559079295293287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189242895510000000 : Int) * (189242895510000000 : Int) * (1013704986434493191559079295293287121 : Int) = (35812873501008778160100000000000000 : Int) * 1006829174405714761 * 1006829174405714761 := rfl
  have hBridge14 : (q11EdgeS002G027082Y * q11EdgeS002G027082Y) = N3.frac (35812873501008778160100000000000000) (1013704986434493191559079295293287121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G027082Y ^ 2) = (q11EdgeS002G027082Y * q11EdgeS002G027082Y) := pow_two q11EdgeS002G027082Y
  have hBridge16 : (q11EdgeS002G027082Y ^ 2) = N3.frac (35812873501008778160100000000000000) (1013704986434493191559079295293287121) := hBridge15.trans hBridge14
  have hInt17 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1013704986434493191559079295293287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((211526313650034125868413189123381460596426121 : Int) * 1013704986434493191559079295293287121 + (35812873501008778160100000000000000 : Int) * 25342624660862329788976982382332178025000000) * (25342624660862329788976982382332178025000000 : Int) = (212421635487559345322415689123381460596426121 : Int) * 25342624660862329788976982382332178025000000 * 1013704986434493191559079295293287121 := rfl
  have hBridge21 : ((q11EdgeS002G027082F00U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = N3.frac (212421635487559345322415689123381460596426121) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G027082F00LogArgument = N3.frac (212421635487559345322415689123381460596426121) (25342624660862329788976982382332178025000000) := rfl
  have hInt23 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212421635487559345322415689123381460596426121 : Int) * 25342624660862329788976982382332178025000000 = (212421635487559345322415689123381460596426121 : Int) * 25342624660862329788976982382332178025000000 := rfl
  have hBridge26 : ((q11EdgeS002G027082F00U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = q11EdgeS002G027082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G027082F00AtanArgument_exact : q11EdgeS002G027082F00U / q11EdgeS002G027082Y = q11EdgeS002G027082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G027082F00U = N3.frac (14543944226035595116989) (5034145872028573805000) := rfl
  have hBridge2 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315404825850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (189242895510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14543944226035595116989 : Int) * 1006829174405714761 * (315404825850000000000 : Int) = (4847981408678531705663 : Int) * 5034145872028573805000 * (189242895510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G027082F00U / q11EdgeS002G027082Y) = N3.frac (4847981408678531705663) (315404825850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G027082F00AtanArgument = N3.frac (4847981408678531705663) (315404825850000000000) := rfl
  have hInt10 : (315404825850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (315404825850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4847981408678531705663 : Int) * 315404825850000000000 = (4847981408678531705663 : Int) * 315404825850000000000 := rfl
  have hBridge13 : (q11EdgeS002G027082F00U / q11EdgeS002G027082Y) = q11EdgeS002G027082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G027082F00LogK : Int := 3
def q11EdgeS002G027082F00LogDown : Rat := ((144001497807 : Rat) / 137438953472)
def q11EdgeS002G027082F00LogUp : Rat := ((1152011982457 : Rat) / 1099511627776)
def q11EdgeS002G027082F00LogY : Rat := ((6562544335 : Rat) / 281440451279)
theorem q11EdgeS002G027082F00LogK_exact : logRed q11EdgeS002G027082F00LogArgument = q11EdgeS002G027082F00LogK := by
  have hBridge1 : q11EdgeS002G027082F00LogArgument = N3.frac (212421635487559345322415689123381460596426121) (25342624660862329788976982382332178025000000) := rfl
  have hInt2 : (25342624660862329788976982382332178025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10679040574226728554592689000695764102939719 : Int) * 212421635487559345322415689123381460596426121 + (89511615097962707985387042617646029382471412 : Int) * 25342624660862329788976982382332178025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G027082F00LogArgument.num = (212421635487559345322415689123381460596426121 : Int) ∧ q11EdgeS002G027082F00LogArgument.den = (25342624660862329788976982382332178025000000 : Nat) := N3.canonical hInt2 (-10679040574226728554592689000695764102939719) (89511615097962707985387042617646029382471412) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 212421635487559345322415689123381460596426121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (212421635487559345322415689123381460596426121 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 212421635487559345322415689123381460596426121 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25342624660862329788976982382332178025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25342624660862329788976982382332178025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25342624660862329788976982382332178025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (202740997286898638311815859058657424200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212421635487559345322415689123381460596426121 : Int) * 1 * (202740997286898638311815859058657424200000000 : Int) = (212421635487559345322415689123381460596426121 : Int) * 25342624660862329788976982382332178025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G027082F00LogArgument / pow2z (3 : Int)) = N3.frac (212421635487559345322415689123381460596426121) (202740997286898638311815859058657424200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (202740997286898638311815859058657424200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202740997286898638311815859058657424199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (212421635487559345322415689123381460596426121 : Int) * 3 ≤ (4 : Int) * 202740997286898638311815859058657424200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173699082684916517280016368864485315010721637 rfl
  have hBridge42 : (q11EdgeS002G027082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (202740997286898638311815859058657424200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202740997286898638311815859058657424199999999 rfl
  have hInt45 : (2 : Int) * 202740997286898638311815859058657424200000000 ≤ (212421635487559345322415689123381460596426121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231782911888880759343615349252829533389278363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G027082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G027082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G027082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 212421635487559345322415689123381460596426121 : Int) - (Nat.log2 25342624660862329788976982382332178025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G027082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G027082F00LogDown_exact : rdn (q11EdgeS002G027082F00LogArgument / pow2z q11EdgeS002G027082F00LogK) = q11EdgeS002G027082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G027082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G027082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F00LogArgument = N3.frac (212421635487559345322415689123381460596426121) (25342624660862329788976982382332178025000000) := rfl
  have hInt10 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202740997286898638311815859058657424200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212421635487559345322415689123381460596426121 : Int) * 1 * (202740997286898638311815859058657424200000000 : Int) = (212421635487559345322415689123381460596426121 : Int) * 25342624660862329788976982382332178025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F00LogArgument / pow2z q11EdgeS002G027082F00LogK) = N3.frac (212421635487559345322415689123381460596426121) (202740997286898638311815859058657424200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202740997286898638311815859058657424200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1152011982456 : Int) * 202740997286898638311815859058657424200000000 ≤ (212421635487559345322415689123381460596426121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179885455328265005185302999352338273635536896 rfl
  have hInt18 : (212421635487559345322415689123381460596426121 : Int) * 1099511627776 < ((1152011982456 : Int)+1) * 202740997286898638311815859058657424200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22855541958633633126512859706319150564463103 rfl
  have hBridge19 : (rdn (q11EdgeS002G027082F00LogArgument / pow2z q11EdgeS002G027082F00LogK)) = N3.frac (1152011982456) 1099511627776 := root129_rdn_cert (1152011982456 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082F00LogDown = N3.frac (144001497807) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1152011982456 : Int) * 137438953472 = (144001497807 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G027082F00LogArgument / pow2z q11EdgeS002G027082F00LogK)) = q11EdgeS002G027082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082F00LogUp_exact : rup (q11EdgeS002G027082F00LogArgument / pow2z q11EdgeS002G027082F00LogK) = q11EdgeS002G027082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G027082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G027082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F00LogArgument = N3.frac (212421635487559345322415689123381460596426121) (25342624660862329788976982382332178025000000) := rfl
  have hInt10 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202740997286898638311815859058657424200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212421635487559345322415689123381460596426121 : Int) * 1 * (202740997286898638311815859058657424200000000 : Int) = (212421635487559345322415689123381460596426121 : Int) * 25342624660862329788976982382332178025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F00LogArgument / pow2z q11EdgeS002G027082F00LogK) = N3.frac (212421635487559345322415689123381460596426121) (202740997286898638311815859058657424200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202740997286898638311815859058657424200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1152011982457 : Int)-1) * 202740997286898638311815859058657424200000000 < (212421635487559345322415689123381460596426121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179885455328265005185302999352338273635536895 rfl
  have hInt18 : (212421635487559345322415689123381460596426121 : Int) * 1099511627776 ≤ (1152011982457 : Int) * 202740997286898638311815859058657424200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22855541958633633126512859706319150564463104 rfl
  have hBridge19 : (rup (q11EdgeS002G027082F00LogArgument / pow2z q11EdgeS002G027082F00LogK)) = N3.frac (1152011982457) 1099511627776 := root129_rup_cert (1152011982457 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082F00LogUp = N3.frac (1152011982457) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1152011982457 : Int) * 1099511627776 = (1152011982457 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G027082F00LogArgument / pow2z q11EdgeS002G027082F00LogK)) = q11EdgeS002G027082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082F00LogY_exact : logCoordinate q11EdgeS002G027082F00LogDown = q11EdgeS002G027082F00LogY := by
  have hBridge1 : q11EdgeS002G027082F00LogDown = N3.frac (144001497807) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((144001497807 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (6562544335 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G027082F00LogDown - (1 : Rat)) = N3.frac (6562544335) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((144001497807 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (281440451279 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G027082F00LogDown + (1 : Rat)) = N3.frac (281440451279) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6562544335 : Int) * 137438953472 * (281440451279 : Int) = (6562544335 : Int) * 137438953472 * (281440451279 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G027082F00LogDown - (1 : Rat)) / (q11EdgeS002G027082F00LogDown + (1 : Rat))) = N3.frac (6562544335) (281440451279) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G027082F00LogDown = ((q11EdgeS002G027082F00LogDown - (1 : Rat)) / (q11EdgeS002G027082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G027082F00LogDown = N3.frac (6562544335) (281440451279) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G027082F00LogY = N3.frac (6562544335) (281440451279) := rfl
  have hInt23 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6562544335 : Int) * 281440451279 = (6562544335 : Int) * 281440451279 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G027082F00LogDown = q11EdgeS002G027082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G027082F00LogH0 : Rat := ((2161111373160527984555059334999450763521654106790257684986608947949227898569726972444887997641109458171082446310070268 : Rat) / 2160719639996774900320799026890553704197838228456801663767435776814309498732053577733644595880009971801866252457814293)
def q11EdgeS002G027082F00LogH1 : Rat := ((9095903395873530463683766635381806656340921536834463699399465922936587830446994979981956058951 : Rat) / 27278807588835006842199123230825529835104612506375487345797914629056079777863603542484650001973)
def q11EdgeS002G027082F00LogH2 : Rat := ((344525244982573967187077794221980733931069074585212396994797736803775328 : Rat) / 1721957188924781228040866476076828544636019816018015098719313742784132265)
def q11EdgeS002G027082F00LogH3 : Rat := ((621391016038923106263479873157418149671954729519 : Rat) / 4347897613682118405277487255326473326342822255733)
def q11EdgeS002G027082F00LogH4 : Rat := ((871683606670738465424276 : Rat) / 7841664033996590100848259)
def q11EdgeS002G027082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082F00LogP1 : Rat := ((43066988148840592225 : Rat) / 79208727616127172735841)
def q11EdgeS002G027082F00LogP2 : Rat := ((1854765468212376020687458493888730450625 : Rat) / 6274022530565827424642838752274853284765977281)
def q11EdgeS002G027082F00LogP3 : Rat := ((79879162438381170261643985700314201512806651024416121390625 : Rat) / 496957341681033543446137511133283851265806584709383866874260820428321)
def q11EdgeS002G027082F00LogP4 : Rat := ((3440154942073074442849806844459252346525823007732849667329588630118115562890625 : Rat) / 39363358714047628920922255744336983889039844886544714784701175510903434022891202803008152961)
def q11EdgeS002G027082F00LogP5 : Rat := ((148157112120436491077236286472921654752973040301778961555175484650463527502030584269129857900390625 : Rat) / 3117921558436904618067531063334132329289809853473018273834683660626709233379586692256341408196262585572678574975201)
def q11EdgeS002G027082F00LogP6 : Rat := ((6380680591857285226336935080130656325075848410459724313924777294253523082544009702516411413317885077511735683837890625 : Rat) / 246966599450679519229407635805111347590232620859608887073190800957466139548472536827436660848615707675999841870808235873972937549898879041)
theorem q11EdgeS002G027082F00LogH6_exact : hsum (q11EdgeS002G027082F00LogY ^ 2) 6 0 = q11EdgeS002G027082F00LogH6 := by
  have hBridge1 : q11EdgeS002G027082F00LogY = N3.frac (6562544335) (281440451279) := rfl
  have hInt2 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6562544335 : Int) * (6562544335 : Int) * (79208727616127172735841 : Int) = (43066988148840592225 : Int) * 281440451279 * 281440451279 := rfl
  have hBridge6 : (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogY) = N3.frac (43066988148840592225) (79208727616127172735841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F00LogY ^ 2) = (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogY) := pow_two q11EdgeS002G027082F00LogY
  have hBridge8 : (q11EdgeS002G027082F00LogY ^ 2) = N3.frac (43066988148840592225) (79208727616127172735841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G027082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G027082F00LogH5_exact : hsum (q11EdgeS002G027082F00LogY ^ 2) 5 1 = q11EdgeS002G027082F00LogH5 := by
  have hBridge1 : q11EdgeS002G027082F00LogY = N3.frac (6562544335) (281440451279) := rfl
  have hInt2 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6562544335 : Int) * (6562544335 : Int) * (79208727616127172735841 : Int) = (43066988148840592225 : Int) * 281440451279 * 281440451279 := rfl
  have hBridge6 : (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogY) = N3.frac (43066988148840592225) (79208727616127172735841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F00LogY ^ 2) = (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogY) := pow_two q11EdgeS002G027082F00LogY
  have hBridge8 : (q11EdgeS002G027082F00LogY ^ 2) = N3.frac (43066988148840592225) (79208727616127172735841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43066988148840592225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 79208727616127172735841 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G027082F00LogY ^ 2) * q11EdgeS002G027082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082F00LogY ^ 2) * q11EdgeS002G027082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082F00LogY ^ 2) * q11EdgeS002G027082F00LogH6)) = q11EdgeS002G027082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F00LogY ^ 2) 5 0 q11EdgeS002G027082F00LogH6 q11EdgeS002G027082F00LogH5 q11EdgeS002G027082F00LogH6_exact hBridge32
theorem q11EdgeS002G027082F00LogH4_exact : hsum (q11EdgeS002G027082F00LogY ^ 2) 4 2 = q11EdgeS002G027082F00LogH4 := by
  have hBridge1 : q11EdgeS002G027082F00LogY = N3.frac (6562544335) (281440451279) := rfl
  have hInt2 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6562544335 : Int) * (6562544335 : Int) * (79208727616127172735841 : Int) = (43066988148840592225 : Int) * 281440451279 * 281440451279 := rfl
  have hBridge6 : (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogY) = N3.frac (43066988148840592225) (79208727616127172735841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F00LogY ^ 2) = (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogY) := pow_two q11EdgeS002G027082F00LogY
  have hBridge8 : (q11EdgeS002G027082F00LogY ^ 2) = N3.frac (43066988148840592225) (79208727616127172735841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F00LogH4 = N3.frac (871683606670738465424276) (7841664033996590100848259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (871296003777398900094251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43066988148840592225 : Int) * (1 : Int) * (871296003777398900094251 : Int) = (43066988148840592225 : Int) * 79208727616127172735841 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G027082F00LogY ^ 2) * q11EdgeS002G027082F00LogH5) = N3.frac (43066988148840592225) (871296003777398900094251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (871296003777398900094251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7841664033996590100848259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 871296003777398900094251 + (43066988148840592225 : Int) * 9) * (7841664033996590100848259 : Int) = (871683606670738465424276 : Int) * 9 * 871296003777398900094251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082F00LogY ^ 2) * q11EdgeS002G027082F00LogH5)) = N3.frac (871683606670738465424276) (7841664033996590100848259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7841664033996590100848259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7841664033996590100848259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (871683606670738465424276 : Int) * 7841664033996590100848259 = (871683606670738465424276 : Int) * 7841664033996590100848259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082F00LogY ^ 2) * q11EdgeS002G027082F00LogH5)) = q11EdgeS002G027082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F00LogY ^ 2) 4 1 q11EdgeS002G027082F00LogH5 q11EdgeS002G027082F00LogH4 q11EdgeS002G027082F00LogH5_exact hBridge32
theorem q11EdgeS002G027082F00LogH3_exact : hsum (q11EdgeS002G027082F00LogY ^ 2) 3 3 = q11EdgeS002G027082F00LogH3 := by
  have hBridge1 : q11EdgeS002G027082F00LogY = N3.frac (6562544335) (281440451279) := rfl
  have hInt2 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6562544335 : Int) * (6562544335 : Int) * (79208727616127172735841 : Int) = (43066988148840592225 : Int) * 281440451279 * 281440451279 := rfl
  have hBridge6 : (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogY) = N3.frac (43066988148840592225) (79208727616127172735841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F00LogY ^ 2) = (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogY) := pow_two q11EdgeS002G027082F00LogY
  have hBridge8 : (q11EdgeS002G027082F00LogY ^ 2) = N3.frac (43066988148840592225) (79208727616127172735841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F00LogH3 = N3.frac (621391016038923106263479873157418149671954729519) (4347897613682118405277487255326473326342822255733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F00LogH4 = N3.frac (871683606670738465424276) (7841664033996590100848259) := rfl
  have hInt19 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7841664033996590100848259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (621128230526016915039641036475210475191831750819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43066988148840592225 : Int) * (871683606670738465424276 : Int) * (621128230526016915039641036475210475191831750819 : Int) = (37540787558027317691262383172524925731854100 : Int) * 79208727616127172735841 * 7841664033996590100848259 := rfl
  have hBridge23 : ((q11EdgeS002G027082F00LogY ^ 2) * q11EdgeS002G027082F00LogH4) = N3.frac (37540787558027317691262383172524925731854100) (621128230526016915039641036475210475191831750819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (621128230526016915039641036475210475191831750819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4347897613682118405277487255326473326342822255733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 621128230526016915039641036475210475191831750819 + (37540787558027317691262383172524925731854100 : Int) * 7) * (4347897613682118405277487255326473326342822255733 : Int) = (621391016038923106263479873157418149671954729519 : Int) * 7 * 621128230526016915039641036475210475191831750819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082F00LogY ^ 2) * q11EdgeS002G027082F00LogH4)) = N3.frac (621391016038923106263479873157418149671954729519) (4347897613682118405277487255326473326342822255733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4347897613682118405277487255326473326342822255733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4347897613682118405277487255326473326342822255733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (621391016038923106263479873157418149671954729519 : Int) * 4347897613682118405277487255326473326342822255733 = (621391016038923106263479873157418149671954729519 : Int) * 4347897613682118405277487255326473326342822255733 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082F00LogY ^ 2) * q11EdgeS002G027082F00LogH4)) = q11EdgeS002G027082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F00LogY ^ 2) 3 2 q11EdgeS002G027082F00LogH4 q11EdgeS002G027082F00LogH3 q11EdgeS002G027082F00LogH4_exact hBridge32
theorem q11EdgeS002G027082F00LogH2_exact : hsum (q11EdgeS002G027082F00LogY ^ 2) 2 4 = q11EdgeS002G027082F00LogH2 := by
  have hBridge1 : q11EdgeS002G027082F00LogY = N3.frac (6562544335) (281440451279) := rfl
  have hInt2 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6562544335 : Int) * (6562544335 : Int) * (79208727616127172735841 : Int) = (43066988148840592225 : Int) * 281440451279 * 281440451279 := rfl
  have hBridge6 : (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogY) = N3.frac (43066988148840592225) (79208727616127172735841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F00LogY ^ 2) = (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogY) := pow_two q11EdgeS002G027082F00LogY
  have hBridge8 : (q11EdgeS002G027082F00LogY ^ 2) = N3.frac (43066988148840592225) (79208727616127172735841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F00LogH2 = N3.frac (344525244982573967187077794221980733931069074585212396994797736803775328) (1721957188924781228040866476076828544636019816018015098719313742784132265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F00LogH3 = N3.frac (621391016038923106263479873157418149671954729519) (4347897613682118405277487255326473326342822255733) := rfl
  have hInt19 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4347897613682118405277487255326473326342822255733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (344391437784956245608173295215365708927203963203603019743862748556826453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43066988148840592225 : Int) * (621391016038923106263479873157418149671954729519 : Int) * (344391437784956245608173295215365708927203963203603019743862748556826453 : Int) = (26761439523544315780899801323005000773022276321875450186997649389775 : Int) * 79208727616127172735841 * 4347897613682118405277487255326473326342822255733 := rfl
  have hBridge23 : ((q11EdgeS002G027082F00LogY ^ 2) * q11EdgeS002G027082F00LogH3) = N3.frac (26761439523544315780899801323005000773022276321875450186997649389775) (344391437784956245608173295215365708927203963203603019743862748556826453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (344391437784956245608173295215365708927203963203603019743862748556826453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1721957188924781228040866476076828544636019816018015098719313742784132265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 344391437784956245608173295215365708927203963203603019743862748556826453 + (26761439523544315780899801323005000773022276321875450186997649389775 : Int) * 5) * (1721957188924781228040866476076828544636019816018015098719313742784132265 : Int) = (344525244982573967187077794221980733931069074585212396994797736803775328 : Int) * 5 * 344391437784956245608173295215365708927203963203603019743862748556826453 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082F00LogY ^ 2) * q11EdgeS002G027082F00LogH3)) = N3.frac (344525244982573967187077794221980733931069074585212396994797736803775328) (1721957188924781228040866476076828544636019816018015098719313742784132265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1721957188924781228040866476076828544636019816018015098719313742784132265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1721957188924781228040866476076828544636019816018015098719313742784132265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (344525244982573967187077794221980733931069074585212396994797736803775328 : Int) * 1721957188924781228040866476076828544636019816018015098719313742784132265 = (344525244982573967187077794221980733931069074585212396994797736803775328 : Int) * 1721957188924781228040866476076828544636019816018015098719313742784132265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082F00LogY ^ 2) * q11EdgeS002G027082F00LogH3)) = q11EdgeS002G027082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F00LogY ^ 2) 2 3 q11EdgeS002G027082F00LogH3 q11EdgeS002G027082F00LogH2 q11EdgeS002G027082F00LogH3_exact hBridge32
theorem q11EdgeS002G027082F00LogH1_exact : hsum (q11EdgeS002G027082F00LogY ^ 2) 1 5 = q11EdgeS002G027082F00LogH1 := by
  have hBridge1 : q11EdgeS002G027082F00LogY = N3.frac (6562544335) (281440451279) := rfl
  have hInt2 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6562544335 : Int) * (6562544335 : Int) * (79208727616127172735841 : Int) = (43066988148840592225 : Int) * 281440451279 * 281440451279 := rfl
  have hBridge6 : (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogY) = N3.frac (43066988148840592225) (79208727616127172735841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F00LogY ^ 2) = (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogY) := pow_two q11EdgeS002G027082F00LogY
  have hBridge8 : (q11EdgeS002G027082F00LogY ^ 2) = N3.frac (43066988148840592225) (79208727616127172735841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F00LogH1 = N3.frac (9095903395873530463683766635381806656340921536834463699399465922936587830446994979981956058951) (27278807588835006842199123230825529835104612506375487345797914629056079777863603542484650001973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F00LogH2 = N3.frac (344525244982573967187077794221980733931069074585212396994797736803775328) (1721957188924781228040866476076828544636019816018015098719313742784132265) := rfl
  have hInt19 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1721957188924781228040866476076828544636019816018015098719313742784132265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27278807588835006842199123230825529835104612506375487345797914629056079777863603542484650001973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43066988148840592225 : Int) * (344525244982573967187077794221980733931069074585212396994797736803775328 : Int) * (27278807588835006842199123230825529835104612506375487345797914629056079777863603542484650001973 : Int) = (2967532928528182950725558439963377972717368042634584133494379917894571159127132487072724960 : Int) * 79208727616127172735841 * 1721957188924781228040866476076828544636019816018015098719313742784132265 := rfl
  have hBridge23 : ((q11EdgeS002G027082F00LogY ^ 2) * q11EdgeS002G027082F00LogH2) = N3.frac (2967532928528182950725558439963377972717368042634584133494379917894571159127132487072724960) (27278807588835006842199123230825529835104612506375487345797914629056079777863603542484650001973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27278807588835006842199123230825529835104612506375487345797914629056079777863603542484650001973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27278807588835006842199123230825529835104612506375487345797914629056079777863603542484650001973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27278807588835006842199123230825529835104612506375487345797914629056079777863603542484650001973 + (2967532928528182950725558439963377972717368042634584133494379917894571159127132487072724960 : Int) * 3) * (27278807588835006842199123230825529835104612506375487345797914629056079777863603542484650001973 : Int) = (9095903395873530463683766635381806656340921536834463699399465922936587830446994979981956058951 : Int) * 3 * 27278807588835006842199123230825529835104612506375487345797914629056079777863603542484650001973 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082F00LogY ^ 2) * q11EdgeS002G027082F00LogH2)) = N3.frac (9095903395873530463683766635381806656340921536834463699399465922936587830446994979981956058951) (27278807588835006842199123230825529835104612506375487345797914629056079777863603542484650001973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27278807588835006842199123230825529835104612506375487345797914629056079777863603542484650001973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27278807588835006842199123230825529835104612506375487345797914629056079777863603542484650001973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9095903395873530463683766635381806656340921536834463699399465922936587830446994979981956058951 : Int) * 27278807588835006842199123230825529835104612506375487345797914629056079777863603542484650001973 = (9095903395873530463683766635381806656340921536834463699399465922936587830446994979981956058951 : Int) * 27278807588835006842199123230825529835104612506375487345797914629056079777863603542484650001973 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082F00LogY ^ 2) * q11EdgeS002G027082F00LogH2)) = q11EdgeS002G027082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F00LogY ^ 2) 1 4 q11EdgeS002G027082F00LogH2 q11EdgeS002G027082F00LogH1 q11EdgeS002G027082F00LogH2_exact hBridge32
theorem q11EdgeS002G027082F00LogH0_exact : hsum (q11EdgeS002G027082F00LogY ^ 2) 0 6 = q11EdgeS002G027082F00LogH0 := by
  have hBridge1 : q11EdgeS002G027082F00LogY = N3.frac (6562544335) (281440451279) := rfl
  have hInt2 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6562544335 : Int) * (6562544335 : Int) * (79208727616127172735841 : Int) = (43066988148840592225 : Int) * 281440451279 * 281440451279 := rfl
  have hBridge6 : (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogY) = N3.frac (43066988148840592225) (79208727616127172735841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F00LogY ^ 2) = (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogY) := pow_two q11EdgeS002G027082F00LogY
  have hBridge8 : (q11EdgeS002G027082F00LogY ^ 2) = N3.frac (43066988148840592225) (79208727616127172735841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082F00LogH0 = N3.frac (2161111373160527984555059334999450763521654106790257684986608947949227898569726972444887997641109458171082446310070268) (2160719639996774900320799026890553704197838228456801663767435776814309498732053577733644595880009971801866252457814293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082F00LogH1 = N3.frac (9095903395873530463683766635381806656340921536834463699399465922936587830446994979981956058951) (27278807588835006842199123230825529835104612506375487345797914629056079777863603542484650001973) := rfl
  have hInt19 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27278807588835006842199123230825529835104612506375487345797914629056079777863603542484650001973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2160719639996774900320799026890553704197838228456801663767435776814309498732053577733644595880009971801866252457814293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43066988148840592225 : Int) * (9095903395873530463683766635381806656340921536834463699399465922936587830446994979981956058951 : Int) * (2160719639996774900320799026890553704197838228456801663767435776814309498732053577733644595880009971801866252457814293 : Int) = (391733163753084234260308108897059323815878333456021219173171134918399837673394711243401761099486369216193852255975 : Int) * 79208727616127172735841 * 27278807588835006842199123230825529835104612506375487345797914629056079777863603542484650001973 := rfl
  have hBridge23 : ((q11EdgeS002G027082F00LogY ^ 2) * q11EdgeS002G027082F00LogH1) = N3.frac (391733163753084234260308108897059323815878333456021219173171134918399837673394711243401761099486369216193852255975) (2160719639996774900320799026890553704197838228456801663767435776814309498732053577733644595880009971801866252457814293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2160719639996774900320799026890553704197838228456801663767435776814309498732053577733644595880009971801866252457814293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2160719639996774900320799026890553704197838228456801663767435776814309498732053577733644595880009971801866252457814293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2160719639996774900320799026890553704197838228456801663767435776814309498732053577733644595880009971801866252457814293 + (391733163753084234260308108897059323815878333456021219173171134918399837673394711243401761099486369216193852255975 : Int) * 1) * (2160719639996774900320799026890553704197838228456801663767435776814309498732053577733644595880009971801866252457814293 : Int) = (2161111373160527984555059334999450763521654106790257684986608947949227898569726972444887997641109458171082446310070268 : Int) * 1 * 2160719639996774900320799026890553704197838228456801663767435776814309498732053577733644595880009971801866252457814293 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082F00LogY ^ 2) * q11EdgeS002G027082F00LogH1)) = N3.frac (2161111373160527984555059334999450763521654106790257684986608947949227898569726972444887997641109458171082446310070268) (2160719639996774900320799026890553704197838228456801663767435776814309498732053577733644595880009971801866252457814293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2160719639996774900320799026890553704197838228456801663767435776814309498732053577733644595880009971801866252457814293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2160719639996774900320799026890553704197838228456801663767435776814309498732053577733644595880009971801866252457814293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2161111373160527984555059334999450763521654106790257684986608947949227898569726972444887997641109458171082446310070268 : Int) * 2160719639996774900320799026890553704197838228456801663767435776814309498732053577733644595880009971801866252457814293 = (2161111373160527984555059334999450763521654106790257684986608947949227898569726972444887997641109458171082446310070268 : Int) * 2160719639996774900320799026890553704197838228456801663767435776814309498732053577733644595880009971801866252457814293 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082F00LogY ^ 2) * q11EdgeS002G027082F00LogH1)) = q11EdgeS002G027082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082F00LogY ^ 2) 0 5 q11EdgeS002G027082F00LogH1 q11EdgeS002G027082F00LogH0 q11EdgeS002G027082F00LogH1_exact hBridge32
theorem q11EdgeS002G027082F00LogP0_exact : (q11EdgeS002G027082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G027082F00LogP0 := by
  have hBridge1 : q11EdgeS002G027082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G027082F00LogP1_exact : (q11EdgeS002G027082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G027082F00LogP1 := by
  have hBridge1 : q11EdgeS002G027082F00LogP1 = N3.frac (43066988148840592225) (79208727616127172735841) := rfl
  have hBridge2 : q11EdgeS002G027082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082F00LogY = N3.frac (6562544335) (281440451279) := rfl
  have hInt4 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6562544335 : Int) * (6562544335 : Int) * (79208727616127172735841 : Int) = (43066988148840592225 : Int) * 281440451279 * 281440451279 := rfl
  have hBridge8 : (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogY) = N3.frac (43066988148840592225) (79208727616127172735841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F00LogY ^ 2) = (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogY) := pow_two q11EdgeS002G027082F00LogY
  have hBridge10 : (q11EdgeS002G027082F00LogY ^ 2) = N3.frac (43066988148840592225) (79208727616127172735841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (43066988148840592225 : Int) * (79208727616127172735841 : Int) = (43066988148840592225 : Int) * 1 * 79208727616127172735841 := rfl
  have hBridge15 : (q11EdgeS002G027082F00LogP0 * (q11EdgeS002G027082F00LogY ^ 2)) = N3.frac (43066988148840592225) (79208727616127172735841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43066988148840592225 : Int) * 79208727616127172735841 = (43066988148840592225 : Int) * 79208727616127172735841 := rfl
  have hBridge19 : (q11EdgeS002G027082F00LogP0 * (q11EdgeS002G027082F00LogY ^ 2)) = q11EdgeS002G027082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F00LogY ^ 2) 0 q11EdgeS002G027082F00LogP0 q11EdgeS002G027082F00LogP1 q11EdgeS002G027082F00LogP0_exact hBridge19
theorem q11EdgeS002G027082F00LogP2_exact : (q11EdgeS002G027082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G027082F00LogP2 := by
  have hBridge1 : q11EdgeS002G027082F00LogP2 = N3.frac (1854765468212376020687458493888730450625) (6274022530565827424642838752274853284765977281) := rfl
  have hBridge2 : q11EdgeS002G027082F00LogP1 = N3.frac (43066988148840592225) (79208727616127172735841) := rfl
  have hBridge3 : q11EdgeS002G027082F00LogY = N3.frac (6562544335) (281440451279) := rfl
  have hInt4 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6562544335 : Int) * (6562544335 : Int) * (79208727616127172735841 : Int) = (43066988148840592225 : Int) * 281440451279 * 281440451279 := rfl
  have hBridge8 : (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogY) = N3.frac (43066988148840592225) (79208727616127172735841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F00LogY ^ 2) = (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogY) := pow_two q11EdgeS002G027082F00LogY
  have hBridge10 : (q11EdgeS002G027082F00LogY ^ 2) = N3.frac (43066988148840592225) (79208727616127172735841) := hBridge9.trans hBridge8
  have hInt11 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6274022530565827424642838752274853284765977281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43066988148840592225 : Int) * (43066988148840592225 : Int) * (6274022530565827424642838752274853284765977281 : Int) = (1854765468212376020687458493888730450625 : Int) * 79208727616127172735841 * 79208727616127172735841 := rfl
  have hBridge15 : (q11EdgeS002G027082F00LogP1 * (q11EdgeS002G027082F00LogY ^ 2)) = N3.frac (1854765468212376020687458493888730450625) (6274022530565827424642838752274853284765977281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6274022530565827424642838752274853284765977281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6274022530565827424642838752274853284765977281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1854765468212376020687458493888730450625 : Int) * 6274022530565827424642838752274853284765977281 = (1854765468212376020687458493888730450625 : Int) * 6274022530565827424642838752274853284765977281 := rfl
  have hBridge19 : (q11EdgeS002G027082F00LogP1 * (q11EdgeS002G027082F00LogY ^ 2)) = q11EdgeS002G027082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F00LogY ^ 2) 1 q11EdgeS002G027082F00LogP1 q11EdgeS002G027082F00LogP2 q11EdgeS002G027082F00LogP1_exact hBridge19
theorem q11EdgeS002G027082F00LogP3_exact : (q11EdgeS002G027082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G027082F00LogP3 := by
  have hBridge1 : q11EdgeS002G027082F00LogP3 = N3.frac (79879162438381170261643985700314201512806651024416121390625) (496957341681033543446137511133283851265806584709383866874260820428321) := rfl
  have hBridge2 : q11EdgeS002G027082F00LogP2 = N3.frac (1854765468212376020687458493888730450625) (6274022530565827424642838752274853284765977281) := rfl
  have hBridge3 : q11EdgeS002G027082F00LogY = N3.frac (6562544335) (281440451279) := rfl
  have hInt4 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6562544335 : Int) * (6562544335 : Int) * (79208727616127172735841 : Int) = (43066988148840592225 : Int) * 281440451279 * 281440451279 := rfl
  have hBridge8 : (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogY) = N3.frac (43066988148840592225) (79208727616127172735841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F00LogY ^ 2) = (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogY) := pow_two q11EdgeS002G027082F00LogY
  have hBridge10 : (q11EdgeS002G027082F00LogY ^ 2) = N3.frac (43066988148840592225) (79208727616127172735841) := hBridge9.trans hBridge8
  have hInt11 : (6274022530565827424642838752274853284765977281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (496957341681033543446137511133283851265806584709383866874260820428321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1854765468212376020687458493888730450625 : Int) * (43066988148840592225 : Int) * (496957341681033543446137511133283851265806584709383866874260820428321 : Int) = (79879162438381170261643985700314201512806651024416121390625 : Int) * 6274022530565827424642838752274853284765977281 * 79208727616127172735841 := rfl
  have hBridge15 : (q11EdgeS002G027082F00LogP2 * (q11EdgeS002G027082F00LogY ^ 2)) = N3.frac (79879162438381170261643985700314201512806651024416121390625) (496957341681033543446137511133283851265806584709383866874260820428321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (496957341681033543446137511133283851265806584709383866874260820428321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (496957341681033543446137511133283851265806584709383866874260820428321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79879162438381170261643985700314201512806651024416121390625 : Int) * 496957341681033543446137511133283851265806584709383866874260820428321 = (79879162438381170261643985700314201512806651024416121390625 : Int) * 496957341681033543446137511133283851265806584709383866874260820428321 := rfl
  have hBridge19 : (q11EdgeS002G027082F00LogP2 * (q11EdgeS002G027082F00LogY ^ 2)) = q11EdgeS002G027082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F00LogY ^ 2) 2 q11EdgeS002G027082F00LogP2 q11EdgeS002G027082F00LogP3 q11EdgeS002G027082F00LogP2_exact hBridge19
theorem q11EdgeS002G027082F00LogP4_exact : (q11EdgeS002G027082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G027082F00LogP4 := by
  have hBridge1 : q11EdgeS002G027082F00LogP4 = N3.frac (3440154942073074442849806844459252346525823007732849667329588630118115562890625) (39363358714047628920922255744336983889039844886544714784701175510903434022891202803008152961) := rfl
  have hBridge2 : q11EdgeS002G027082F00LogP3 = N3.frac (79879162438381170261643985700314201512806651024416121390625) (496957341681033543446137511133283851265806584709383866874260820428321) := rfl
  have hBridge3 : q11EdgeS002G027082F00LogY = N3.frac (6562544335) (281440451279) := rfl
  have hInt4 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6562544335 : Int) * (6562544335 : Int) * (79208727616127172735841 : Int) = (43066988148840592225 : Int) * 281440451279 * 281440451279 := rfl
  have hBridge8 : (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogY) = N3.frac (43066988148840592225) (79208727616127172735841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F00LogY ^ 2) = (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogY) := pow_two q11EdgeS002G027082F00LogY
  have hBridge10 : (q11EdgeS002G027082F00LogY ^ 2) = N3.frac (43066988148840592225) (79208727616127172735841) := hBridge9.trans hBridge8
  have hInt11 : (496957341681033543446137511133283851265806584709383866874260820428321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39363358714047628920922255744336983889039844886544714784701175510903434022891202803008152961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79879162438381170261643985700314201512806651024416121390625 : Int) * (43066988148840592225 : Int) * (39363358714047628920922255744336983889039844886544714784701175510903434022891202803008152961 : Int) = (3440154942073074442849806844459252346525823007732849667329588630118115562890625 : Int) * 496957341681033543446137511133283851265806584709383866874260820428321 * 79208727616127172735841 := rfl
  have hBridge15 : (q11EdgeS002G027082F00LogP3 * (q11EdgeS002G027082F00LogY ^ 2)) = N3.frac (3440154942073074442849806844459252346525823007732849667329588630118115562890625) (39363358714047628920922255744336983889039844886544714784701175510903434022891202803008152961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39363358714047628920922255744336983889039844886544714784701175510903434022891202803008152961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39363358714047628920922255744336983889039844886544714784701175510903434022891202803008152961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3440154942073074442849806844459252346525823007732849667329588630118115562890625 : Int) * 39363358714047628920922255744336983889039844886544714784701175510903434022891202803008152961 = (3440154942073074442849806844459252346525823007732849667329588630118115562890625 : Int) * 39363358714047628920922255744336983889039844886544714784701175510903434022891202803008152961 := rfl
  have hBridge19 : (q11EdgeS002G027082F00LogP3 * (q11EdgeS002G027082F00LogY ^ 2)) = q11EdgeS002G027082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F00LogY ^ 2) 3 q11EdgeS002G027082F00LogP3 q11EdgeS002G027082F00LogP4 q11EdgeS002G027082F00LogP3_exact hBridge19
theorem q11EdgeS002G027082F00LogP5_exact : (q11EdgeS002G027082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G027082F00LogP5 := by
  have hBridge1 : q11EdgeS002G027082F00LogP5 = N3.frac (148157112120436491077236286472921654752973040301778961555175484650463527502030584269129857900390625) (3117921558436904618067531063334132329289809853473018273834683660626709233379586692256341408196262585572678574975201) := rfl
  have hBridge2 : q11EdgeS002G027082F00LogP4 = N3.frac (3440154942073074442849806844459252346525823007732849667329588630118115562890625) (39363358714047628920922255744336983889039844886544714784701175510903434022891202803008152961) := rfl
  have hBridge3 : q11EdgeS002G027082F00LogY = N3.frac (6562544335) (281440451279) := rfl
  have hInt4 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6562544335 : Int) * (6562544335 : Int) * (79208727616127172735841 : Int) = (43066988148840592225 : Int) * 281440451279 * 281440451279 := rfl
  have hBridge8 : (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogY) = N3.frac (43066988148840592225) (79208727616127172735841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F00LogY ^ 2) = (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogY) := pow_two q11EdgeS002G027082F00LogY
  have hBridge10 : (q11EdgeS002G027082F00LogY ^ 2) = N3.frac (43066988148840592225) (79208727616127172735841) := hBridge9.trans hBridge8
  have hInt11 : (39363358714047628920922255744336983889039844886544714784701175510903434022891202803008152961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3117921558436904618067531063334132329289809853473018273834683660626709233379586692256341408196262585572678574975201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3440154942073074442849806844459252346525823007732849667329588630118115562890625 : Int) * (43066988148840592225 : Int) * (3117921558436904618067531063334132329289809853473018273834683660626709233379586692256341408196262585572678574975201 : Int) = (148157112120436491077236286472921654752973040301778961555175484650463527502030584269129857900390625 : Int) * 39363358714047628920922255744336983889039844886544714784701175510903434022891202803008152961 * 79208727616127172735841 := rfl
  have hBridge15 : (q11EdgeS002G027082F00LogP4 * (q11EdgeS002G027082F00LogY ^ 2)) = N3.frac (148157112120436491077236286472921654752973040301778961555175484650463527502030584269129857900390625) (3117921558436904618067531063334132329289809853473018273834683660626709233379586692256341408196262585572678574975201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3117921558436904618067531063334132329289809853473018273834683660626709233379586692256341408196262585572678574975201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3117921558436904618067531063334132329289809853473018273834683660626709233379586692256341408196262585572678574975201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (148157112120436491077236286472921654752973040301778961555175484650463527502030584269129857900390625 : Int) * 3117921558436904618067531063334132329289809853473018273834683660626709233379586692256341408196262585572678574975201 = (148157112120436491077236286472921654752973040301778961555175484650463527502030584269129857900390625 : Int) * 3117921558436904618067531063334132329289809853473018273834683660626709233379586692256341408196262585572678574975201 := rfl
  have hBridge19 : (q11EdgeS002G027082F00LogP4 * (q11EdgeS002G027082F00LogY ^ 2)) = q11EdgeS002G027082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F00LogY ^ 2) 4 q11EdgeS002G027082F00LogP4 q11EdgeS002G027082F00LogP5 q11EdgeS002G027082F00LogP4_exact hBridge19
theorem q11EdgeS002G027082F00LogP6_exact : (q11EdgeS002G027082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G027082F00LogP6 := by
  have hBridge1 : q11EdgeS002G027082F00LogP6 = N3.frac (6380680591857285226336935080130656325075848410459724313924777294253523082544009702516411413317885077511735683837890625) (246966599450679519229407635805111347590232620859608887073190800957466139548472536827436660848615707675999841870808235873972937549898879041) := rfl
  have hBridge2 : q11EdgeS002G027082F00LogP5 = N3.frac (148157112120436491077236286472921654752973040301778961555175484650463527502030584269129857900390625) (3117921558436904618067531063334132329289809853473018273834683660626709233379586692256341408196262585572678574975201) := rfl
  have hBridge3 : q11EdgeS002G027082F00LogY = N3.frac (6562544335) (281440451279) := rfl
  have hInt4 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6562544335 : Int) * (6562544335 : Int) * (79208727616127172735841 : Int) = (43066988148840592225 : Int) * 281440451279 * 281440451279 := rfl
  have hBridge8 : (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogY) = N3.frac (43066988148840592225) (79208727616127172735841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F00LogY ^ 2) = (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogY) := pow_two q11EdgeS002G027082F00LogY
  have hBridge10 : (q11EdgeS002G027082F00LogY ^ 2) = N3.frac (43066988148840592225) (79208727616127172735841) := hBridge9.trans hBridge8
  have hInt11 : (3117921558436904618067531063334132329289809853473018273834683660626709233379586692256341408196262585572678574975201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (246966599450679519229407635805111347590232620859608887073190800957466139548472536827436660848615707675999841870808235873972937549898879041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148157112120436491077236286472921654752973040301778961555175484650463527502030584269129857900390625 : Int) * (43066988148840592225 : Int) * (246966599450679519229407635805111347590232620859608887073190800957466139548472536827436660848615707675999841870808235873972937549898879041 : Int) = (6380680591857285226336935080130656325075848410459724313924777294253523082544009702516411413317885077511735683837890625 : Int) * 3117921558436904618067531063334132329289809853473018273834683660626709233379586692256341408196262585572678574975201 * 79208727616127172735841 := rfl
  have hBridge15 : (q11EdgeS002G027082F00LogP5 * (q11EdgeS002G027082F00LogY ^ 2)) = N3.frac (6380680591857285226336935080130656325075848410459724313924777294253523082544009702516411413317885077511735683837890625) (246966599450679519229407635805111347590232620859608887073190800957466139548472536827436660848615707675999841870808235873972937549898879041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (246966599450679519229407635805111347590232620859608887073190800957466139548472536827436660848615707675999841870808235873972937549898879041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (246966599450679519229407635805111347590232620859608887073190800957466139548472536827436660848615707675999841870808235873972937549898879041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6380680591857285226336935080130656325075848410459724313924777294253523082544009702516411413317885077511735683837890625 : Int) * 246966599450679519229407635805111347590232620859608887073190800957466139548472536827436660848615707675999841870808235873972937549898879041 = (6380680591857285226336935080130656325075848410459724313924777294253523082544009702516411413317885077511735683837890625 : Int) * 246966599450679519229407635805111347590232620859608887073190800957466139548472536827436660848615707675999841870808235873972937549898879041 := rfl
  have hBridge19 : (q11EdgeS002G027082F00LogP5 * (q11EdgeS002G027082F00LogY ^ 2)) = q11EdgeS002G027082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F00LogY ^ 2) 5 q11EdgeS002G027082F00LogP5 q11EdgeS002G027082F00LogP6 q11EdgeS002G027082F00LogP5_exact hBridge19
def q11EdgeS002G027082F00LogPositive : QI := ⟨((2337655617699 : Rat) / 1099511627776), ((2337655617701 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G027082F00LogPositive_exact : logPos q11EdgeS002G027082F00LogArgument q11EdgeS002G027082F00LogK = q11EdgeS002G027082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G027082F00LogArgument q11EdgeS002G027082F00LogK q11EdgeS002G027082F00LogDown q11EdgeS002G027082F00LogUp q11EdgeS002G027082F00LogY q11EdgeS002G027082F00LogH0 q11EdgeS002G027082F00LogP6 q11EdgeS002G027082F00LogPositive
    q11EdgeS002G027082F00LogDown_exact q11EdgeS002G027082F00LogUp_exact q11EdgeS002G027082F00LogY_exact q11EdgeS002G027082F00LogH0_exact q11EdgeS002G027082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F00LogDown = N3.frac (144001497807) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G027082F00LogUp = N3.frac (1152011982457) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G027082F00LogY = N3.frac (6562544335) (281440451279) := rfl
  have hBridge7 : q11EdgeS002G027082F00LogH0 = N3.frac (2161111373160527984555059334999450763521654106790257684986608947949227898569726972444887997641109458171082446310070268) (2160719639996774900320799026890553704197838228456801663767435776814309498732053577733644595880009971801866252457814293) := rfl
  have hBridge8 : q11EdgeS002G027082F00LogP6 = N3.frac (6380680591857285226336935080130656325075848410459724313924777294253523082544009702516411413317885077511735683837890625) (246966599450679519229407635805111347590232620859608887073190800957466139548472536827436660848615707675999841870808235873972937549898879041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (144001497807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144001497806 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G027082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (281440451279 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281440451278 rfl
  have hInt15 : (0 : Int) * 281440451279 ≤ (6562544335 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6562544335 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G027082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2160719639996774900320799026890553704197838228456801663767435776814309498732053577733644595880009971801866252457814293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (608113910568090746050865919997941490651624667713120160007705148331269190307925437219763441125869590598937302866127797531896330747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6562544335 : Int) * (2161111373160527984555059334999450763521654106790257684986608947949227898569726972444887997641109458171082446310070268 : Int) * (608113910568090746050865919997941490651624667713120160007705148331269190307925437219763441125869590598937302866127797531896330747 : Int) = (14182389199238693970650772134489512836260455808345890603799085102224515413382716345514900828629156237835556568850093290715331780 : Int) * 281440451279 * 2160719639996774900320799026890553704197838228456801663767435776814309498732053577733644595880009971801866252457814293 := rfl
  have hBridge21 : (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogH0) = N3.frac (14182389199238693970650772134489512836260455808345890603799085102224515413382716345514900828629156237835556568850093290715331780) (608113910568090746050865919997941490651624667713120160007705148331269190307925437219763441125869590598937302866127797531896330747) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (608113910568090746050865919997941490651624667713120160007705148331269190307925437219763441125869590598937302866127797531896330747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (608113910568090746050865919997941490651624667713120160007705148331269190307925437219763441125869590598937302866127797531896330747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (14182389199238693970650772134489512836260455808345890603799085102224515413382716345514900828629156237835556568850093290715331780 : Int) * (608113910568090746050865919997941490651624667713120160007705148331269190307925437219763441125869590598937302866127797531896330747 : Int) = (28364778398477387941301544268979025672520911616691781207598170204449030826765432691029801657258312475671113137700186581430663560 : Int) * 1 * 608113910568090746050865919997941490651624667713120160007705148331269190307925437219763441125869590598937302866127797531896330747 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogH0)) = N3.frac (28364778398477387941301544268979025672520911616691781207598170204449030826765432691029801657258312475671113137700186581430663560) (608113910568090746050865919997941490651624667713120160007705148331269190307925437219763441125869590598937302866127797531896330747) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (246966599450679519229407635805111347590232620859608887073190800957466139548472536827436660848615707675999841870808235873972937549898879041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (69506391200239277395127243348839016160638897987315234081317768523940735598884100059851720778023275870781339813652909520840820514676825098115274743439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6562544335 : Int) * (6380680591857285226336935080130656325075848410459724313924777294253523082544009702516411413317885077511735683837890625 : Int) * (69506391200239277395127243348839016160638897987315234081317768523940735598884100059851720778023275870781339813652909520840820514676825098115274743439 : Int) = (41873499271537474290576646111374209725958427431381218542008808848540085959140928261434110964998630269605676907987700179443359375 : Int) * 281440451279 * 246966599450679519229407635805111347590232620859608887073190800957466139548472536827436660848615707675999841870808235873972937549898879041 := rfl
  have hBridge31 : (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogP6) = N3.frac (41873499271537474290576646111374209725958427431381218542008808848540085959140928261434110964998630269605676907987700179443359375) (69506391200239277395127243348839016160638897987315234081317768523940735598884100059851720778023275870781339813652909520840820514676825098115274743439) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (281440451279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (6562544335 : Int) * (6562544335 : Int) * (79208727616127172735841 : Int) = (43066988148840592225 : Int) * 281440451279 * 281440451279 := rfl
  have hBridge36 : (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogY) = N3.frac (43066988148840592225) (79208727616127172735841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G027082F00LogY ^ 2) = (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogY) := pow_two q11EdgeS002G027082F00LogY
  have hBridge38 : (q11EdgeS002G027082F00LogY ^ 2) = N3.frac (43066988148840592225) (79208727616127172735841) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 79208727616127172735841 - (43066988148840592225 : Int) * 1) * (79208727616127172735841 : Int) = (79165660627978332143616 : Int) * 1 * 79208727616127172735841 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G027082F00LogY ^ 2)) = N3.frac (79165660627978332143616) (79208727616127172735841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (69506391200239277395127243348839016160638897987315234081317768523940735598884100059851720778023275870781339813652909520840820514676825098115274743439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (79208727616127172735841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (69468599519749261418312959073520237993670414994538333576159832653018867510738979254828681589468098121575758722356874871379043804473784083350934257664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (79165660627978332143616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (41873499271537474290576646111374209725958427431381218542008808848540085959140928261434110964998630269605676907987700179443359375 : Int) * 79208727616127172735841 * (69468599519749261418312959073520237993670414994538333576159832653018867510738979254828681589468098121575758722356874871379043804473784083350934257664 : Int) = (41873499271537474290576646111374209725958427431381218542008808848540085959140928261434110964998630269605676907987700179443359375 : Int) * 69506391200239277395127243348839016160638897987315234081317768523940735598884100059851720778023275870781339813652909520840820514676825098115274743439 * (79165660627978332143616 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogP6) / ((1 : Rat) - (q11EdgeS002G027082F00LogY ^ 2))) = N3.frac (41873499271537474290576646111374209725958427431381218542008808848540085959140928261434110964998630269605676907987700179443359375) (69468599519749261418312959073520237993670414994538333576159832653018867510738979254828681589468098121575758722356874871379043804473784083350934257664) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (69468599519749261418312959073520237993670414994538333576159832653018867510738979254828681589468098121575758722356874871379043804473784083350934257664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (34734299759874630709156479536760118996835207497269166788079916326509433755369489627414340794734049060787879361178437435689521902236892041675467128832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (41873499271537474290576646111374209725958427431381218542008808848540085959140928261434110964998630269605676907987700179443359375 : Int) * (34734299759874630709156479536760118996835207497269166788079916326509433755369489627414340794734049060787879361178437435689521902236892041675467128832 : Int) = (41873499271537474290576646111374209725958427431381218542008808848540085959140928261434110964998630269605676907987700179443359375 : Int) * 1 * 69468599519749261418312959073520237993670414994538333576159832653018867510738979254828681589468098121575758722356874871379043804473784083350934257664 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogP6) / ((1 : Rat) - (q11EdgeS002G027082F00LogY ^ 2)))) = N3.frac (41873499271537474290576646111374209725958427431381218542008808848540085959140928261434110964998630269605676907987700179443359375) (34734299759874630709156479536760118996835207497269166788079916326509433755369489627414340794734049060787879361178437435689521902236892041675467128832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G027082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G027082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G027082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G027082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1152011982457 : Int) * 137438953472 - (144001497807 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS002G027082F00LogUp - q11EdgeS002G027082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1152011982456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (144001497807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1152011982456 : Int) = (1 : Int) * 1099511627776 * (144001497807 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G027082F00LogUp - q11EdgeS002G027082F00LogDown) / q11EdgeS002G027082F00LogDown) = N3.frac (1) (1152011982456) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (608113910568090746050865919997941490651624667713120160007705148331269190307925437219763441125869590598937302866127797531896330747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (34734299759874630709156479536760118996835207497269166788079916326509433755369489627414340794734049060787879361178437435689521902236892041675467128832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (891513693836782188201682974776843054252103659096575280894051185713742133054483567103634747064840592560222236936913227516031062157413562403003656306688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((28364778398477387941301544268979025672520911616691781207598170204449030826765432691029801657258312475671113137700186581430663560 : Int) * 34734299759874630709156479536760118996835207497269166788079916326509433755369489627414340794734049060787879361178437435689521902236892041675467128832 - (41873499271537474290576646111374209725958427431381218542008808848540085959140928261434110964998630269605676907987700179443359375 : Int) * 608113910568090746050865919997941490651624667713120160007705148331269190307925437219763441125869590598937302866127797531896330747) * (891513693836782188201682974776843054252103659096575280894051185713742133054483567103634747064840592560222236936913227516031062157413562403003656306688 : Int) = (41583637416327252623893310641736618144275797536578875636096650781609251741007909348106725120638691841171049872199334529456681975008128142444807439615 : Int) * 608113910568090746050865919997941490651624667713120160007705148331269190307925437219763441125869590598937302866127797531896330747 * 34734299759874630709156479536760118996835207497269166788079916326509433755369489627414340794734049060787879361178437435689521902236892041675467128832 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogP6) / ((1 : Rat) - (q11EdgeS002G027082F00LogY ^ 2))))) = N3.frac (41583637416327252623893310641736618144275797536578875636096650781609251741007909348106725120638691841171049872199334529456681975008128142444807439615) (891513693836782188201682974776843054252103659096575280894051185713742133054483567103634747064840592560222236936913227516031062157413562403003656306688) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G027082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (891513693836782188201682974776843054252103659096575280894051185713742133054483567103634747064840592560222236936913227516031062157413562403003656306688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (425106856268302053547708022488042380453159169719970360228562920433875147368661674072091458828373237876998060673195470579162150458056241227628544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((41583637416327252623893310641736618144275797536578875636096650781609251741007909348106725120638691841171049872199334529456681975008128142444807439615 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 891513693836782188201682974776843054252103659096575280894051185713742133054483567103634747064840592560222236936913227516031062157413562403003656306688) * (425106856268302053547708022488042380453159169719970360228562920433875147368661674072091458828373237876998060673195470579162150458056241227628544000000000000000000000 : Int) = (903813480070577072209052854112698266769053912290058559995805846346272817039518035925488212612925155802171809901850159266249646676296378634062348087392505723005393419 : Int) * 891513693836782188201682974776843054252103659096575280894051185713742133054483567103634747064840592560222236936913227516031062157413562403003656306688 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogP6) / ((1 : Rat) - (q11EdgeS002G027082F00LogY ^ 2))))) + ((q11EdgeS002G027082F00LogK : Rat) * L2.lo)) = N3.frac (903813480070577072209052854112698266769053912290058559995805846346272817039518035925488212612925155802171809901850159266249646676296378634062348087392505723005393419) (425106856268302053547708022488042380453159169719970360228562920433875147368661674072091458828373237876998060673195470579162150458056241227628544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (608113910568090746050865919997941490651624667713120160007705148331269190307925437219763441125869590598937302866127797531896330747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34734299759874630709156479536760118996835207497269166788079916326509433755369489627414340794734049060787879361178437435689521902236892041675467128832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2674541081510346564605048924330529162756310977289725842682153557141226399163450701310904241194521777680666710810739682548093186472240687209010968920064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((28364778398477387941301544268979025672520911616691781207598170204449030826765432691029801657258312475671113137700186581430663560 : Int) * 34734299759874630709156479536760118996835207497269166788079916326509433755369489627414340794734049060787879361178437435689521902236892041675467128832 + (41873499271537474290576646111374209725958427431381218542008808848540085959140928261434110964998630269605676907987700179443359375 : Int) * 608113910568090746050865919997941490651624667713120160007705148331269190307925437219763441125869590598937302866127797531896330747) * (2674541081510346564605048924330529162756310977289725842682153557141226399163450701310904241194521777680666710810739682548093186472240687209010968920064 : Int) = (124750912248981757878128450813026625473576196110888255206087550169260462878493084606995348599623778475774002705207792649889320168854490254968699662595 : Int) * 608113910568090746050865919997941490651624667713120160007705148331269190307925437219763441125869590598937302866127797531896330747 * 34734299759874630709156479536760118996835207497269166788079916326509433755369489627414340794734049060787879361178437435689521902236892041675467128832 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogP6) / ((1 : Rat) - (q11EdgeS002G027082F00LogY ^ 2))))) = N3.frac (124750912248981757878128450813026625473576196110888255206087550169260462878493084606995348599623778475774002705207792649889320168854490254968699662595) (2674541081510346564605048924330529162756310977289725842682153557141226399163450701310904241194521777680666710810739682548093186472240687209010968920064) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2674541081510346564605048924330529162756310977289725842682153557141226399163450701310904241194521777680666710810739682548093186472240687209010968920064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1152011982456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (297171231278927396067227658258947684750701219698858426964683728571247377684827855701211582354946864186740745645637742505343687385804520801001218768896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((124750912248981757878128450813026625473576196110888255206087550169260462878493084606995348599623778475774002705207792649889320168854490254968699662595 : Int) * 1152011982456 + (1 : Int) * 2674541081510346564605048924330529162756310977289725842682153557141226399163450701310904241194521777680666710810739682548093186472240687209010968920064) * (297171231278927396067227658258947684750701219698858426964683728571247377684827855701211582354946864186740745645637742505343687385804520801001218768896 : Int) = (13861212472367042663805148217294189030779785848337728867549946877804385329224528427596514281189346758492620676991813481411353199656030201902276678571 : Int) * 2674541081510346564605048924330529162756310977289725842682153557141226399163450701310904241194521777680666710810739682548093186472240687209010968920064 * 1152011982456 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogP6) / ((1 : Rat) - (q11EdgeS002G027082F00LogY ^ 2))))) + ((q11EdgeS002G027082F00LogUp - q11EdgeS002G027082F00LogDown) / q11EdgeS002G027082F00LogDown)) = N3.frac (13861212472367042663805148217294189030779785848337728867549946877804385329224528427596514281189346758492620676991813481411353199656030201902276678571) (297171231278927396067227658258947684750701219698858426964683728571247377684827855701211582354946864186740745645637742505343687385804520801001218768896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G027082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (297171231278927396067227658258947684750701219698858426964683728571247377684827855701211582354946864186740745645637742505343687385804520801001218768896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (141702285422767351182569340829347460151053056573323453409520973477958382456220558024030486276124412625666020224398490193054050152685413742542848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((13861212472367042663805148217294189030779785848337728867549946877804385329224528427596514281189346758492620676991813481411353199656030201902276678571 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 297171231278927396067227658258947684750701219698858426964683728571247377684827855701211582354946864186740745645637742505343687385804520801001218768896) * (141702285422767351182569340829347460151053056573323453409520973477958382456220558024030486276124412625666020224398490193054050152685413742542848000000000000000000000 : Int) = (301271160023648694913793609333008081287371883265127456878285999791760819894378528208578983971232416705521572729628164434113824107052327027478414726057308332001561767 : Int) * 297171231278927396067227658258947684750701219698858426964683728571247377684827855701211582354946864186740745645637742505343687385804520801001218768896 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogP6) / ((1 : Rat) - (q11EdgeS002G027082F00LogY ^ 2))))) + ((q11EdgeS002G027082F00LogUp - q11EdgeS002G027082F00LogDown) / q11EdgeS002G027082F00LogDown)) + ((q11EdgeS002G027082F00LogK : Rat) * L2.hi)) = N3.frac (301271160023648694913793609333008081287371883265127456878285999791760819894378528208578983971232416705521572729628164434113824107052327027478414726057308332001561767) (141702285422767351182569340829347460151053056573323453409520973477958382456220558024030486276124412625666020224398490193054050152685413742542848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (425106856268302053547708022488042380453159169719970360228562920433875147368661674072091458828373237876998060673195470579162150458056241227628544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2337655617699 : Int) * 425106856268302053547708022488042380453159169719970360228562920433875147368661674072091458828373237876998060673195470579162150458056241227628544000000000000000000000 ≤ (903813480070577072209052854112698266769053912290058559995805846346272817039518035925488212612925155802171809901850159266249646676296378634062348087392505723005393419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 333884968262424113689033727256192937840129867278245259109970507368044821001619453275244056229772834379465859978720688930861049097765695797654014925055888951968006144 rfl
  have hInt114 : (903813480070577072209052854112698266769053912290058559995805846346272817039518035925488212612925155802171809901850159266249646676296378634062348087392505723005393419 : Int) * 1099511627776 < ((2337655617699 : Int)+1) * 425106856268302053547708022488042380453159169719970360228562920433875147368661674072091458828373237876998060673195470579162150458056241227628544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91221888005877939858674295231849442613029302441725101118592413065830326367042220796847402598600403497532200694474781648301101360290545429974529074944111048031993855 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogP6) / ((1 : Rat) - (q11EdgeS002G027082F00LogY ^ 2))))) + ((q11EdgeS002G027082F00LogK : Rat) * L2.lo))) = N3.frac (2337655617699) 1099511627776 := root129_rdn_cert (2337655617699 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (141702285422767351182569340829347460151053056573323453409520973477958382456220558024030486276124412625666020224398490193054050152685413742542848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2337655617701 : Int)-1) * 141702285422767351182569340829347460151053056573323453409520973477958382456220558024030486276124412625666020224398490193054050152685413742542848000000000000000000000 < (301271160023648694913793609333008081287371883265127456878285999791760819894378528208578983971232416705521572729628164434113824107052327027478414726057308332001561767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104837227361265483531873855504716732509461066424564823188416239739388167414134074628980690205380297470089416976322788846653595087401145994070606780164610608376840191 rfl
  have hInt118 : (301271160023648694913793609333008081287371883265127456878285999791760819894378528208578983971232416705521572729628164434113824107052327027478414726057308332001561767 : Int) * 1099511627776 ≤ (2337655617701 : Int) * 141702285422767351182569340829347460151053056573323453409520973477958382456220558024030486276124412625666020224398490193054050152685413742542848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36865058061501867650695485324630727641591990148758630221104733738570215042086483395049796070744115155576603248075701346400455065284267748472241219835389391623159808 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogP6) / ((1 : Rat) - (q11EdgeS002G027082F00LogY ^ 2))))) + ((q11EdgeS002G027082F00LogUp - q11EdgeS002G027082F00LogDown) / q11EdgeS002G027082F00LogDown)) + ((q11EdgeS002G027082F00LogK : Rat) * L2.hi))) = N3.frac (2337655617701) 1099511627776 := root129_rup_cert (2337655617701 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G027082F00LogPositive.lo = N3.frac (2337655617699) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G027082F00LogPositive.hi = N3.frac (2337655617701) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2337655617699 : Int) * 1099511627776 = (2337655617699 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogP6) / ((1 : Rat) - (q11EdgeS002G027082F00LogY ^ 2))))) + ((q11EdgeS002G027082F00LogK : Rat) * L2.lo))) = q11EdgeS002G027082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2337655617701 : Int) * 1099511627776 = (2337655617701 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082F00LogY * q11EdgeS002G027082F00LogP6) / ((1 : Rat) - (q11EdgeS002G027082F00LogY ^ 2))))) + ((q11EdgeS002G027082F00LogUp - q11EdgeS002G027082F00LogDown) / q11EdgeS002G027082F00LogDown)) + ((q11EdgeS002G027082F00LogK : Rat) * L2.hi))) = q11EdgeS002G027082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G027082F00LogValue : QI := ⟨((2337655617699 : Rat) / 1099511627776), ((2337655617701 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G027082F00LogValue_exact : logI q11EdgeS002G027082F00LogArgument = q11EdgeS002G027082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G027082F00LogArgument q11EdgeS002G027082F00LogK q11EdgeS002G027082F00LogPositive q11EdgeS002G027082F00LogValue q11EdgeS002G027082F00LogK_exact q11EdgeS002G027082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F00LogArgument = N3.frac (212421635487559345322415689123381460596426121) (25342624660862329788976982382332178025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25342624660862329788976982382332178025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25342624660862329788976982382332178024999999 rfl
  have hInt7 : (0 : Int) * 25342624660862329788976982382332178025000000 < (212421635487559345322415689123381460596426121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212421635487559345322415689123381460596426120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G027082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082F00LogPositive.lo = N3.frac (2337655617699) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G027082F00LogPositive.hi = N3.frac (2337655617701) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G027082F00LogValue.lo = N3.frac (2337655617699) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G027082F00LogValue.hi = N3.frac (2337655617701) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2337655617699 : Int) * 1099511627776 = (2337655617699 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G027082F00LogPositive.lo = q11EdgeS002G027082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2337655617701 : Int) * 1099511627776 = (2337655617701 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G027082F00LogPositive.hi = q11EdgeS002G027082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G027082F00AtanMagnitude : Rat := ((4847981408678531705663 : Rat) / 315404825850000000000)
def q11EdgeS002G027082F00AtanReduced : Rat := ((315404825850000000000 : Rat) / 4847981408678531705663)
def q11EdgeS002G027082F00AtanRatio : Rat := ((315404825850000000000 : Rat) / 4847981408678531705663)
def q11EdgeS002G027082F00AtanDown : Rat := ((35766563879 : Rat) / 549755813888)
def q11EdgeS002G027082F00AtanUp : Rat := ((71533127759 : Rat) / 1099511627776)
def q11EdgeS002G027082F00AtanIndex : Nat := 0
theorem q11EdgeS002G027082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G027082F00AtanArgument = q11EdgeS002G027082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G027082F00AtanArgument = N3.frac (4847981408678531705663) (315404825850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (315404825850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315404825849999999999 rfl
  have hInt5 : (0 : Int) * 315404825850000000000 ≤ (4847981408678531705663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4847981408678531705663 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G027082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G027082F00AtanMagnitude = N3.frac (4847981408678531705663) (315404825850000000000) := rfl
  have hInt8 : (315404825850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (315404825850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4847981408678531705663 : Int) * 315404825850000000000 = (4847981408678531705663 : Int) * 315404825850000000000 := rfl
  have hBridge11 : q11EdgeS002G027082F00AtanArgument = q11EdgeS002G027082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G027082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G027082F00AtanMagnitude = q11EdgeS002G027082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G027082F00AtanMagnitude = N3.frac (4847981408678531705663) (315404825850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (315404825850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315404825849999999999 rfl
  have hInt5 : (1 : Int) * 315404825850000000000 < (4847981408678531705663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4532576582828531705662 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G027082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (315404825850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4847981408678531705663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4847981408678531705663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 315404825850000000000 * (4847981408678531705663 : Int) = (315404825850000000000 : Int) * 1 * (4847981408678531705663 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G027082F00AtanMagnitude) = N3.frac (315404825850000000000) (4847981408678531705663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G027082F00AtanReduced = N3.frac (315404825850000000000) (4847981408678531705663) := rfl
  have hInt14 : (4847981408678531705663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4847981408678531705663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (315404825850000000000 : Int) * 4847981408678531705663 = (315404825850000000000 : Int) * 4847981408678531705663 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G027082F00AtanMagnitude) = q11EdgeS002G027082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G027082F00AtanIndex_exact : atIdx q11EdgeS002G027082F00AtanReduced = q11EdgeS002G027082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G027082F00AtanReduced = N3.frac (315404825850000000000) (4847981408678531705663) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4847981408678531705663 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4847981408678531705662 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (315404825850000000000 : Int) * 8 < (1 : Int) * 4847981408678531705663 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2324742801878531705662 rfl
  have hBridge13 : q11EdgeS002G027082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G027082F00AtanIndex]
theorem q11EdgeS002G027082F00AtanRatio_exact : (q11EdgeS002G027082F00AtanReduced - (q11EdgeS002G027082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G027082F00AtanReduced * ((q11EdgeS002G027082F00AtanIndex : Rat) / 4)) = q11EdgeS002G027082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G027082F00AtanReduced = N3.frac (315404825850000000000) (4847981408678531705663) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G027082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G027082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G027082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G027082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4847981408678531705663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4847981408678531705663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((315404825850000000000 : Int) * 1 - (0 : Int) * 4847981408678531705663) * (4847981408678531705663 : Int) = (315404825850000000000 : Int) * 4847981408678531705663 * 1 := rfl
  have hBridge16 : (q11EdgeS002G027082F00AtanReduced - ((q11EdgeS002G027082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (315404825850000000000) (4847981408678531705663) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4847981408678531705663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (315404825850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4847981408678531705663 * 1 := rfl
  have hBridge22 : (q11EdgeS002G027082F00AtanReduced * ((q11EdgeS002G027082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G027082F00AtanReduced * ((q11EdgeS002G027082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4847981408678531705663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4847981408678531705663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (315404825850000000000 : Int) * 1 * (4847981408678531705663 : Int) = (315404825850000000000 : Int) * 4847981408678531705663 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G027082F00AtanReduced - ((q11EdgeS002G027082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082F00AtanReduced * ((q11EdgeS002G027082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (315404825850000000000) (4847981408678531705663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G027082F00AtanRatio = N3.frac (315404825850000000000) (4847981408678531705663) := rfl
  have hInt35 : (4847981408678531705663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4847981408678531705663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (315404825850000000000 : Int) * 4847981408678531705663 = (315404825850000000000 : Int) * 4847981408678531705663 := rfl
  have hBridge38 : ((q11EdgeS002G027082F00AtanReduced - ((q11EdgeS002G027082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082F00AtanReduced * ((q11EdgeS002G027082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G027082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G027082F00AtanDown_exact : rdn q11EdgeS002G027082F00AtanRatio = q11EdgeS002G027082F00AtanDown := by
  have hBridge1 : q11EdgeS002G027082F00AtanRatio = N3.frac (315404825850000000000) (4847981408678531705663) := rfl
  have hInt2 : 0 < (4847981408678531705663 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (71533127758 : Int) * 4847981408678531705663 ≤ (315404825850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3329084356554968906446 rfl
  have hInt4 : (315404825850000000000 : Int) * 1099511627776 < ((71533127758 : Int)+1) * 4847981408678531705663 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1518897052123562799216 rfl
  have hBridge5 : (rdn q11EdgeS002G027082F00AtanRatio) = N3.frac (71533127758) 1099511627776 := root129_rdn_cert (71533127758 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082F00AtanDown = N3.frac (35766563879) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71533127758 : Int) * 549755813888 = (35766563879 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G027082F00AtanRatio) = q11EdgeS002G027082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G027082F00AtanUp_exact : rup q11EdgeS002G027082F00AtanRatio = q11EdgeS002G027082F00AtanUp := by
  have hBridge1 : q11EdgeS002G027082F00AtanRatio = N3.frac (315404825850000000000) (4847981408678531705663) := rfl
  have hInt2 : 0 < (4847981408678531705663 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((71533127759 : Int)-1) * 4847981408678531705663 < (315404825850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3329084356554968906445 rfl
  have hInt4 : (315404825850000000000 : Int) * 1099511627776 ≤ (71533127759 : Int) * 4847981408678531705663 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1518897052123562799217 rfl
  have hBridge5 : (rup q11EdgeS002G027082F00AtanRatio) = N3.frac (71533127759) 1099511627776 := root129_rup_cert (71533127759 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082F00AtanUp = N3.frac (71533127759) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71533127759 : Int) * 1099511627776 = (71533127759 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G027082F00AtanRatio) = q11EdgeS002G027082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G027082F00AtanH0 : Rat := ((8725492038807337695707342109311924825739292210980982459854668863711213771896412157049125071883842695203551472310843547957 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G027082F00AtanH1 : Rat := ((9612572414496458175634248620264658297093942164202263493018873324105481811957983849387372183977083 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G027082F00AtanH2 : Rat := ((19073989210487578396344564716456789678764133595404715895852581043197704917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G027082F00AtanH3 : Rat := ((9013374068144035591278204684916748133752187140959 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G027082F00AtanH4 : Rat := ((3313032780114834942702215 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G027082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082F00AtanP1 : Rat := ((1279247091710587526641 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G027082F00AtanP2 : Rat := ((1636473121649996334217703135679773884742881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G027082F00AtanP3 : Rat := ((2093453481533304318636407701038403516413780365178759016022592721 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G027082F00AtanP4 : Rat := ((2678044277882883700814102722291184087710663406551630402257908259642297661991480180161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G027082F00AtanP5 : Rat := ((3425880353953859472613636468096323990713952409996859847498379455298708916660207422275938097286178067169201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G027082F00AtanP6 : Rat := ((4382547479343912925847855246424349386587620403906540373796055347015635826089730171333291800670507386492811891149955503042183841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G027082F00AtanH6_exact : hsum (-q11EdgeS002G027082F00AtanDown ^ 2) 6 0 = q11EdgeS002G027082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G027082F00AtanDown = N3.frac (35766563879) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35766563879 : Int) * (35766563879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1279247091710587526641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanDown) = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F00AtanDown ^ 2) = (q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanDown) := pow_two q11EdgeS002G027082F00AtanDown
  have hBridge8 : (q11EdgeS002G027082F00AtanDown ^ 2) = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F00AtanDown ^ 2)) = N3.frac (-1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G027082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G027082F00AtanH5_exact : hsum (-q11EdgeS002G027082F00AtanDown ^ 2) 5 1 = q11EdgeS002G027082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G027082F00AtanDown = N3.frac (35766563879) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35766563879 : Int) * (35766563879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1279247091710587526641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanDown) = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F00AtanDown ^ 2) = (q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanDown) := pow_two q11EdgeS002G027082F00AtanDown
  have hBridge8 : (q11EdgeS002G027082F00AtanDown ^ 2) = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F00AtanDown ^ 2)) = N3.frac (-1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1279247091710587526641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F00AtanDown ^ 2)) * q11EdgeS002G027082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082F00AtanDown ^ 2)) * q11EdgeS002G027082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082F00AtanDown ^ 2)) * q11EdgeS002G027082F00AtanH6)) = q11EdgeS002G027082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F00AtanDown ^ 2) 5 0 q11EdgeS002G027082F00AtanH6 q11EdgeS002G027082F00AtanH5 q11EdgeS002G027082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7013271a1dd62749 : q11EdgeS002G027082F00AtanH4 = N3.frac (3313032780114834942702215) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G027082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F00AtanH4_exact : hsum (-q11EdgeS002G027082F00AtanDown ^ 2) 4 2 = q11EdgeS002G027082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G027082F00AtanDown = N3.frac (35766563879) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35766563879 : Int) * (35766563879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1279247091710587526641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanDown) = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F00AtanDown ^ 2) = (q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanDown) := pow_two q11EdgeS002G027082F00AtanDown
  have hBridge8 : (q11EdgeS002G027082F00AtanDown ^ 2) = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F00AtanDown ^ 2)) = N3.frac (-1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F00AtanH4 = N3.frac (3313032780114834942702215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7013271a1dd62749
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1279247091710587526641 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1279247091710587526641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F00AtanDown ^ 2)) * q11EdgeS002G027082F00AtanH5) = N3.frac (-1279247091710587526641) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1279247091710587526641 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3313032780114834942702215 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082F00AtanDown ^ 2)) * q11EdgeS002G027082F00AtanH5)) = N3.frac (3313032780114834942702215) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3313032780114834942702215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3313032780114834942702215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082F00AtanDown ^ 2)) * q11EdgeS002G027082F00AtanH5)) = q11EdgeS002G027082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F00AtanDown ^ 2) 4 1 q11EdgeS002G027082F00AtanH5 q11EdgeS002G027082F00AtanH4 q11EdgeS002G027082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6a5286e1aea126d7 : q11EdgeS002G027082F00AtanH3 = N3.frac (9013374068144035591278204684916748133752187140959) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G027082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F00AtanH3_exact : hsum (-q11EdgeS002G027082F00AtanDown ^ 2) 3 3 = q11EdgeS002G027082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G027082F00AtanDown = N3.frac (35766563879) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35766563879 : Int) * (35766563879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1279247091710587526641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanDown) = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F00AtanDown ^ 2) = (q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanDown) := pow_two q11EdgeS002G027082F00AtanDown
  have hBridge8 : (q11EdgeS002G027082F00AtanDown ^ 2) = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F00AtanDown ^ 2)) = N3.frac (-1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F00AtanH3 = N3.frac (9013374068144035591278204684916748133752187140959) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6a5286e1aea126d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F00AtanH4 = N3.frac (3313032780114834942702215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7013271a1dd62749
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1279247091710587526641 : Int) * (3313032780114834942702215 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4238187548703745015299316787893292909842209815 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F00AtanDown ^ 2)) * q11EdgeS002G027082F00AtanH4) = N3.frac (-4238187548703745015299316787893292909842209815) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4238187548703745015299316787893292909842209815 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9013374068144035591278204684916748133752187140959 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082F00AtanDown ^ 2)) * q11EdgeS002G027082F00AtanH4)) = N3.frac (9013374068144035591278204684916748133752187140959) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9013374068144035591278204684916748133752187140959 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9013374068144035591278204684916748133752187140959 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082F00AtanDown ^ 2)) * q11EdgeS002G027082F00AtanH4)) = q11EdgeS002G027082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F00AtanDown ^ 2) 3 2 q11EdgeS002G027082F00AtanH4 q11EdgeS002G027082F00AtanH3 q11EdgeS002G027082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a6ba90d0113b2a56 : q11EdgeS002G027082F00AtanH2 = N3.frac (19073989210487578396344564716456789678764133595404715895852581043197704917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G027082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F00AtanH2_exact : hsum (-q11EdgeS002G027082F00AtanDown ^ 2) 2 4 = q11EdgeS002G027082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G027082F00AtanDown = N3.frac (35766563879) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35766563879 : Int) * (35766563879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1279247091710587526641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanDown) = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F00AtanDown ^ 2) = (q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanDown) := pow_two q11EdgeS002G027082F00AtanDown
  have hBridge8 : (q11EdgeS002G027082F00AtanDown ^ 2) = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F00AtanDown ^ 2)) = N3.frac (-1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F00AtanH2 = N3.frac (19073989210487578396344564716456789678764133595404715895852581043197704917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a6ba90d0113b2a56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F00AtanH3 = N3.frac (9013374068144035591278204684916748133752187140959) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6a5286e1aea126d7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1279247091710587526641 : Int) * (9013374068144035591278204684916748133752187140959 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-11530332563172884484915706755024975086068095090319127011587221034788719 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F00AtanDown ^ 2)) * q11EdgeS002G027082F00AtanH3) = N3.frac (-11530332563172884484915706755024975086068095090319127011587221034788719) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-11530332563172884484915706755024975086068095090319127011587221034788719 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19073989210487578396344564716456789678764133595404715895852581043197704917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082F00AtanDown ^ 2)) * q11EdgeS002G027082F00AtanH3)) = N3.frac (19073989210487578396344564716456789678764133595404715895852581043197704917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19073989210487578396344564716456789678764133595404715895852581043197704917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19073989210487578396344564716456789678764133595404715895852581043197704917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082F00AtanDown ^ 2)) * q11EdgeS002G027082F00AtanH3)) = q11EdgeS002G027082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F00AtanDown ^ 2) 2 3 q11EdgeS002G027082F00AtanH3 q11EdgeS002G027082F00AtanH2 q11EdgeS002G027082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ce4e66e173c5ac5c : q11EdgeS002G027082F00AtanH1 = N3.frac (9612572414496458175634248620264658297093942164202263493018873324105481811957983849387372183977083) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G027082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F00AtanH1_exact : hsum (-q11EdgeS002G027082F00AtanDown ^ 2) 1 5 = q11EdgeS002G027082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G027082F00AtanDown = N3.frac (35766563879) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35766563879 : Int) * (35766563879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1279247091710587526641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanDown) = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F00AtanDown ^ 2) = (q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanDown) := pow_two q11EdgeS002G027082F00AtanDown
  have hBridge8 : (q11EdgeS002G027082F00AtanDown ^ 2) = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F00AtanDown ^ 2)) = N3.frac (-1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F00AtanH1 = N3.frac (9612572414496458175634248620264658297093942164202263493018873324105481811957983849387372183977083) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ce4e66e173c5ac5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F00AtanH2 = N3.frac (19073989210487578396344564716456789678764133595404715895852581043197704917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a6ba90d0113b2a56
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1279247091710587526641 : Int) * (19073989210487578396344564716456789678764133595404715895852581043197704917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-24400345224835360171415718117500657461228630024040996390630804936173591466390507161538794193797 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F00AtanDown ^ 2)) * q11EdgeS002G027082F00AtanH2) = N3.frac (-24400345224835360171415718117500657461228630024040996390630804936173591466390507161538794193797) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-24400345224835360171415718117500657461228630024040996390630804936173591466390507161538794193797 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9612572414496458175634248620264658297093942164202263493018873324105481811957983849387372183977083 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082F00AtanDown ^ 2)) * q11EdgeS002G027082F00AtanH2)) = N3.frac (9612572414496458175634248620264658297093942164202263493018873324105481811957983849387372183977083) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9612572414496458175634248620264658297093942164202263493018873324105481811957983849387372183977083 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9612572414496458175634248620264658297093942164202263493018873324105481811957983849387372183977083 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082F00AtanDown ^ 2)) * q11EdgeS002G027082F00AtanH2)) = q11EdgeS002G027082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F00AtanDown ^ 2) 1 4 q11EdgeS002G027082F00AtanH2 q11EdgeS002G027082F00AtanH1 q11EdgeS002G027082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_477008240de8e18a : q11EdgeS002G027082F00AtanH0 = N3.frac (8725492038807337695707342109311924825739292210980982459854668863711213771896412157049125071883842695203551472310843547957) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G027082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F00AtanH0_exact : hsum (-q11EdgeS002G027082F00AtanDown ^ 2) 0 6 = q11EdgeS002G027082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G027082F00AtanDown = N3.frac (35766563879) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (35766563879 : Int) * (35766563879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1279247091710587526641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanDown) = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082F00AtanDown ^ 2) = (q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanDown) := pow_two q11EdgeS002G027082F00AtanDown
  have hBridge8 : (q11EdgeS002G027082F00AtanDown ^ 2) = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082F00AtanDown ^ 2)) = N3.frac (-1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082F00AtanH0 = N3.frac (8725492038807337695707342109311924825739292210980982459854668863711213771896412157049125071883842695203551472310843547957) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_477008240de8e18a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082F00AtanH1 = N3.frac (9612572414496458175634248620264658297093942164202263493018873324105481811957983849387372183977083) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ce4e66e173c5ac5c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1279247091710587526641 : Int) * (9612572414496458175634248620264658297093942164202263493018873324105481811957983849387372183977083 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-12296855305102014407657823295922971675190769637434993229544681614317488150809268138102612799436197301726350819595968203 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082F00AtanDown ^ 2)) * q11EdgeS002G027082F00AtanH1) = N3.frac (-12296855305102014407657823295922971675190769637434993229544681614317488150809268138102612799436197301726350819595968203) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-12296855305102014407657823295922971675190769637434993229544681614317488150809268138102612799436197301726350819595968203 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8725492038807337695707342109311924825739292210980982459854668863711213771896412157049125071883842695203551472310843547957 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082F00AtanDown ^ 2)) * q11EdgeS002G027082F00AtanH1)) = N3.frac (8725492038807337695707342109311924825739292210980982459854668863711213771896412157049125071883842695203551472310843547957) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8725492038807337695707342109311924825739292210980982459854668863711213771896412157049125071883842695203551472310843547957 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8725492038807337695707342109311924825739292210980982459854668863711213771896412157049125071883842695203551472310843547957 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082F00AtanDown ^ 2)) * q11EdgeS002G027082F00AtanH1)) = q11EdgeS002G027082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082F00AtanDown ^ 2) 0 5 q11EdgeS002G027082F00AtanH1 q11EdgeS002G027082F00AtanH0 q11EdgeS002G027082F00AtanH1_exact hBridge33
theorem q11EdgeS002G027082F00AtanP0_exact : (q11EdgeS002G027082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G027082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G027082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_31b90394bc876674 : q11EdgeS002G027082F00AtanP1 = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G027082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F00AtanP1_exact : (q11EdgeS002G027082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G027082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G027082F00AtanP1 = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_31b90394bc876674
  have hBridge2 : q11EdgeS002G027082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082F00AtanDown = N3.frac (35766563879) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35766563879 : Int) * (35766563879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1279247091710587526641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanDown) = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F00AtanDown ^ 2) = (q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanDown) := pow_two q11EdgeS002G027082F00AtanDown
  have hBridge10 : (q11EdgeS002G027082F00AtanDown ^ 2) = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1279247091710587526641 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1279247091710587526641 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F00AtanP0 * (q11EdgeS002G027082F00AtanDown ^ 2)) = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1279247091710587526641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1279247091710587526641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F00AtanP0 * (q11EdgeS002G027082F00AtanDown ^ 2)) = q11EdgeS002G027082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F00AtanDown ^ 2) 0 q11EdgeS002G027082F00AtanP0 q11EdgeS002G027082F00AtanP1 q11EdgeS002G027082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e79eb6d2fc76d54e : q11EdgeS002G027082F00AtanP2 = N3.frac (1636473121649996334217703135679773884742881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G027082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F00AtanP2_exact : (q11EdgeS002G027082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G027082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G027082F00AtanP2 = N3.frac (1636473121649996334217703135679773884742881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e79eb6d2fc76d54e
  have hBridge2 : q11EdgeS002G027082F00AtanP1 = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_31b90394bc876674
  have hBridge3 : q11EdgeS002G027082F00AtanDown = N3.frac (35766563879) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35766563879 : Int) * (35766563879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1279247091710587526641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanDown) = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F00AtanDown ^ 2) = (q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanDown) := pow_two q11EdgeS002G027082F00AtanDown
  have hBridge10 : (q11EdgeS002G027082F00AtanDown ^ 2) = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1279247091710587526641 : Int) * (1279247091710587526641 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1636473121649996334217703135679773884742881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F00AtanP1 * (q11EdgeS002G027082F00AtanDown ^ 2)) = N3.frac (1636473121649996334217703135679773884742881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1636473121649996334217703135679773884742881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1636473121649996334217703135679773884742881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F00AtanP1 * (q11EdgeS002G027082F00AtanDown ^ 2)) = q11EdgeS002G027082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F00AtanDown ^ 2) 1 q11EdgeS002G027082F00AtanP1 q11EdgeS002G027082F00AtanP2 q11EdgeS002G027082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5a483977aa2ff852 : q11EdgeS002G027082F00AtanP3 = N3.frac (2093453481533304318636407701038403516413780365178759016022592721) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G027082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F00AtanP3_exact : (q11EdgeS002G027082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G027082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G027082F00AtanP3 = N3.frac (2093453481533304318636407701038403516413780365178759016022592721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5a483977aa2ff852
  have hBridge2 : q11EdgeS002G027082F00AtanP2 = N3.frac (1636473121649996334217703135679773884742881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e79eb6d2fc76d54e
  have hBridge3 : q11EdgeS002G027082F00AtanDown = N3.frac (35766563879) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35766563879 : Int) * (35766563879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1279247091710587526641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanDown) = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F00AtanDown ^ 2) = (q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanDown) := pow_two q11EdgeS002G027082F00AtanDown
  have hBridge10 : (q11EdgeS002G027082F00AtanDown ^ 2) = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1636473121649996334217703135679773884742881 : Int) * (1279247091710587526641 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2093453481533304318636407701038403516413780365178759016022592721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F00AtanP2 * (q11EdgeS002G027082F00AtanDown ^ 2)) = N3.frac (2093453481533304318636407701038403516413780365178759016022592721) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2093453481533304318636407701038403516413780365178759016022592721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2093453481533304318636407701038403516413780365178759016022592721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F00AtanP2 * (q11EdgeS002G027082F00AtanDown ^ 2)) = q11EdgeS002G027082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F00AtanDown ^ 2) 2 q11EdgeS002G027082F00AtanP2 q11EdgeS002G027082F00AtanP3 q11EdgeS002G027082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5c362b730a93ef1d : q11EdgeS002G027082F00AtanP4 = N3.frac (2678044277882883700814102722291184087710663406551630402257908259642297661991480180161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G027082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F00AtanP4_exact : (q11EdgeS002G027082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G027082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G027082F00AtanP4 = N3.frac (2678044277882883700814102722291184087710663406551630402257908259642297661991480180161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5c362b730a93ef1d
  have hBridge2 : q11EdgeS002G027082F00AtanP3 = N3.frac (2093453481533304318636407701038403516413780365178759016022592721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5a483977aa2ff852
  have hBridge3 : q11EdgeS002G027082F00AtanDown = N3.frac (35766563879) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35766563879 : Int) * (35766563879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1279247091710587526641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanDown) = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F00AtanDown ^ 2) = (q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanDown) := pow_two q11EdgeS002G027082F00AtanDown
  have hBridge10 : (q11EdgeS002G027082F00AtanDown ^ 2) = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2093453481533304318636407701038403516413780365178759016022592721 : Int) * (1279247091710587526641 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2678044277882883700814102722291184087710663406551630402257908259642297661991480180161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F00AtanP3 * (q11EdgeS002G027082F00AtanDown ^ 2)) = N3.frac (2678044277882883700814102722291184087710663406551630402257908259642297661991480180161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2678044277882883700814102722291184087710663406551630402257908259642297661991480180161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2678044277882883700814102722291184087710663406551630402257908259642297661991480180161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F00AtanP3 * (q11EdgeS002G027082F00AtanDown ^ 2)) = q11EdgeS002G027082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F00AtanDown ^ 2) 3 q11EdgeS002G027082F00AtanP3 q11EdgeS002G027082F00AtanP4 q11EdgeS002G027082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_999465251e7f80ed : q11EdgeS002G027082F00AtanP5 = N3.frac (3425880353953859472613636468096323990713952409996859847498379455298708916660207422275938097286178067169201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G027082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F00AtanP5_exact : (q11EdgeS002G027082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G027082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G027082F00AtanP5 = N3.frac (3425880353953859472613636468096323990713952409996859847498379455298708916660207422275938097286178067169201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_999465251e7f80ed
  have hBridge2 : q11EdgeS002G027082F00AtanP4 = N3.frac (2678044277882883700814102722291184087710663406551630402257908259642297661991480180161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5c362b730a93ef1d
  have hBridge3 : q11EdgeS002G027082F00AtanDown = N3.frac (35766563879) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35766563879 : Int) * (35766563879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1279247091710587526641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanDown) = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F00AtanDown ^ 2) = (q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanDown) := pow_two q11EdgeS002G027082F00AtanDown
  have hBridge10 : (q11EdgeS002G027082F00AtanDown ^ 2) = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2678044277882883700814102722291184087710663406551630402257908259642297661991480180161 : Int) * (1279247091710587526641 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (3425880353953859472613636468096323990713952409996859847498379455298708916660207422275938097286178067169201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F00AtanP4 * (q11EdgeS002G027082F00AtanDown ^ 2)) = N3.frac (3425880353953859472613636468096323990713952409996859847498379455298708916660207422275938097286178067169201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3425880353953859472613636468096323990713952409996859847498379455298708916660207422275938097286178067169201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (3425880353953859472613636468096323990713952409996859847498379455298708916660207422275938097286178067169201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F00AtanP4 * (q11EdgeS002G027082F00AtanDown ^ 2)) = q11EdgeS002G027082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F00AtanDown ^ 2) 4 q11EdgeS002G027082F00AtanP4 q11EdgeS002G027082F00AtanP5 q11EdgeS002G027082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0b6679fec027f170 : q11EdgeS002G027082F00AtanP6 = N3.frac (4382547479343912925847855246424349386587620403906540373796055347015635826089730171333291800670507386492811891149955503042183841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G027082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F00AtanP6_exact : (q11EdgeS002G027082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G027082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G027082F00AtanP6 = N3.frac (4382547479343912925847855246424349386587620403906540373796055347015635826089730171333291800670507386492811891149955503042183841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0b6679fec027f170
  have hBridge2 : q11EdgeS002G027082F00AtanP5 = N3.frac (3425880353953859472613636468096323990713952409996859847498379455298708916660207422275938097286178067169201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_999465251e7f80ed
  have hBridge3 : q11EdgeS002G027082F00AtanDown = N3.frac (35766563879) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (35766563879 : Int) * (35766563879 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1279247091710587526641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanDown) = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082F00AtanDown ^ 2) = (q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanDown) := pow_two q11EdgeS002G027082F00AtanDown
  have hBridge10 : (q11EdgeS002G027082F00AtanDown ^ 2) = N3.frac (1279247091710587526641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3425880353953859472613636468096323990713952409996859847498379455298708916660207422275938097286178067169201 : Int) * (1279247091710587526641 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (4382547479343912925847855246424349386587620403906540373796055347015635826089730171333291800670507386492811891149955503042183841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082F00AtanP5 * (q11EdgeS002G027082F00AtanDown ^ 2)) = N3.frac (4382547479343912925847855246424349386587620403906540373796055347015635826089730171333291800670507386492811891149955503042183841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4382547479343912925847855246424349386587620403906540373796055347015635826089730171333291800670507386492811891149955503042183841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (4382547479343912925847855246424349386587620403906540373796055347015635826089730171333291800670507386492811891149955503042183841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082F00AtanP5 * (q11EdgeS002G027082F00AtanDown ^ 2)) = q11EdgeS002G027082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082F00AtanDown ^ 2) 5 q11EdgeS002G027082F00AtanP5 q11EdgeS002G027082F00AtanP6 q11EdgeS002G027082F00AtanP5_exact hBridge19
def q11EdgeS002G027082F00AtanSeries : QI := ⟨((1226168513681806831658655691384637836308294174121188254508847301237314484075180621912923733081083653836055334698647178616118084156520676867870902177004876481 : Rat) / (45045 * 2 ^ 507)), ((1226168513698973343152605833052784943516627100181197392528461488212824726987069558939268438103004549080279788784089028237548688095095174378546545313250184511 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G027082F00AtanShifted : QI := ⟨((1226168513681806831658655691384637836308294174121188254508847301237314484075180621912923733081083653836055334698647178616118084156520676867870902177004876481 : Rat) / (45045 * 2 ^ 507)), ((1226168513698973343152605833052784943516627100181197392528461488212824726987069558939268438103004549080279788784089028237548688095095174378546545313250184511 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G027082F00AtanPositive : QI := ⟨((542075899099931005996948127949045659663258493454964992553098676489412788970362635734553283213669800964787798852790125515128034738414037852145124107730425720074857659476221 : Rat) / (859165191650390625 * 2 ^ 507)), ((542075899100258431221029511936950463930198975960609078026331657545482669439016216347096666373530640370840259922337528381245551942278156452719353645346303421820001501337347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G027082F00AtanValue : QI := ⟨((1655676368341 : Rat) / 1099511627776), ((1655676368343 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_410065a67d2918e8 : q11EdgeS002G027082F00AtanSeries.lo = N3.frac (1226168513681806831658655691384637836308294174121188254508847301237314484075180621912923733081083653836055334698647178616118084156520676867870902177004876481) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G027082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2aad279694b309c4 : q11EdgeS002G027082F00AtanSeries.hi = N3.frac (1226168513698973343152605833052784943516627100181197392528461488212824726987069558939268438103004549080279788784089028237548688095095174378546545313250184511) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G027082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F00AtanSeries_exact : atser q11EdgeS002G027082F00AtanRatio = q11EdgeS002G027082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G027082F00AtanRatio q11EdgeS002G027082F00AtanDown q11EdgeS002G027082F00AtanUp q11EdgeS002G027082F00AtanH0 q11EdgeS002G027082F00AtanP6 q11EdgeS002G027082F00AtanSeries
    q11EdgeS002G027082F00AtanDown_exact q11EdgeS002G027082F00AtanUp_exact q11EdgeS002G027082F00AtanH0_exact q11EdgeS002G027082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F00AtanDown = N3.frac (35766563879) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G027082F00AtanUp = N3.frac (71533127759) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G027082F00AtanH0 = N3.frac (8725492038807337695707342109311924825739292210980982459854668863711213771896412157049125071883842695203551472310843547957) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_477008240de8e18a
  have hBridge7 : q11EdgeS002G027082F00AtanP6 = N3.frac (4382547479343912925847855246424349386587620403906540373796055347015635826089730171333291800670507386492811891149955503042183841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0b6679fec027f170
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (35766563879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35766563879 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G027082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (35766563879 : Int) * (8725492038807337695707342109311924825739292210980982459854668863711213771896412157049125071883842695203551472310843547957 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (312080868381708590667441315642011560016250338264298454404570566970319472381157560386009712024593926625985350642070285502379040445203 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanH0) = N3.frac (312080868381708590667441315642011560016250338264298454404570566970319472381157560386009712024593926625985350642070285502379040445203) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (35766563879 : Int) * (4382547479343912925847855246424349386587620403906540373796055347015635826089730171333291800670507386492811891149955503042183841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (156748664372704494672151104906381778676400591006927057425269151287254250785639268958865795788028637470336498279145678267565847180788079239 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanP6) = N3.frac (156748664372704494672151104906381778676400591006927057425269151287254250785639268958865795788028637470336498279145678267565847180788079239) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (156748664372704494672151104906381778676400591006927057425269151287254250785639268958865795788028637470336498279145678267565847180788079239 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (156748664372704494672151104906381778676400591006927057425269151287254250785639268958865795788028637470336498279145678267565847180788079239 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanP6) / (13 : Rat)) = N3.frac (156748664372704494672151104906381778676400591006927057425269151287254250785639268958865795788028637470336498279145678267565847180788079239) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((312080868381708590667441315642011560016250338264298454404570566970319472381157560386009712024593926625985350642070285502379040445203 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (156748664372704494672151104906381778676400591006927057425269151287254250785639268958865795788028637470336498279145678267565847180788079239 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1226168513681806831658655691384637836308294174121188254508847301237314484075180621912923733081083653836055334698647178616118084156520676867870902177004876481 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanH0) - ((q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanP6) / (13 : Rat))) = N3.frac (1226168513681806831658655691384637836308294174121188254508847301237314484075180621912923733081083653836055334698647178616118084156520676867870902177004876481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((312080868381708590667441315642011560016250338264298454404570566970319472381157560386009712024593926625985350642070285502379040445203 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (156748664372704494672151104906381778676400591006927057425269151287254250785639268958865795788028637470336498279145678267565847180788079239 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1226168513681807917926899794226785914315451175346914481964942979241822441190399042584881677561217538776020145737104848048051158636071071099191865038394002751 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanH0) + ((q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanP6) / (13 : Rat))) = N3.frac (1226168513681807917926899794226785914315451175346914481964942979241822441190399042584881677561217538776020145737104848048051158636071071099191865038394002751) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((71533127759 : Int) * 549755813888 - (35766563879 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G027082F00AtanUp - q11EdgeS002G027082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1226168513681807917926899794226785914315451175346914481964942979241822441190399042584881677561217538776020145737104848048051158636071071099191865038394002751 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1226168513698973343152605833052784943516627100181197392528461488212824726987069558939268438103004549080279788784089028237548688095095174378546545313250184511 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanH0) + ((q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G027082F00AtanUp - q11EdgeS002G027082F00AtanDown)) = N3.frac (1226168513698973343152605833052784943516627100181197392528461488212824726987069558939268438103004549080279788784089028237548688095095174378546545313250184511) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G027082F00AtanSeries.lo = N3.frac (1226168513681806831658655691384637836308294174121188254508847301237314484075180621912923733081083653836055334698647178616118084156520676867870902177004876481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_410065a67d2918e8
  have hBridge52 : q11EdgeS002G027082F00AtanSeries.hi = N3.frac (1226168513698973343152605833052784943516627100181197392528461488212824726987069558939268438103004549080279788784089028237548688095095174378546545313250184511) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2aad279694b309c4
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1226168513681806831658655691384637836308294174121188254508847301237314484075180621912923733081083653836055334698647178616118084156520676867870902177004876481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1226168513681806831658655691384637836308294174121188254508847301237314484075180621912923733081083653836055334698647178616118084156520676867870902177004876481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanH0) - ((q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanP6) / (13 : Rat))) = q11EdgeS002G027082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1226168513698973343152605833052784943516627100181197392528461488212824726987069558939268438103004549080279788784089028237548688095095174378546545313250184511 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1226168513698973343152605833052784943516627100181197392528461488212824726987069558939268438103004549080279788784089028237548688095095174378546545313250184511 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanH0) + ((q11EdgeS002G027082F00AtanDown * q11EdgeS002G027082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G027082F00AtanUp - q11EdgeS002G027082F00AtanDown)) = q11EdgeS002G027082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cd95148fd6a19a50 : q11EdgeS002G027082F00AtanShifted.lo = N3.frac (1226168513681806831658655691384637836308294174121188254508847301237314484075180621912923733081083653836055334698647178616118084156520676867870902177004876481) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G027082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_06d3b8665a29ff5e : q11EdgeS002G027082F00AtanShifted.hi = N3.frac (1226168513698973343152605833052784943516627100181197392528461488212824726987069558939268438103004549080279788784089028237548688095095174378546545313250184511) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G027082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F00AtanShifted_exact : atanS q11EdgeS002G027082F00AtanReduced = q11EdgeS002G027082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G027082F00AtanReduced q11EdgeS002G027082F00AtanRatio q11EdgeS002G027082F00AtanIndex q11EdgeS002G027082F00AtanSeries q11EdgeS002G027082F00AtanShifted
    q11EdgeS002G027082F00AtanIndex_exact q11EdgeS002G027082F00AtanRatio_exact q11EdgeS002G027082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F00AtanSeries.lo = N3.frac (1226168513681806831658655691384637836308294174121188254508847301237314484075180621912923733081083653836055334698647178616118084156520676867870902177004876481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_410065a67d2918e8
  have hBridge5 : q11EdgeS002G027082F00AtanSeries.hi = N3.frac (1226168513698973343152605833052784943516627100181197392528461488212824726987069558939268438103004549080279788784089028237548688095095174378546545313250184511) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2aad279694b309c4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1226168513681806831658655691384637836308294174121188254508847301237314484075180621912923733081083653836055334698647178616118084156520676867870902177004876481 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1226168513681806831658655691384637836308294174121188254508847301237314484075180621912923733081083653836055334698647178616118084156520676867870902177004876481 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G027082F00AtanSeries.lo) = N3.frac (1226168513681806831658655691384637836308294174121188254508847301237314484075180621912923733081083653836055334698647178616118084156520676867870902177004876481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1226168513698973343152605833052784943516627100181197392528461488212824726987069558939268438103004549080279788784089028237548688095095174378546545313250184511 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1226168513698973343152605833052784943516627100181197392528461488212824726987069558939268438103004549080279788784089028237548688095095174378546545313250184511 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G027082F00AtanSeries.hi) = N3.frac (1226168513698973343152605833052784943516627100181197392528461488212824726987069558939268438103004549080279788784089028237548688095095174378546545313250184511) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G027082F00AtanShifted.lo = N3.frac (1226168513681806831658655691384637836308294174121188254508847301237314484075180621912923733081083653836055334698647178616118084156520676867870902177004876481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd95148fd6a19a50
  have hBridge17 : q11EdgeS002G027082F00AtanShifted.hi = N3.frac (1226168513698973343152605833052784943516627100181197392528461488212824726987069558939268438103004549080279788784089028237548688095095174378546545313250184511) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_06d3b8665a29ff5e
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1226168513681806831658655691384637836308294174121188254508847301237314484075180621912923733081083653836055334698647178616118084156520676867870902177004876481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1226168513681806831658655691384637836308294174121188254508847301237314484075180621912923733081083653836055334698647178616118084156520676867870902177004876481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G027082F00AtanSeries.lo) = q11EdgeS002G027082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1226168513698973343152605833052784943516627100181197392528461488212824726987069558939268438103004549080279788784089028237548688095095174378546545313250184511 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1226168513698973343152605833052784943516627100181197392528461488212824726987069558939268438103004549080279788784089028237548688095095174378546545313250184511 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G027082F00AtanSeries.hi) = q11EdgeS002G027082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G027082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9b06cfc78046db69 : q11EdgeS002G027082F00AtanPositive.lo = N3.frac (542075899099931005996948127949045659663258493454964992553098676489412788970362635734553283213669800964787798852790125515128034738414037852145124107730425720074857659476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G027082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5577dcbfda28bd60 : q11EdgeS002G027082F00AtanPositive.hi = N3.frac (542075899100258431221029511936950463930198975960609078026331657545482669439016216347096666373530640370840259922337528381245551942278156452719353645346303421820001501337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G027082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082F00AtanPositive_exact : atanP q11EdgeS002G027082F00AtanMagnitude = q11EdgeS002G027082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G027082F00AtanMagnitude q11EdgeS002G027082F00AtanReduced q11EdgeS002G027082F00AtanShifted q11EdgeS002G027082F00AtanPositive
    q11EdgeS002G027082F00AtanReduced_exact q11EdgeS002G027082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F00AtanMagnitude = N3.frac (4847981408678531705663) (315404825850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (315404825850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315404825849999999999 rfl
  have hInt7 : (1 : Int) * 315404825850000000000 < (4847981408678531705663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4532576582828531705662 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G027082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G027082F00AtanShifted.lo = N3.frac (1226168513681806831658655691384637836308294174121188254508847301237314484075180621912923733081083653836055334698647178616118084156520676867870902177004876481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd95148fd6a19a50
  have hBridge24 : q11EdgeS002G027082F00AtanShifted.hi = N3.frac (1226168513698973343152605833052784943516627100181197392528461488212824726987069558939268438103004549080279788784089028237548688095095174378546545313250184511) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_06d3b8665a29ff5e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1226168513698973343152605833052784943516627100181197392528461488212824726987069558939268438103004549080279788784089028237548688095095174378546545313250184511 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (542075899099931005996948127949045659663258493454964992553098676489412788970362635734553283213669800964787798852790125515128034738414037852145124107730425720074857659476221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082F00AtanShifted.hi) = N3.frac (542075899099931005996948127949045659663258493454964992553098676489412788970362635734553283213669800964787798852790125515128034738414037852145124107730425720074857659476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1226168513681806831658655691384637836308294174121188254508847301237314484075180621912923733081083653836055334698647178616118084156520676867870902177004876481 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (542075899100258431221029511936950463930198975960609078026331657545482669439016216347096666373530640370840259922337528381245551942278156452719353645346303421820001501337347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082F00AtanShifted.lo) = N3.frac (542075899100258431221029511936950463930198975960609078026331657545482669439016216347096666373530640370840259922337528381245551942278156452719353645346303421820001501337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G027082F00AtanPositive.lo = N3.frac (542075899099931005996948127949045659663258493454964992553098676489412788970362635734553283213669800964787798852790125515128034738414037852145124107730425720074857659476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9b06cfc78046db69
  have hBridge46 : q11EdgeS002G027082F00AtanPositive.hi = N3.frac (542075899100258431221029511936950463930198975960609078026331657545482669439016216347096666373530640370840259922337528381245551942278156452719353645346303421820001501337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5577dcbfda28bd60
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (542075899099931005996948127949045659663258493454964992553098676489412788970362635734553283213669800964787798852790125515128034738414037852145124107730425720074857659476221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (542075899099931005996948127949045659663258493454964992553098676489412788970362635734553283213669800964787798852790125515128034738414037852145124107730425720074857659476221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082F00AtanShifted.hi) = q11EdgeS002G027082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (542075899100258431221029511936950463930198975960609078026331657545482669439016216347096666373530640370840259922337528381245551942278156452719353645346303421820001501337347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (542075899100258431221029511936950463930198975960609078026331657545482669439016216347096666373530640370840259922337528381245551942278156452719353645346303421820001501337347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082F00AtanShifted.lo) = q11EdgeS002G027082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G027082F00AtanValue_exact : atanI q11EdgeS002G027082F00AtanArgument = q11EdgeS002G027082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G027082F00AtanArgument q11EdgeS002G027082F00AtanMagnitude q11EdgeS002G027082F00AtanPositive q11EdgeS002G027082F00AtanValue
    q11EdgeS002G027082F00AtanMagnitude_exact q11EdgeS002G027082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F00AtanArgument = N3.frac (4847981408678531705663) (315404825850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (315404825850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315404825849999999999 rfl
  have hInt7 : (0 : Int) * 315404825850000000000 ≤ (4847981408678531705663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4847981408678531705663 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G027082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082F00AtanPositive.lo = N3.frac (542075899099931005996948127949045659663258493454964992553098676489412788970362635734553283213669800964787798852790125515128034738414037852145124107730425720074857659476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9b06cfc78046db69
  have hBridge10 : q11EdgeS002G027082F00AtanPositive.hi = N3.frac (542075899100258431221029511936950463930198975960609078026331657545482669439016216347096666373530640370840259922337528381245551942278156452719353645346303421820001501337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5577dcbfda28bd60
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1655676368341 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (542075899099931005996948127949045659663258493454964992553098676489412788970362635734553283213669800964787798852790125515128034738414037852145124107730425720074857659476221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 94332542516789386839003026382395264436280817585623416950882584788308715209645203249955194806625052744454888202804032119426634638438073080663954322320465742201263275114496 rfl
  have hInt13 : (542075899099931005996948127949045659663258493454964992553098676489412788970362635734553283213669800964787798852790125515128034738414037852145124107730425720074857659476221 : Int) * 1099511627776 < ((1655676368341 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 265652515912609320521212134490649666744379926955416264304671271842282951926703833187341927529362136608234786324847196881086527766614191397087958581154734257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G027082F00AtanPositive.lo) = N3.frac (1655676368341) 1099511627776 := root129_rdn_cert (1655676368341 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1655676368343 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (542075899100258431221029511936950463930198975960609078026331657545482669439016216347096666373530640370840259922337528381245551942278156452719353645346303421820001501337347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 94355325192034742318901500783750676347199599025854013943694527452765210421706548329316033457104360420700082593271941247234551870276095824005555487590207210190240871350271 rfl
  have hInt17 : (542075899100258431221029511936950463930198975960609078026331657545482669439016216347096666373530640370840259922337528381245551942278156452719353645346303421820001501337347 : Int) * 1099511627776 ≤ (1655676368343 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 265629733237363965041313660089294254833461145515185667311859329177826456714642488107981088878882828931989591934379287753278610534776168653746357415884992789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G027082F00AtanPositive.hi) = N3.frac (1655676368343) 1099511627776 := root129_rup_cert (1655676368343 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G027082F00AtanValue.lo = N3.frac (1655676368341) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G027082F00AtanValue.hi = N3.frac (1655676368343) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1655676368341 : Int) * 1099511627776 = (1655676368341 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G027082F00AtanPositive.lo) = q11EdgeS002G027082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1655676368343 : Int) * 1099511627776 = (1655676368343 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G027082F00AtanPositive.hi) = q11EdgeS002G027082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G027082F00 : EV := ⟨⟨((511458286431 : Rat) / 1099511627776), ((127864571609 : Rat) / 274877906944)⟩, ⟨((2337655617699 : Rat) / 2199023255552), ((2337655617701 : Rat) / 2199023255552)⟩, ⟨((1655676368341 : Rat) / 1099511627776), ((1655676368343 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G027082F00AtU_exact : edge q11EdgeS002G027082F00U q11EdgeS002G027082Y = q11EdgeS002G027082F00 := by
  refine q11Edge082_exact q11EdgeS002G027082F00U q11EdgeS002G027082Y q11EdgeS002G027082F00LogArgument q11EdgeS002G027082F00AtanArgument q11EdgeS002G027082F00LogValue q11EdgeS002G027082F00AtanValue q11EdgeS002G027082F00
    q11EdgeS002G027082F00LogArgument_exact q11EdgeS002G027082F00AtanArgument_exact q11EdgeS002G027082F00LogValue_exact q11EdgeS002G027082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082F00U = N3.frac (14543944226035595116989) (5034145872028573805000) := rfl
  have hBridge5 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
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
  have hInt17 : 0 < (5034145872028573805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5034145872028573804999 rfl
  have hInt18 : (0 : Int) * 5034145872028573805000 ≤ (14543944226035595116989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14543944226035595116989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G027082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006829174405714761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006829174405714760 rfl
  have hInt22 : (0 : Int) * 1006829174405714761 ≤ (189242895510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189242895510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G027082F00LogValue.lo = N3.frac (2337655617699) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G027082F00LogValue.hi = N3.frac (2337655617701) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2337655617699 : Int) * (2199023255552 : Int) = (2337655617699 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F00LogValue.lo) = N3.frac (2337655617699) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2337655617701 : Int) * (2199023255552 : Int) = (2337655617701 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F00LogValue.hi) = N3.frac (2337655617701) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G027082F00AtanValue.lo = N3.frac (1655676368341) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G027082F00AtanValue.hi = N3.frac (1655676368343) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2337655617699 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (138632362147 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F00LogValue.lo) - (1 : Rat)) = N3.frac (138632362147) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14543944226035595116989 : Int) * (138632362147 : Int) * (11070203844431936343038608015360000 : Int) = (2016261342989536248371083880215383 : Int) * 5034145872028573805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F00LogValue.lo) - (1 : Rat))) = N3.frac (2016261342989536248371083880215383) (11070203844431936343038608015360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (189242895510000000 : Int) * (1655676368341 : Int) * (8648596753462450267998912512 : Int) = (2447851484158844805069609375 : Int) * 1006829174405714761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G027082Y * q11EdgeS002G027082F00AtanValue.lo) = N3.frac (2447851484158844805069609375) (8648596753462450267998912512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2016261342989536248371083880215383 : Int) * 8648596753462450267998912512 + (2447851484158844805069609375 : Int) * 11070203844431936343038608015360000) * (11070203844431936343038608015360000 : Int) = (5149511242712857598860183880215383 : Int) * 11070203844431936343038608015360000 * 8648596753462450267998912512 := rfl
  have hBridge57 : ((q11EdgeS002G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F00AtanValue.lo)) = N3.frac (5149511242712857598860183880215383) (11070203844431936343038608015360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2337655617701 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (138632362149 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F00LogValue.hi) - (1 : Rat)) = N3.frac (138632362149) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (381731167049377115277193379840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14543944226035595116989 : Int) * (138632362149 : Int) * (381731167049377115277193379840000 : Int) = (69526253207538763338729485187909 : Int) * 5034145872028573805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F00LogValue.hi) - (1 : Rat))) = N3.frac (69526253207538763338729485187909) (381731167049377115277193379840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (189242895510000000 : Int) * (1655676368343 : Int) * (8648596753462450267998912512 : Int) = (2447851484161801725311953125 : Int) * 1006829174405714761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G027082Y * q11EdgeS002G027082F00AtanValue.hi) = N3.frac (2447851484161801725311953125) (8648596753462450267998912512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (381731167049377115277193379840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8648596753462450267998912512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((69526253207538763338729485187909 : Int) * 8648596753462450267998912512 + (2447851484161801725311953125 : Int) * 381731167049377115277193379840000) * (11070203844431936343038608015360000 : Int) = (5149511242745730345222455070449361 : Int) * 381731167049377115277193379840000 * 8648596753462450267998912512 := rfl
  have hBridge77 : ((q11EdgeS002G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F00AtanValue.hi)) = N3.frac (5149511242745730345222455070449361) (11070203844431936343038608015360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11070203844431936343038608015360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (511458286431 : Int) * 11070203844431936343038608015360000 ≤ (5149511242712857598860183880215383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11000014065452569158764236225118208 rfl
  have hInt80 : (5149511242712857598860183880215383 : Int) * 1099511627776 < ((511458286431 : Int)+1) * 11070203844431936343038608015360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70189778979367184274371790241791 rfl
  have hBridge81 : (rdn ((q11EdgeS002G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F00AtanValue.lo))) = N3.frac (511458286431) 1099511627776 := root129_rdn_cert (511458286431 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11070203844431936343038608015360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((511458286436 : Int)-1) * 11070203844431936343038608015360000 < (5149511242745730345222455070449361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2863165549973202753119909247451135 rfl
  have hInt84 : (5149511242745730345222455070449361 : Int) * 1099511627776 ≤ (511458286436 : Int) * 11070203844431936343038608015360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8207038294458733589918698767908864 rfl
  have hBridge85 : (rup ((q11EdgeS002G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F00AtanValue.hi))) = N3.frac (511458286436) 1099511627776 := root129_rup_cert (511458286436 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G027082F00.g.lo = N3.frac (511458286431) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (511458286431 : Int) * 1099511627776 = (511458286431 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F00AtanValue.lo))) = q11EdgeS002G027082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G027082F00.g.hi = N3.frac (127864571609) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (511458286436 : Int) * 274877906944 = (127864571609 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G027082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082F00AtanValue.hi))) = q11EdgeS002G027082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G027082F00.l.lo = N3.frac (2337655617699) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2337655617699 : Int) * 2199023255552 = (2337655617699 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F00LogValue.lo) = q11EdgeS002G027082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G027082F00.l.hi = N3.frac (2337655617701) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2337655617701 : Int) * 2199023255552 = (2337655617701 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082F00LogValue.hi) = q11EdgeS002G027082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G027082F00.a.lo = N3.frac (1655676368341) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1655676368341 : Int) * 1099511627776 = (1655676368341 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G027082F00AtanValue.lo = q11EdgeS002G027082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G027082F00.a.hi = N3.frac (1655676368343) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1655676368343 : Int) * 1099511627776 = (1655676368343 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G027082F00AtanValue.hi = q11EdgeS002G027082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G027082F00_exact : edge (q11EdgeS002G027082X + frequencyEdge 0) q11EdgeS002G027082Y = q11EdgeS002G027082F00 := by
  rw [q11EdgeS002G027082F00U_exact]
  exact q11EdgeS002G027082F00AtU_exact

end Li2Lean.P0.Q11Data
end
