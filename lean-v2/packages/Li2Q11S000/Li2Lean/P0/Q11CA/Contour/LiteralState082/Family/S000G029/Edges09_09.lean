/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G029.Coordinates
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
def q11EdgeS000G029082F00U : Rat := ((14532895698711730375509 : Rat) / 5002560602377731205000)
def q11EdgeS000G029082F00LogArgument : Rat := ((211272197664279214889950401447986182147009081 : Rat) / 25025612580461848892700651683230752025000000)
def q11EdgeS000G029082F00AtanArgument : Rat := ((14532895698711730375509 : Rat) / 259114404550000000000)
theorem q11EdgeS000G029082F00U_exact : q11EdgeS000G029082X + frequencyEdge 0 = q11EdgeS000G029082F00U := by
  have hBridge1 : q11EdgeS000G029082X = N3.frac (12031615397522864773009) (5002560602377731205000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031615397522864773009 : Int) * 2 + (1 : Int) * 5002560602377731205000) * (5002560602377731205000 : Int) = (14532895698711730375509 : Int) * 5002560602377731205000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G029082X + frequencyEdge 0) = N3.frac (14532895698711730375509) (5002560602377731205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G029082F00U = N3.frac (14532895698711730375509) (5002560602377731205000) := rfl
  have hInt9 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14532895698711730375509 : Int) * 5002560602377731205000 = (14532895698711730375509 : Int) * 5002560602377731205000 := rfl
  have hBridge12 : (q11EdgeS000G029082X + frequencyEdge 0) = q11EdgeS000G029082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G029082F00LogArgument_exact : q11EdgeS000G029082F00U ^ 2 + q11EdgeS000G029082Y ^ 2 = q11EdgeS000G029082F00LogArgument := by
  have hBridge1 : q11EdgeS000G029082F00U = N3.frac (14532895698711730375509) (5002560602377731205000) := rfl
  have hInt2 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14532895698711730375509 : Int) * (14532895698711730375509 : Int) * (25025612580461848892700651683230752025000000 : Int) = (211205057389633913829247901447986182147009081 : Int) * 5002560602377731205000 * 5002560602377731205000 := rfl
  have hBridge6 : (q11EdgeS000G029082F00U * q11EdgeS000G029082F00U) = N3.frac (211205057389633913829247901447986182147009081) (25025612580461848892700651683230752025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F00U ^ 2) = (q11EdgeS000G029082F00U * q11EdgeS000G029082F00U) := pow_two q11EdgeS000G029082F00U
  have hBridge8 : (q11EdgeS000G029082F00U ^ 2) = N3.frac (211205057389633913829247901447986182147009081) (25025612580461848892700651683230752025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
  have hInt10 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001024503218473955708026067329230081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51822880910000000 : Int) * (51822880910000000 : Int) * (1001024503218473955708026067329230081 : Int) = (2685610985812042428100000000000000 : Int) * 1000512120475546241 * 1000512120475546241 := rfl
  have hBridge14 : (q11EdgeS000G029082Y * q11EdgeS000G029082Y) = N3.frac (2685610985812042428100000000000000) (1001024503218473955708026067329230081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G029082Y ^ 2) = (q11EdgeS000G029082Y * q11EdgeS000G029082Y) := pow_two q11EdgeS000G029082Y
  have hBridge16 : (q11EdgeS000G029082Y ^ 2) = N3.frac (2685610985812042428100000000000000) (1001024503218473955708026067329230081) := hBridge15.trans hBridge14
  have hInt17 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1001024503218473955708026067329230081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((211205057389633913829247901447986182147009081 : Int) * 1001024503218473955708026067329230081 + (2685610985812042428100000000000000 : Int) * 25025612580461848892700651683230752025000000) * (25025612580461848892700651683230752025000000 : Int) = (211272197664279214889950401447986182147009081 : Int) * 25025612580461848892700651683230752025000000 * 1001024503218473955708026067329230081 := rfl
  have hBridge21 : ((q11EdgeS000G029082F00U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = N3.frac (211272197664279214889950401447986182147009081) (25025612580461848892700651683230752025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G029082F00LogArgument = N3.frac (211272197664279214889950401447986182147009081) (25025612580461848892700651683230752025000000) := rfl
  have hInt23 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211272197664279214889950401447986182147009081 : Int) * 25025612580461848892700651683230752025000000 = (211272197664279214889950401447986182147009081 : Int) * 25025612580461848892700651683230752025000000 := rfl
  have hBridge26 : ((q11EdgeS000G029082F00U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = q11EdgeS000G029082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G029082F00AtanArgument_exact : q11EdgeS000G029082F00U / q11EdgeS000G029082Y = q11EdgeS000G029082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G029082F00U = N3.frac (14532895698711730375509) (5002560602377731205000) := rfl
  have hBridge2 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51822880910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14532895698711730375509 : Int) * 1000512120475546241 * (259114404550000000000 : Int) = (14532895698711730375509 : Int) * 5002560602377731205000 * (51822880910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G029082F00U / q11EdgeS000G029082Y) = N3.frac (14532895698711730375509) (259114404550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G029082F00AtanArgument = N3.frac (14532895698711730375509) (259114404550000000000) := rfl
  have hInt10 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14532895698711730375509 : Int) * 259114404550000000000 = (14532895698711730375509 : Int) * 259114404550000000000 := rfl
  have hBridge13 : (q11EdgeS000G029082F00U / q11EdgeS000G029082Y) = q11EdgeS000G029082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G029082F00LogK : Int := 3
def q11EdgeS000G029082F00LogDown : Rat := ((580146233211 : Rat) / 549755813888)
def q11EdgeS000G029082F00LogUp : Rat := ((1160292466423 : Rat) / 1099511627776)
def q11EdgeS000G029082F00LogY : Rat := ((30390419323 : Rat) / 1129902047099)
theorem q11EdgeS000G029082F00LogK_exact : logRed q11EdgeS000G029082F00LogArgument = q11EdgeS000G029082F00LogK := by
  have hBridge1 : q11EdgeS000G029082F00LogArgument = N3.frac (211272197664279214889950401447986182147009081) (25025612580461848892700651683230752025000000) := rfl
  have hInt2 : (25025612580461848892700651683230752025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2871280873742736501405178725458847737285321 : Int) * 211272197664279214889950401447986182147009081 + (-24240038814500201253288312858777538986413539 : Int) * 25025612580461848892700651683230752025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G029082F00LogArgument.num = (211272197664279214889950401447986182147009081 : Int) ∧ q11EdgeS000G029082F00LogArgument.den = (25025612580461848892700651683230752025000000 : Nat) := N3.canonical hInt2 (2871280873742736501405178725458847737285321) (-24240038814500201253288312858777538986413539) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211272197664279214889950401447986182147009081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211272197664279214889950401447986182147009081 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211272197664279214889950401447986182147009081 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25025612580461848892700651683230752025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25025612580461848892700651683230752025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25025612580461848892700651683230752025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (200204900643694791141605213465846016200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211272197664279214889950401447986182147009081 : Int) * 1 * (200204900643694791141605213465846016200000000 : Int) = (211272197664279214889950401447986182147009081 : Int) * 25025612580461848892700651683230752025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G029082F00LogArgument / pow2z (3 : Int)) = N3.frac (211272197664279214889950401447986182147009081) (200204900643694791141605213465846016200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (200204900643694791141605213465846016200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200204900643694791141605213465846016199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211272197664279214889950401447986182147009081 : Int) * 3 ≤ (4 : Int) * 200204900643694791141605213465846016200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167003009581941519896569649519425518358972757 rfl
  have hBridge42 : (q11EdgeS000G029082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (200204900643694791141605213465846016200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200204900643694791141605213465846016199999999 rfl
  have hInt45 : (2 : Int) * 200204900643694791141605213465846016200000000 ≤ (211272197664279214889950401447986182147009081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233406791705448062386640777412266514041027243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G029082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G029082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G029082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211272197664279214889950401447986182147009081 : Int) - (Nat.log2 25025612580461848892700651683230752025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G029082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G029082F00LogDown_exact : rdn (q11EdgeS000G029082F00LogArgument / pow2z q11EdgeS000G029082F00LogK) = q11EdgeS000G029082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G029082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G029082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F00LogArgument = N3.frac (211272197664279214889950401447986182147009081) (25025612580461848892700651683230752025000000) := rfl
  have hInt10 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200204900643694791141605213465846016200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211272197664279214889950401447986182147009081 : Int) * 1 * (200204900643694791141605213465846016200000000 : Int) = (211272197664279214889950401447986182147009081 : Int) * 25025612580461848892700651683230752025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F00LogArgument / pow2z q11EdgeS000G029082F00LogK) = N3.frac (211272197664279214889950401447986182147009081) (200204900643694791141605213465846016200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200204900643694791141605213465846016200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160292466422 : Int) * 200204900643694791141605213465846016200000000 ≤ (211272197664279214889950401447986182147009081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20380096725392407479673534052617143763833856 rfl
  have hInt18 : (211272197664279214889950401447986182147009081 : Int) * 1099511627776 < ((1160292466422 : Int)+1) * 200204900643694791141605213465846016200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179824803918302383661931679413228872436166143 rfl
  have hBridge19 : (rdn (q11EdgeS000G029082F00LogArgument / pow2z q11EdgeS000G029082F00LogK)) = N3.frac (1160292466422) 1099511627776 := root129_rdn_cert (1160292466422 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082F00LogDown = N3.frac (580146233211) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160292466422 : Int) * 549755813888 = (580146233211 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G029082F00LogArgument / pow2z q11EdgeS000G029082F00LogK)) = q11EdgeS000G029082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082F00LogUp_exact : rup (q11EdgeS000G029082F00LogArgument / pow2z q11EdgeS000G029082F00LogK) = q11EdgeS000G029082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G029082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G029082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F00LogArgument = N3.frac (211272197664279214889950401447986182147009081) (25025612580461848892700651683230752025000000) := rfl
  have hInt10 : (25025612580461848892700651683230752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200204900643694791141605213465846016200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211272197664279214889950401447986182147009081 : Int) * 1 * (200204900643694791141605213465846016200000000 : Int) = (211272197664279214889950401447986182147009081 : Int) * 25025612580461848892700651683230752025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F00LogArgument / pow2z q11EdgeS000G029082F00LogK) = N3.frac (211272197664279214889950401447986182147009081) (200204900643694791141605213465846016200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200204900643694791141605213465846016200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160292466423 : Int)-1) * 200204900643694791141605213465846016200000000 < (211272197664279214889950401447986182147009081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20380096725392407479673534052617143763833855 rfl
  have hInt18 : (211272197664279214889950401447986182147009081 : Int) * 1099511627776 ≤ (1160292466423 : Int) * 200204900643694791141605213465846016200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179824803918302383661931679413228872436166144 rfl
  have hBridge19 : (rup (q11EdgeS000G029082F00LogArgument / pow2z q11EdgeS000G029082F00LogK)) = N3.frac (1160292466423) 1099511627776 := root129_rup_cert (1160292466423 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082F00LogUp = N3.frac (1160292466423) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160292466423 : Int) * 1099511627776 = (1160292466423 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G029082F00LogArgument / pow2z q11EdgeS000G029082F00LogK)) = q11EdgeS000G029082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082F00LogY_exact : logCoordinate q11EdgeS000G029082F00LogDown = q11EdgeS000G029082F00LogY := by
  have hBridge1 : q11EdgeS000G029082F00LogDown = N3.frac (580146233211) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((580146233211 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (30390419323 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G029082F00LogDown - (1 : Rat)) = N3.frac (30390419323) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((580146233211 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1129902047099 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G029082F00LogDown + (1 : Rat)) = N3.frac (1129902047099) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30390419323 : Int) * 549755813888 * (1129902047099 : Int) = (30390419323 : Int) * 549755813888 * (1129902047099 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G029082F00LogDown - (1 : Rat)) / (q11EdgeS000G029082F00LogDown + (1 : Rat))) = N3.frac (30390419323) (1129902047099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G029082F00LogDown = ((q11EdgeS000G029082F00LogDown - (1 : Rat)) / (q11EdgeS000G029082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G029082F00LogDown = N3.frac (30390419323) (1129902047099) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G029082F00LogY = N3.frac (30390419323) (1129902047099) := rfl
  have hInt23 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30390419323 : Int) * 1129902047099 = (30390419323 : Int) * 1129902047099 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G029082F00LogDown = q11EdgeS000G029082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G029082F00LogH0 : Rat := ((152659989249244097446063261799818473465406603611519487001754531449594320787612222780655322010723130271590944850631142718524 : Rat) / 152623169606418641877690978029939532171363636994162457245540354406557710487622955005299834429560182286325132054791959055045)
def q11EdgeS000G029082F00LogH1 : Rat := ((39866323477915818094694853925434943452158914282346388883498276750563314332056178726650541552430351 : Rat) / 119547053814578587094204866472187191591589701238498045176823470639302327554662936435095809739644045)
def q11EdgeS000G029082F00LogH2 : Rat := ((18737505081888001852388965418436347066062587383125463193733504399510076384 : Rat) / 93639112020804951136094015168766215582840332589690049367668136461474033045)
def q11EdgeS000G029082F00LogH3 : Rat := ((2096776246458224551408062995343568148662372166395 : Rat) / 14669175057454371274068377436067242929193824444409)
def q11EdgeS000G029082F00LogH4 : Rat := ((1277434290427569900316252 : Rat) / 11490107724346597328842209)
def q11EdgeS000G029082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082F00LogP1 : Rat := ((923577586627771778329 : Rat) / 1276678636038510814315801)
def q11EdgeS000G029082F00LogP2 : Rat := ((852995558521179283570147273254355114032241 : Rat) / 1629908339717152363785375270674138103243758271601)
def q11EdgeS000G029082F00LogP3 : Rat := ((787807579343199031272505388553805185951968678030321514411105289 : Rat) / 2080869156017887803024311448194804790729785168659778874837069699143867401)
def q11EdgeS000G029082F00LogP4 : Rat := ((727601422856858591885543856606246216331457746687745484869275004491940322461987482081 : Rat) / 2656601195879524157648997032715270924257548916411067670596077125317829501214731920779906883103201)
def q11EdgeS000G029082F00LogP5 : Rat := ((671996366149070320978570609223997749090065683502494342841053726726930531138358814842291821595726391622649 : Rat) / 3391625991253747597282021733998656270474747488759165716567563431256838010836065666784440765101337384140558490106487979001)
def q11EdgeS000G029082F00LogP6 : Rat := ((620640782070590837001661093908441281227078558199637425859574533539352689354061242322236873236962025212458749720782650643773521 : Rat) / 4330016444466596691164106394869558902733787169894173360634206536664003163539228509094568752057733763395404718639021612898977633122662427070494801)
theorem q11EdgeS000G029082F00LogH6_exact : hsum (q11EdgeS000G029082F00LogY ^ 2) 6 0 = q11EdgeS000G029082F00LogH6 := by
  have hBridge1 : q11EdgeS000G029082F00LogY = N3.frac (30390419323) (1129902047099) := rfl
  have hInt2 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30390419323 : Int) * (30390419323 : Int) * (1276678636038510814315801 : Int) = (923577586627771778329 : Int) * 1129902047099 * 1129902047099 := rfl
  have hBridge6 : (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogY) = N3.frac (923577586627771778329) (1276678636038510814315801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F00LogY ^ 2) = (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogY) := pow_two q11EdgeS000G029082F00LogY
  have hBridge8 : (q11EdgeS000G029082F00LogY ^ 2) = N3.frac (923577586627771778329) (1276678636038510814315801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G029082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G029082F00LogH5_exact : hsum (q11EdgeS000G029082F00LogY ^ 2) 5 1 = q11EdgeS000G029082F00LogH5 := by
  have hBridge1 : q11EdgeS000G029082F00LogY = N3.frac (30390419323) (1129902047099) := rfl
  have hInt2 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30390419323 : Int) * (30390419323 : Int) * (1276678636038510814315801 : Int) = (923577586627771778329 : Int) * 1129902047099 * 1129902047099 := rfl
  have hBridge6 : (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogY) = N3.frac (923577586627771778329) (1276678636038510814315801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F00LogY ^ 2) = (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogY) := pow_two q11EdgeS000G029082F00LogY
  have hBridge8 : (q11EdgeS000G029082F00LogY ^ 2) = N3.frac (923577586627771778329) (1276678636038510814315801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (923577586627771778329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1276678636038510814315801 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G029082F00LogY ^ 2) * q11EdgeS000G029082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082F00LogY ^ 2) * q11EdgeS000G029082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082F00LogY ^ 2) * q11EdgeS000G029082F00LogH6)) = q11EdgeS000G029082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F00LogY ^ 2) 5 0 q11EdgeS000G029082F00LogH6 q11EdgeS000G029082F00LogH5 q11EdgeS000G029082F00LogH6_exact hBridge32
theorem q11EdgeS000G029082F00LogH4_exact : hsum (q11EdgeS000G029082F00LogY ^ 2) 4 2 = q11EdgeS000G029082F00LogH4 := by
  have hBridge1 : q11EdgeS000G029082F00LogY = N3.frac (30390419323) (1129902047099) := rfl
  have hInt2 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30390419323 : Int) * (30390419323 : Int) * (1276678636038510814315801 : Int) = (923577586627771778329 : Int) * 1129902047099 * 1129902047099 := rfl
  have hBridge6 : (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogY) = N3.frac (923577586627771778329) (1276678636038510814315801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F00LogY ^ 2) = (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogY) := pow_two q11EdgeS000G029082F00LogY
  have hBridge8 : (q11EdgeS000G029082F00LogY ^ 2) = N3.frac (923577586627771778329) (1276678636038510814315801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F00LogH4 = N3.frac (1277434290427569900316252) (11490107724346597328842209) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (923577586627771778329 : Int) * (1 : Int) * (1276678636038510814315801 : Int) = (83961598784342888939 : Int) * 1276678636038510814315801 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G029082F00LogY ^ 2) * q11EdgeS000G029082F00LogH5) = N3.frac (83961598784342888939) (1276678636038510814315801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11490107724346597328842209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1276678636038510814315801 + (83961598784342888939 : Int) * 9) * (11490107724346597328842209 : Int) = (1277434290427569900316252 : Int) * 9 * 1276678636038510814315801 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082F00LogY ^ 2) * q11EdgeS000G029082F00LogH5)) = N3.frac (1277434290427569900316252) (11490107724346597328842209) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11490107724346597328842209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11490107724346597328842209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1277434290427569900316252 : Int) * 11490107724346597328842209 = (1277434290427569900316252 : Int) * 11490107724346597328842209 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082F00LogY ^ 2) * q11EdgeS000G029082F00LogH5)) = q11EdgeS000G029082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F00LogY ^ 2) 4 1 q11EdgeS000G029082F00LogH5 q11EdgeS000G029082F00LogH4 q11EdgeS000G029082F00LogH5_exact hBridge32
theorem q11EdgeS000G029082F00LogH3_exact : hsum (q11EdgeS000G029082F00LogY ^ 2) 3 3 = q11EdgeS000G029082F00LogH3 := by
  have hBridge1 : q11EdgeS000G029082F00LogY = N3.frac (30390419323) (1129902047099) := rfl
  have hInt2 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30390419323 : Int) * (30390419323 : Int) * (1276678636038510814315801 : Int) = (923577586627771778329 : Int) * 1129902047099 * 1129902047099 := rfl
  have hBridge6 : (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogY) = N3.frac (923577586627771778329) (1276678636038510814315801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F00LogY ^ 2) = (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogY) := pow_two q11EdgeS000G029082F00LogY
  have hBridge8 : (q11EdgeS000G029082F00LogY ^ 2) = N3.frac (923577586627771778329) (1276678636038510814315801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F00LogH3 = N3.frac (2096776246458224551408062995343568148662372166395) (14669175057454371274068377436067242929193824444409) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F00LogH4 = N3.frac (1277434290427569900316252) (11490107724346597328842209) := rfl
  have hInt19 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11490107724346597328842209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14669175057454371274068377436067242929193824444409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (923577586627771778329 : Int) * (1277434290427569900316252 : Int) * (14669175057454371274068377436067242929193824444409 : Int) = (1179809679028655112580504476819158777540102908 : Int) * 1276678636038510814315801 * 11490107724346597328842209 := rfl
  have hBridge23 : ((q11EdgeS000G029082F00LogY ^ 2) * q11EdgeS000G029082F00LogH4) = N3.frac (1179809679028655112580504476819158777540102908) (14669175057454371274068377436067242929193824444409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14669175057454371274068377436067242929193824444409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14669175057454371274068377436067242929193824444409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14669175057454371274068377436067242929193824444409 + (1179809679028655112580504476819158777540102908 : Int) * 7) * (14669175057454371274068377436067242929193824444409 : Int) = (2096776246458224551408062995343568148662372166395 : Int) * 7 * 14669175057454371274068377436067242929193824444409 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082F00LogY ^ 2) * q11EdgeS000G029082F00LogH4)) = N3.frac (2096776246458224551408062995343568148662372166395) (14669175057454371274068377436067242929193824444409) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14669175057454371274068377436067242929193824444409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14669175057454371274068377436067242929193824444409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2096776246458224551408062995343568148662372166395 : Int) * 14669175057454371274068377436067242929193824444409 = (2096776246458224551408062995343568148662372166395 : Int) * 14669175057454371274068377436067242929193824444409 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082F00LogY ^ 2) * q11EdgeS000G029082F00LogH4)) = q11EdgeS000G029082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F00LogY ^ 2) 3 2 q11EdgeS000G029082F00LogH4 q11EdgeS000G029082F00LogH3 q11EdgeS000G029082F00LogH4_exact hBridge32
theorem q11EdgeS000G029082F00LogH2_exact : hsum (q11EdgeS000G029082F00LogY ^ 2) 2 4 = q11EdgeS000G029082F00LogH2 := by
  have hBridge1 : q11EdgeS000G029082F00LogY = N3.frac (30390419323) (1129902047099) := rfl
  have hInt2 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30390419323 : Int) * (30390419323 : Int) * (1276678636038510814315801 : Int) = (923577586627771778329 : Int) * 1129902047099 * 1129902047099 := rfl
  have hBridge6 : (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogY) = N3.frac (923577586627771778329) (1276678636038510814315801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F00LogY ^ 2) = (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogY) := pow_two q11EdgeS000G029082F00LogY
  have hBridge8 : (q11EdgeS000G029082F00LogY ^ 2) = N3.frac (923577586627771778329) (1276678636038510814315801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F00LogH2 = N3.frac (18737505081888001852388965418436347066062587383125463193733504399510076384) (93639112020804951136094015168766215582840332589690049367668136461474033045) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F00LogH3 = N3.frac (2096776246458224551408062995343568148662372166395) (14669175057454371274068377436067242929193824444409) := rfl
  have hInt19 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14669175057454371274068377436067242929193824444409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18727822404160990227218803033753243116568066517938009873533627292294806609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (923577586627771778329 : Int) * (2096776246458224551408062995343568148662372166395 : Int) * (18727822404160990227218803033753243116568066517938009873533627292294806609 : Int) = (1936535545402325034032476936620789898904173037490664039975421443053955 : Int) * 1276678636038510814315801 * 14669175057454371274068377436067242929193824444409 := rfl
  have hBridge23 : ((q11EdgeS000G029082F00LogY ^ 2) * q11EdgeS000G029082F00LogH3) = N3.frac (1936535545402325034032476936620789898904173037490664039975421443053955) (18727822404160990227218803033753243116568066517938009873533627292294806609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18727822404160990227218803033753243116568066517938009873533627292294806609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93639112020804951136094015168766215582840332589690049367668136461474033045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18727822404160990227218803033753243116568066517938009873533627292294806609 + (1936535545402325034032476936620789898904173037490664039975421443053955 : Int) * 5) * (93639112020804951136094015168766215582840332589690049367668136461474033045 : Int) = (18737505081888001852388965418436347066062587383125463193733504399510076384 : Int) * 5 * 18727822404160990227218803033753243116568066517938009873533627292294806609 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082F00LogY ^ 2) * q11EdgeS000G029082F00LogH3)) = N3.frac (18737505081888001852388965418436347066062587383125463193733504399510076384) (93639112020804951136094015168766215582840332589690049367668136461474033045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93639112020804951136094015168766215582840332589690049367668136461474033045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93639112020804951136094015168766215582840332589690049367668136461474033045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18737505081888001852388965418436347066062587383125463193733504399510076384 : Int) * 93639112020804951136094015168766215582840332589690049367668136461474033045 = (18737505081888001852388965418436347066062587383125463193733504399510076384 : Int) * 93639112020804951136094015168766215582840332589690049367668136461474033045 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082F00LogY ^ 2) * q11EdgeS000G029082F00LogH3)) = q11EdgeS000G029082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F00LogY ^ 2) 2 3 q11EdgeS000G029082F00LogH3 q11EdgeS000G029082F00LogH2 q11EdgeS000G029082F00LogH3_exact hBridge32
theorem q11EdgeS000G029082F00LogH1_exact : hsum (q11EdgeS000G029082F00LogY ^ 2) 1 5 = q11EdgeS000G029082F00LogH1 := by
  have hBridge1 : q11EdgeS000G029082F00LogY = N3.frac (30390419323) (1129902047099) := rfl
  have hInt2 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30390419323 : Int) * (30390419323 : Int) * (1276678636038510814315801 : Int) = (923577586627771778329 : Int) * 1129902047099 * 1129902047099 := rfl
  have hBridge6 : (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogY) = N3.frac (923577586627771778329) (1276678636038510814315801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F00LogY ^ 2) = (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogY) := pow_two q11EdgeS000G029082F00LogY
  have hBridge8 : (q11EdgeS000G029082F00LogY ^ 2) = N3.frac (923577586627771778329) (1276678636038510814315801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F00LogH1 = N3.frac (39866323477915818094694853925434943452158914282346388883498276750563314332056178726650541552430351) (119547053814578587094204866472187191591589701238498045176823470639302327554662936435095809739644045) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F00LogH2 = N3.frac (18737505081888001852388965418436347066062587383125463193733504399510076384) (93639112020804951136094015168766215582840332589690049367668136461474033045) := rfl
  have hInt19 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93639112020804951136094015168766215582840332589690049367668136461474033045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119547053814578587094204866472187191591589701238498045176823470639302327554662936435095809739644045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (923577586627771778329 : Int) * (18737505081888001852388965418436347066062587383125463193733504399510076384 : Int) * (119547053814578587094204866472187191591589701238498045176823470639302327554662936435095809739644045 : Int) = (17305539722955729959898434705879588295680536180373824557119870795871813835199914951938305882336 : Int) * 1276678636038510814315801 * 93639112020804951136094015168766215582840332589690049367668136461474033045 := rfl
  have hBridge23 : ((q11EdgeS000G029082F00LogY ^ 2) * q11EdgeS000G029082F00LogH2) = N3.frac (17305539722955729959898434705879588295680536180373824557119870795871813835199914951938305882336) (119547053814578587094204866472187191591589701238498045176823470639302327554662936435095809739644045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119547053814578587094204866472187191591589701238498045176823470639302327554662936435095809739644045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (119547053814578587094204866472187191591589701238498045176823470639302327554662936435095809739644045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 119547053814578587094204866472187191591589701238498045176823470639302327554662936435095809739644045 + (17305539722955729959898434705879588295680536180373824557119870795871813835199914951938305882336 : Int) * 3) * (119547053814578587094204866472187191591589701238498045176823470639302327554662936435095809739644045 : Int) = (39866323477915818094694853925434943452158914282346388883498276750563314332056178726650541552430351 : Int) * 3 * 119547053814578587094204866472187191591589701238498045176823470639302327554662936435095809739644045 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082F00LogY ^ 2) * q11EdgeS000G029082F00LogH2)) = N3.frac (39866323477915818094694853925434943452158914282346388883498276750563314332056178726650541552430351) (119547053814578587094204866472187191591589701238498045176823470639302327554662936435095809739644045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119547053814578587094204866472187191591589701238498045176823470639302327554662936435095809739644045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119547053814578587094204866472187191591589701238498045176823470639302327554662936435095809739644045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39866323477915818094694853925434943452158914282346388883498276750563314332056178726650541552430351 : Int) * 119547053814578587094204866472187191591589701238498045176823470639302327554662936435095809739644045 = (39866323477915818094694853925434943452158914282346388883498276750563314332056178726650541552430351 : Int) * 119547053814578587094204866472187191591589701238498045176823470639302327554662936435095809739644045 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082F00LogY ^ 2) * q11EdgeS000G029082F00LogH2)) = q11EdgeS000G029082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F00LogY ^ 2) 1 4 q11EdgeS000G029082F00LogH2 q11EdgeS000G029082F00LogH1 q11EdgeS000G029082F00LogH2_exact hBridge32
theorem q11EdgeS000G029082F00LogH0_exact : hsum (q11EdgeS000G029082F00LogY ^ 2) 0 6 = q11EdgeS000G029082F00LogH0 := by
  have hBridge1 : q11EdgeS000G029082F00LogY = N3.frac (30390419323) (1129902047099) := rfl
  have hInt2 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30390419323 : Int) * (30390419323 : Int) * (1276678636038510814315801 : Int) = (923577586627771778329 : Int) * 1129902047099 * 1129902047099 := rfl
  have hBridge6 : (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogY) = N3.frac (923577586627771778329) (1276678636038510814315801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F00LogY ^ 2) = (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogY) := pow_two q11EdgeS000G029082F00LogY
  have hBridge8 : (q11EdgeS000G029082F00LogY ^ 2) = N3.frac (923577586627771778329) (1276678636038510814315801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082F00LogH0 = N3.frac (152659989249244097446063261799818473465406603611519487001754531449594320787612222780655322010723130271590944850631142718524) (152623169606418641877690978029939532171363636994162457245540354406557710487622955005299834429560182286325132054791959055045) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082F00LogH1 = N3.frac (39866323477915818094694853925434943452158914282346388883498276750563314332056178726650541552430351) (119547053814578587094204866472187191591589701238498045176823470639302327554662936435095809739644045) := rfl
  have hInt19 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (119547053814578587094204866472187191591589701238498045176823470639302327554662936435095809739644045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (152623169606418641877690978029939532171363636994162457245540354406557710487622955005299834429560182286325132054791959055045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (923577586627771778329 : Int) * (39866323477915818094694853925434943452158914282346388883498276750563314332056178726650541552430351 : Int) * (152623169606418641877690978029939532171363636994162457245540354406557710487622955005299834429560182286325132054791959055045 : Int) = (36819642825455568372283769878941294042966617357029756214177043036610299989267775355487581162947985265812795839183663479 : Int) * 1276678636038510814315801 * 119547053814578587094204866472187191591589701238498045176823470639302327554662936435095809739644045 := rfl
  have hBridge23 : ((q11EdgeS000G029082F00LogY ^ 2) * q11EdgeS000G029082F00LogH1) = N3.frac (36819642825455568372283769878941294042966617357029756214177043036610299989267775355487581162947985265812795839183663479) (152623169606418641877690978029939532171363636994162457245540354406557710487622955005299834429560182286325132054791959055045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (152623169606418641877690978029939532171363636994162457245540354406557710487622955005299834429560182286325132054791959055045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (152623169606418641877690978029939532171363636994162457245540354406557710487622955005299834429560182286325132054791959055045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 152623169606418641877690978029939532171363636994162457245540354406557710487622955005299834429560182286325132054791959055045 + (36819642825455568372283769878941294042966617357029756214177043036610299989267775355487581162947985265812795839183663479 : Int) * 1) * (152623169606418641877690978029939532171363636994162457245540354406557710487622955005299834429560182286325132054791959055045 : Int) = (152659989249244097446063261799818473465406603611519487001754531449594320787612222780655322010723130271590944850631142718524 : Int) * 1 * 152623169606418641877690978029939532171363636994162457245540354406557710487622955005299834429560182286325132054791959055045 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082F00LogY ^ 2) * q11EdgeS000G029082F00LogH1)) = N3.frac (152659989249244097446063261799818473465406603611519487001754531449594320787612222780655322010723130271590944850631142718524) (152623169606418641877690978029939532171363636994162457245540354406557710487622955005299834429560182286325132054791959055045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (152623169606418641877690978029939532171363636994162457245540354406557710487622955005299834429560182286325132054791959055045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (152623169606418641877690978029939532171363636994162457245540354406557710487622955005299834429560182286325132054791959055045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152659989249244097446063261799818473465406603611519487001754531449594320787612222780655322010723130271590944850631142718524 : Int) * 152623169606418641877690978029939532171363636994162457245540354406557710487622955005299834429560182286325132054791959055045 = (152659989249244097446063261799818473465406603611519487001754531449594320787612222780655322010723130271590944850631142718524 : Int) * 152623169606418641877690978029939532171363636994162457245540354406557710487622955005299834429560182286325132054791959055045 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082F00LogY ^ 2) * q11EdgeS000G029082F00LogH1)) = q11EdgeS000G029082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082F00LogY ^ 2) 0 5 q11EdgeS000G029082F00LogH1 q11EdgeS000G029082F00LogH0 q11EdgeS000G029082F00LogH1_exact hBridge32
theorem q11EdgeS000G029082F00LogP0_exact : (q11EdgeS000G029082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G029082F00LogP0 := by
  have hBridge1 : q11EdgeS000G029082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G029082F00LogP1_exact : (q11EdgeS000G029082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G029082F00LogP1 := by
  have hBridge1 : q11EdgeS000G029082F00LogP1 = N3.frac (923577586627771778329) (1276678636038510814315801) := rfl
  have hBridge2 : q11EdgeS000G029082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082F00LogY = N3.frac (30390419323) (1129902047099) := rfl
  have hInt4 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30390419323 : Int) * (30390419323 : Int) * (1276678636038510814315801 : Int) = (923577586627771778329 : Int) * 1129902047099 * 1129902047099 := rfl
  have hBridge8 : (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogY) = N3.frac (923577586627771778329) (1276678636038510814315801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F00LogY ^ 2) = (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogY) := pow_two q11EdgeS000G029082F00LogY
  have hBridge10 : (q11EdgeS000G029082F00LogY ^ 2) = N3.frac (923577586627771778329) (1276678636038510814315801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (923577586627771778329 : Int) * (1276678636038510814315801 : Int) = (923577586627771778329 : Int) * 1 * 1276678636038510814315801 := rfl
  have hBridge15 : (q11EdgeS000G029082F00LogP0 * (q11EdgeS000G029082F00LogY ^ 2)) = N3.frac (923577586627771778329) (1276678636038510814315801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (923577586627771778329 : Int) * 1276678636038510814315801 = (923577586627771778329 : Int) * 1276678636038510814315801 := rfl
  have hBridge19 : (q11EdgeS000G029082F00LogP0 * (q11EdgeS000G029082F00LogY ^ 2)) = q11EdgeS000G029082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F00LogY ^ 2) 0 q11EdgeS000G029082F00LogP0 q11EdgeS000G029082F00LogP1 q11EdgeS000G029082F00LogP0_exact hBridge19
theorem q11EdgeS000G029082F00LogP2_exact : (q11EdgeS000G029082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G029082F00LogP2 := by
  have hBridge1 : q11EdgeS000G029082F00LogP2 = N3.frac (852995558521179283570147273254355114032241) (1629908339717152363785375270674138103243758271601) := rfl
  have hBridge2 : q11EdgeS000G029082F00LogP1 = N3.frac (923577586627771778329) (1276678636038510814315801) := rfl
  have hBridge3 : q11EdgeS000G029082F00LogY = N3.frac (30390419323) (1129902047099) := rfl
  have hInt4 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30390419323 : Int) * (30390419323 : Int) * (1276678636038510814315801 : Int) = (923577586627771778329 : Int) * 1129902047099 * 1129902047099 := rfl
  have hBridge8 : (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogY) = N3.frac (923577586627771778329) (1276678636038510814315801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F00LogY ^ 2) = (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogY) := pow_two q11EdgeS000G029082F00LogY
  have hBridge10 : (q11EdgeS000G029082F00LogY ^ 2) = N3.frac (923577586627771778329) (1276678636038510814315801) := hBridge9.trans hBridge8
  have hInt11 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1629908339717152363785375270674138103243758271601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (923577586627771778329 : Int) * (923577586627771778329 : Int) * (1629908339717152363785375270674138103243758271601 : Int) = (852995558521179283570147273254355114032241 : Int) * 1276678636038510814315801 * 1276678636038510814315801 := rfl
  have hBridge15 : (q11EdgeS000G029082F00LogP1 * (q11EdgeS000G029082F00LogY ^ 2)) = N3.frac (852995558521179283570147273254355114032241) (1629908339717152363785375270674138103243758271601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1629908339717152363785375270674138103243758271601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1629908339717152363785375270674138103243758271601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (852995558521179283570147273254355114032241 : Int) * 1629908339717152363785375270674138103243758271601 = (852995558521179283570147273254355114032241 : Int) * 1629908339717152363785375270674138103243758271601 := rfl
  have hBridge19 : (q11EdgeS000G029082F00LogP1 * (q11EdgeS000G029082F00LogY ^ 2)) = q11EdgeS000G029082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F00LogY ^ 2) 1 q11EdgeS000G029082F00LogP1 q11EdgeS000G029082F00LogP2 q11EdgeS000G029082F00LogP1_exact hBridge19
theorem q11EdgeS000G029082F00LogP3_exact : (q11EdgeS000G029082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G029082F00LogP3 := by
  have hBridge1 : q11EdgeS000G029082F00LogP3 = N3.frac (787807579343199031272505388553805185951968678030321514411105289) (2080869156017887803024311448194804790729785168659778874837069699143867401) := rfl
  have hBridge2 : q11EdgeS000G029082F00LogP2 = N3.frac (852995558521179283570147273254355114032241) (1629908339717152363785375270674138103243758271601) := rfl
  have hBridge3 : q11EdgeS000G029082F00LogY = N3.frac (30390419323) (1129902047099) := rfl
  have hInt4 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30390419323 : Int) * (30390419323 : Int) * (1276678636038510814315801 : Int) = (923577586627771778329 : Int) * 1129902047099 * 1129902047099 := rfl
  have hBridge8 : (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogY) = N3.frac (923577586627771778329) (1276678636038510814315801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F00LogY ^ 2) = (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogY) := pow_two q11EdgeS000G029082F00LogY
  have hBridge10 : (q11EdgeS000G029082F00LogY ^ 2) = N3.frac (923577586627771778329) (1276678636038510814315801) := hBridge9.trans hBridge8
  have hInt11 : (1629908339717152363785375270674138103243758271601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2080869156017887803024311448194804790729785168659778874837069699143867401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (852995558521179283570147273254355114032241 : Int) * (923577586627771778329 : Int) * (2080869156017887803024311448194804790729785168659778874837069699143867401 : Int) = (787807579343199031272505388553805185951968678030321514411105289 : Int) * 1629908339717152363785375270674138103243758271601 * 1276678636038510814315801 := rfl
  have hBridge15 : (q11EdgeS000G029082F00LogP2 * (q11EdgeS000G029082F00LogY ^ 2)) = N3.frac (787807579343199031272505388553805185951968678030321514411105289) (2080869156017887803024311448194804790729785168659778874837069699143867401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2080869156017887803024311448194804790729785168659778874837069699143867401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2080869156017887803024311448194804790729785168659778874837069699143867401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (787807579343199031272505388553805185951968678030321514411105289 : Int) * 2080869156017887803024311448194804790729785168659778874837069699143867401 = (787807579343199031272505388553805185951968678030321514411105289 : Int) * 2080869156017887803024311448194804790729785168659778874837069699143867401 := rfl
  have hBridge19 : (q11EdgeS000G029082F00LogP2 * (q11EdgeS000G029082F00LogY ^ 2)) = q11EdgeS000G029082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F00LogY ^ 2) 2 q11EdgeS000G029082F00LogP2 q11EdgeS000G029082F00LogP3 q11EdgeS000G029082F00LogP2_exact hBridge19
theorem q11EdgeS000G029082F00LogP4_exact : (q11EdgeS000G029082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G029082F00LogP4 := by
  have hBridge1 : q11EdgeS000G029082F00LogP4 = N3.frac (727601422856858591885543856606246216331457746687745484869275004491940322461987482081) (2656601195879524157648997032715270924257548916411067670596077125317829501214731920779906883103201) := rfl
  have hBridge2 : q11EdgeS000G029082F00LogP3 = N3.frac (787807579343199031272505388553805185951968678030321514411105289) (2080869156017887803024311448194804790729785168659778874837069699143867401) := rfl
  have hBridge3 : q11EdgeS000G029082F00LogY = N3.frac (30390419323) (1129902047099) := rfl
  have hInt4 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30390419323 : Int) * (30390419323 : Int) * (1276678636038510814315801 : Int) = (923577586627771778329 : Int) * 1129902047099 * 1129902047099 := rfl
  have hBridge8 : (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogY) = N3.frac (923577586627771778329) (1276678636038510814315801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F00LogY ^ 2) = (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogY) := pow_two q11EdgeS000G029082F00LogY
  have hBridge10 : (q11EdgeS000G029082F00LogY ^ 2) = N3.frac (923577586627771778329) (1276678636038510814315801) := hBridge9.trans hBridge8
  have hInt11 : (2080869156017887803024311448194804790729785168659778874837069699143867401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2656601195879524157648997032715270924257548916411067670596077125317829501214731920779906883103201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (787807579343199031272505388553805185951968678030321514411105289 : Int) * (923577586627771778329 : Int) * (2656601195879524157648997032715270924257548916411067670596077125317829501214731920779906883103201 : Int) = (727601422856858591885543856606246216331457746687745484869275004491940322461987482081 : Int) * 2080869156017887803024311448194804790729785168659778874837069699143867401 * 1276678636038510814315801 := rfl
  have hBridge15 : (q11EdgeS000G029082F00LogP3 * (q11EdgeS000G029082F00LogY ^ 2)) = N3.frac (727601422856858591885543856606246216331457746687745484869275004491940322461987482081) (2656601195879524157648997032715270924257548916411067670596077125317829501214731920779906883103201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2656601195879524157648997032715270924257548916411067670596077125317829501214731920779906883103201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2656601195879524157648997032715270924257548916411067670596077125317829501214731920779906883103201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (727601422856858591885543856606246216331457746687745484869275004491940322461987482081 : Int) * 2656601195879524157648997032715270924257548916411067670596077125317829501214731920779906883103201 = (727601422856858591885543856606246216331457746687745484869275004491940322461987482081 : Int) * 2656601195879524157648997032715270924257548916411067670596077125317829501214731920779906883103201 := rfl
  have hBridge19 : (q11EdgeS000G029082F00LogP3 * (q11EdgeS000G029082F00LogY ^ 2)) = q11EdgeS000G029082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F00LogY ^ 2) 3 q11EdgeS000G029082F00LogP3 q11EdgeS000G029082F00LogP4 q11EdgeS000G029082F00LogP3_exact hBridge19
theorem q11EdgeS000G029082F00LogP5_exact : (q11EdgeS000G029082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G029082F00LogP5 := by
  have hBridge1 : q11EdgeS000G029082F00LogP5 = N3.frac (671996366149070320978570609223997749090065683502494342841053726726930531138358814842291821595726391622649) (3391625991253747597282021733998656270474747488759165716567563431256838010836065666784440765101337384140558490106487979001) := rfl
  have hBridge2 : q11EdgeS000G029082F00LogP4 = N3.frac (727601422856858591885543856606246216331457746687745484869275004491940322461987482081) (2656601195879524157648997032715270924257548916411067670596077125317829501214731920779906883103201) := rfl
  have hBridge3 : q11EdgeS000G029082F00LogY = N3.frac (30390419323) (1129902047099) := rfl
  have hInt4 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30390419323 : Int) * (30390419323 : Int) * (1276678636038510814315801 : Int) = (923577586627771778329 : Int) * 1129902047099 * 1129902047099 := rfl
  have hBridge8 : (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogY) = N3.frac (923577586627771778329) (1276678636038510814315801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F00LogY ^ 2) = (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogY) := pow_two q11EdgeS000G029082F00LogY
  have hBridge10 : (q11EdgeS000G029082F00LogY ^ 2) = N3.frac (923577586627771778329) (1276678636038510814315801) := hBridge9.trans hBridge8
  have hInt11 : (2656601195879524157648997032715270924257548916411067670596077125317829501214731920779906883103201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3391625991253747597282021733998656270474747488759165716567563431256838010836065666784440765101337384140558490106487979001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (727601422856858591885543856606246216331457746687745484869275004491940322461987482081 : Int) * (923577586627771778329 : Int) * (3391625991253747597282021733998656270474747488759165716567563431256838010836065666784440765101337384140558490106487979001 : Int) = (671996366149070320978570609223997749090065683502494342841053726726930531138358814842291821595726391622649 : Int) * 2656601195879524157648997032715270924257548916411067670596077125317829501214731920779906883103201 * 1276678636038510814315801 := rfl
  have hBridge15 : (q11EdgeS000G029082F00LogP4 * (q11EdgeS000G029082F00LogY ^ 2)) = N3.frac (671996366149070320978570609223997749090065683502494342841053726726930531138358814842291821595726391622649) (3391625991253747597282021733998656270474747488759165716567563431256838010836065666784440765101337384140558490106487979001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3391625991253747597282021733998656270474747488759165716567563431256838010836065666784440765101337384140558490106487979001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3391625991253747597282021733998656270474747488759165716567563431256838010836065666784440765101337384140558490106487979001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (671996366149070320978570609223997749090065683502494342841053726726930531138358814842291821595726391622649 : Int) * 3391625991253747597282021733998656270474747488759165716567563431256838010836065666784440765101337384140558490106487979001 = (671996366149070320978570609223997749090065683502494342841053726726930531138358814842291821595726391622649 : Int) * 3391625991253747597282021733998656270474747488759165716567563431256838010836065666784440765101337384140558490106487979001 := rfl
  have hBridge19 : (q11EdgeS000G029082F00LogP4 * (q11EdgeS000G029082F00LogY ^ 2)) = q11EdgeS000G029082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F00LogY ^ 2) 4 q11EdgeS000G029082F00LogP4 q11EdgeS000G029082F00LogP5 q11EdgeS000G029082F00LogP4_exact hBridge19
theorem q11EdgeS000G029082F00LogP6_exact : (q11EdgeS000G029082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G029082F00LogP6 := by
  have hBridge1 : q11EdgeS000G029082F00LogP6 = N3.frac (620640782070590837001661093908441281227078558199637425859574533539352689354061242322236873236962025212458749720782650643773521) (4330016444466596691164106394869558902733787169894173360634206536664003163539228509094568752057733763395404718639021612898977633122662427070494801) := rfl
  have hBridge2 : q11EdgeS000G029082F00LogP5 = N3.frac (671996366149070320978570609223997749090065683502494342841053726726930531138358814842291821595726391622649) (3391625991253747597282021733998656270474747488759165716567563431256838010836065666784440765101337384140558490106487979001) := rfl
  have hBridge3 : q11EdgeS000G029082F00LogY = N3.frac (30390419323) (1129902047099) := rfl
  have hInt4 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30390419323 : Int) * (30390419323 : Int) * (1276678636038510814315801 : Int) = (923577586627771778329 : Int) * 1129902047099 * 1129902047099 := rfl
  have hBridge8 : (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogY) = N3.frac (923577586627771778329) (1276678636038510814315801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F00LogY ^ 2) = (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogY) := pow_two q11EdgeS000G029082F00LogY
  have hBridge10 : (q11EdgeS000G029082F00LogY ^ 2) = N3.frac (923577586627771778329) (1276678636038510814315801) := hBridge9.trans hBridge8
  have hInt11 : (3391625991253747597282021733998656270474747488759165716567563431256838010836065666784440765101337384140558490106487979001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4330016444466596691164106394869558902733787169894173360634206536664003163539228509094568752057733763395404718639021612898977633122662427070494801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (671996366149070320978570609223997749090065683502494342841053726726930531138358814842291821595726391622649 : Int) * (923577586627771778329 : Int) * (4330016444466596691164106394869558902733787169894173360634206536664003163539228509094568752057733763395404718639021612898977633122662427070494801 : Int) = (620640782070590837001661093908441281227078558199637425859574533539352689354061242322236873236962025212458749720782650643773521 : Int) * 3391625991253747597282021733998656270474747488759165716567563431256838010836065666784440765101337384140558490106487979001 * 1276678636038510814315801 := rfl
  have hBridge15 : (q11EdgeS000G029082F00LogP5 * (q11EdgeS000G029082F00LogY ^ 2)) = N3.frac (620640782070590837001661093908441281227078558199637425859574533539352689354061242322236873236962025212458749720782650643773521) (4330016444466596691164106394869558902733787169894173360634206536664003163539228509094568752057733763395404718639021612898977633122662427070494801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4330016444466596691164106394869558902733787169894173360634206536664003163539228509094568752057733763395404718639021612898977633122662427070494801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4330016444466596691164106394869558902733787169894173360634206536664003163539228509094568752057733763395404718639021612898977633122662427070494801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (620640782070590837001661093908441281227078558199637425859574533539352689354061242322236873236962025212458749720782650643773521 : Int) * 4330016444466596691164106394869558902733787169894173360634206536664003163539228509094568752057733763395404718639021612898977633122662427070494801 = (620640782070590837001661093908441281227078558199637425859574533539352689354061242322236873236962025212458749720782650643773521 : Int) * 4330016444466596691164106394869558902733787169894173360634206536664003163539228509094568752057733763395404718639021612898977633122662427070494801 := rfl
  have hBridge19 : (q11EdgeS000G029082F00LogP5 * (q11EdgeS000G029082F00LogY ^ 2)) = q11EdgeS000G029082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F00LogY ^ 2) 5 q11EdgeS000G029082F00LogP5 q11EdgeS000G029082F00LogP6 q11EdgeS000G029082F00LogP5_exact hBridge19
def q11EdgeS000G029082F00LogPositive : QI := ⟨((1172765234705 : Rat) / 549755813888), ((586382617353 : Rat) / 274877906944)⟩
theorem q11EdgeS000G029082F00LogPositive_exact : logPos q11EdgeS000G029082F00LogArgument q11EdgeS000G029082F00LogK = q11EdgeS000G029082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G029082F00LogArgument q11EdgeS000G029082F00LogK q11EdgeS000G029082F00LogDown q11EdgeS000G029082F00LogUp q11EdgeS000G029082F00LogY q11EdgeS000G029082F00LogH0 q11EdgeS000G029082F00LogP6 q11EdgeS000G029082F00LogPositive
    q11EdgeS000G029082F00LogDown_exact q11EdgeS000G029082F00LogUp_exact q11EdgeS000G029082F00LogY_exact q11EdgeS000G029082F00LogH0_exact q11EdgeS000G029082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F00LogDown = N3.frac (580146233211) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G029082F00LogUp = N3.frac (1160292466423) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G029082F00LogY = N3.frac (30390419323) (1129902047099) := rfl
  have hBridge7 : q11EdgeS000G029082F00LogH0 = N3.frac (152659989249244097446063261799818473465406603611519487001754531449594320787612222780655322010723130271590944850631142718524) (152623169606418641877690978029939532171363636994162457245540354406557710487622955005299834429560182286325132054791959055045) := rfl
  have hBridge8 : q11EdgeS000G029082F00LogP6 = N3.frac (620640782070590837001661093908441281227078558199637425859574533539352689354061242322236873236962025212458749720782650643773521) (4330016444466596691164106394869558902733787169894173360634206536664003163539228509094568752057733763395404718639021612898977633122662427070494801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (580146233211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 580146233210 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G029082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1129902047099 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1129902047098 rfl
  have hInt15 : (0 : Int) * 1129902047099 ≤ (30390419323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30390419323 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G029082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (152623169606418641877690978029939532171363636994162457245540354406557710487622955005299834429560182286325132054791959055045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (172449231773030301587598405255352111511610141906034087554708111332383522389847758362951851316245810883538364862600938768859935123564455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30390419323 : Int) * (152659989249244097446063261799818473465406603611519487001754531449594320787612222780655322010723130271590944850631142718524 : Int) * (172449231773030301587598405255352111511610141906034087554708111332383522389847758362951851316245810883538364862600938768859935123564455 : Int) = (4639401087129200082168535901681611093895455618447323403169168247468562446974911074224208288637467431408803688340448028418602519639252 : Int) * 1129902047099 * 152623169606418641877690978029939532171363636994162457245540354406557710487622955005299834429560182286325132054791959055045 := rfl
  have hBridge21 : (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogH0) = N3.frac (4639401087129200082168535901681611093895455618447323403169168247468562446974911074224208288637467431408803688340448028418602519639252) (172449231773030301587598405255352111511610141906034087554708111332383522389847758362951851316245810883538364862600938768859935123564455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (172449231773030301587598405255352111511610141906034087554708111332383522389847758362951851316245810883538364862600938768859935123564455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (172449231773030301587598405255352111511610141906034087554708111332383522389847758362951851316245810883538364862600938768859935123564455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (4639401087129200082168535901681611093895455618447323403169168247468562446974911074224208288637467431408803688340448028418602519639252 : Int) * (172449231773030301587598405255352111511610141906034087554708111332383522389847758362951851316245810883538364862600938768859935123564455 : Int) = (9278802174258400164337071803363222187790911236894646806338336494937124893949822148448416577274934862817607376680896056837205039278504 : Int) * 1 * 172449231773030301587598405255352111511610141906034087554708111332383522389847758362951851316245810883538364862600938768859935123564455 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogH0)) = N3.frac (9278802174258400164337071803363222187790911236894646806338336494937124893949822148448416577274934862817607376680896056837205039278504) (172449231773030301587598405255352111511610141906034087554708111332383522389847758362951851316245810883538364862600938768859935123564455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4330016444466596691164106394869558902733787169894173360634206536664003163539228509094568752057733763395404718639021612898977633122662427070494801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4892494444575141052471943700914151435278066350696408183372982346700224172827186370417094971932631147895197104559834641637059571549510064116083869232736632299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30390419323 : Int) * (620640782070590837001661093908441281227078558199637425859574533539352689354061242322236873236962025212458749720782650643773521 : Int) * (4892494444575141052471943700914151435278066350696408183372982346700224172827186370417094971932631147895197104559834641637059571549510064116083869232736632299 : Int) = (18861533616079915722842024691412411505814285365949241318436793788633055551457679167195092865003672288833919567854893920807693202234146283 : Int) * 1129902047099 * 4330016444466596691164106394869558902733787169894173360634206536664003163539228509094568752057733763395404718639021612898977633122662427070494801 := rfl
  have hBridge31 : (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogP6) = N3.frac (18861533616079915722842024691412411505814285365949241318436793788633055551457679167195092865003672288833919567854893920807693202234146283) (4892494444575141052471943700914151435278066350696408183372982346700224172827186370417094971932631147895197104559834641637059571549510064116083869232736632299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1129902047099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (30390419323 : Int) * (30390419323 : Int) * (1276678636038510814315801 : Int) = (923577586627771778329 : Int) * 1129902047099 * 1129902047099 := rfl
  have hBridge36 : (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogY) = N3.frac (923577586627771778329) (1276678636038510814315801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G029082F00LogY ^ 2) = (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogY) := pow_two q11EdgeS000G029082F00LogY
  have hBridge38 : (q11EdgeS000G029082F00LogY ^ 2) = N3.frac (923577586627771778329) (1276678636038510814315801) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1276678636038510814315801 - (923577586627771778329 : Int) * 1) * (1276678636038510814315801 : Int) = (1275755058451883042537472 : Int) * 1 * 1276678636038510814315801 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G029082F00LogY ^ 2)) = N3.frac (1275755058451883042537472) (1276678636038510814315801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4892494444575141052471943700914151435278066350696408183372982346700224172827186370417094971932631147895197104559834641637059571549510064116083869232736632299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1276678636038510814315801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4888955105790768861655349229252106153954303405802554827538938057252248750263572062305243903089165063581218586288175892776366920217760501617756196871212105728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1275755058451883042537472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (18861533616079915722842024691412411505814285365949241318436793788633055551457679167195092865003672288833919567854893920807693202234146283 : Int) * 1276678636038510814315801 * (4888955105790768861655349229252106153954303405802554827538938057252248750263572062305243903089165063581218586288175892776366920217760501617756196871212105728 : Int) = (18861533616079915722842024691412411505814285365949241318436793788633055551457679167195092865003672288833919567854893920807693202234146283 : Int) * 4892494444575141052471943700914151435278066350696408183372982346700224172827186370417094971932631147895197104559834641637059571549510064116083869232736632299 * (1275755058451883042537472 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogP6) / ((1 : Rat) - (q11EdgeS000G029082F00LogY ^ 2))) = N3.frac (18861533616079915722842024691412411505814285365949241318436793788633055551457679167195092865003672288833919567854893920807693202234146283) (4888955105790768861655349229252106153954303405802554827538938057252248750263572062305243903089165063581218586288175892776366920217760501617756196871212105728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4888955105790768861655349229252106153954303405802554827538938057252248750263572062305243903089165063581218586288175892776366920217760501617756196871212105728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2444477552895384430827674614626053076977151702901277413769469028626124375131786031152621951544582531790609293144087946388183460108880250808878098435606052864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (18861533616079915722842024691412411505814285365949241318436793788633055551457679167195092865003672288833919567854893920807693202234146283 : Int) * (2444477552895384430827674614626053076977151702901277413769469028626124375131786031152621951544582531790609293144087946388183460108880250808878098435606052864 : Int) = (18861533616079915722842024691412411505814285365949241318436793788633055551457679167195092865003672288833919567854893920807693202234146283 : Int) * 1 * 4888955105790768861655349229252106153954303405802554827538938057252248750263572062305243903089165063581218586288175892776366920217760501617756196871212105728 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogP6) / ((1 : Rat) - (q11EdgeS000G029082F00LogY ^ 2)))) = N3.frac (18861533616079915722842024691412411505814285365949241318436793788633055551457679167195092865003672288833919567854893920807693202234146283) (2444477552895384430827674614626053076977151702901277413769469028626124375131786031152621951544582531790609293144087946388183460108880250808878098435606052864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G029082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G029082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G029082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G029082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1160292466423 : Int) * 549755813888 - (580146233211 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G029082F00LogUp - q11EdgeS000G029082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160292466422 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (580146233211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1160292466422 : Int) = (1 : Int) * 1099511627776 * (580146233211 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G029082F00LogUp - q11EdgeS000G029082F00LogDown) / q11EdgeS000G029082F00LogDown) = N3.frac (1) (1160292466422) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (172449231773030301587598405255352111511610141906034087554708111332383522389847758362951851316245810883538364862600938768859935123564455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2444477552895384430827674614626053076977151702901277413769469028626124375131786031152621951544582531790609293144087946388183460108880250808878098435606052864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12222387764476922154138373073130265384885758514506387068847345143130621875658930155763109757722912658953046465720439731940917300544401254044390492178030264320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((9278802174258400164337071803363222187790911236894646806338336494937124893949822148448416577274934862817607376680896056837205039278504 : Int) * 2444477552895384430827674614626053076977151702901277413769469028626124375131786031152621951544582531790609293144087946388183460108880250808878098435606052864 - (18861533616079915722842024691412411505814285365949241318436793788633055551457679167195092865003672288833919567854893920807693202234146283 : Int) * 172449231773030301587598405255352111511610141906034087554708111332383522389847758362951851316245810883538364862600938768859935123564455) * (12222387764476922154138373073130265384885758514506387068847345143130621875658930155763109757722912658953046465720439731940917300544401254044390492178030264320 : Int) = (657637711676915820252817159284420359733281775783797490343482546470366041201276208418074373317733319755868520843967821867320849763585298510435875077732829801 : Int) * 172449231773030301587598405255352111511610141906034087554708111332383522389847758362951851316245810883538364862600938768859935123564455 * 2444477552895384430827674614626053076977151702901277413769469028626124375131786031152621951544582531790609293144087946388183460108880250808878098435606052864 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogP6) / ((1 : Rat) - (q11EdgeS000G029082F00LogY ^ 2))))) = N3.frac (657637711676915820252817159284420359733281775783797490343482546470366041201276208418074373317733319755868520843967821867320849763585298510435875077732829801) (12222387764476922154138373073130265384885758514506387068847345143130621875658930155763109757722912658953046465720439731940917300544401254044390492178030264320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G029082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (12222387764476922154138373073130265384885758514506387068847345143130621875658930155763109757722912658953046465720439731940917300544401254044390492178030264320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1165617729613964286245190913498903788078857280207289416203245653451025188032048240257559753200808778662972113201183293527690630011024594692648934572032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((657637711676915820252817159284420359733281775783797490343482546470366041201276208418074373317733319755868520843967821867320849763585298510435875077732829801 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 12222387764476922154138373073130265384885758514506387068847345143130621875658930155763109757722912658953046465720439731940917300544401254044390492178030264320) * (1165617729613964286245190913498903788078857280207289416203245653451025188032048240257559753200808778662972113201183293527690630011024594692648934572032000000000000000000000 : Int) = (2486551148190457364530390579779954191655115036422597245829539826076403607235620031443687519415854760141520591136648714361148723486819296650587453529590721816309745465541657 : Int) * 12222387764476922154138373073130265384885758514506387068847345143130621875658930155763109757722912658953046465720439731940917300544401254044390492178030264320 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogP6) / ((1 : Rat) - (q11EdgeS000G029082F00LogY ^ 2))))) + ((q11EdgeS000G029082F00LogK : Rat) * L2.lo)) = N3.frac (2486551148190457364530390579779954191655115036422597245829539826076403607235620031443687519415854760141520591136648714361148723486819296650587453529590721816309745465541657) (1165617729613964286245190913498903788078857280207289416203245653451025188032048240257559753200808778662972113201183293527690630011024594692648934572032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (172449231773030301587598405255352111511610141906034087554708111332383522389847758362951851316245810883538364862600938768859935123564455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2444477552895384430827674614626053076977151702901277413769469028626124375131786031152621951544582531790609293144087946388183460108880250808878098435606052864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1358043084941880239348708119236696153876195390500709674316371682570069097295436683973678861969212517661449607302271081326768588949377917116043388019781140480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((9278802174258400164337071803363222187790911236894646806338336494937124893949822148448416577274934862817607376680896056837205039278504 : Int) * 2444477552895384430827674614626053076977151702901277413769469028626124375131786031152621951544582531790609293144087946388183460108880250808878098435606052864 + (18861533616079915722842024691412411505814285365949241318436793788633055551457679167195092865003672288833919567854893920807693202234146283 : Int) * 172449231773030301587598405255352111511610141906034087554708111332383522389847758362951851316245810883538364862600938768859935123564455) * (1358043084941880239348708119236696153876195390500709674316371682570069097295436683973678861969212517661449607302271081326768588949377917116043388019781140480 : Int) = (73070856852990646715714721716135501884633558077546845044625044458873161598404905144933880981367790158646605499333838306184449493570470857612534122230476959 : Int) * 172449231773030301587598405255352111511610141906034087554708111332383522389847758362951851316245810883538364862600938768859935123564455 * 2444477552895384430827674614626053076977151702901277413769469028626124375131786031152621951544582531790609293144087946388183460108880250808878098435606052864 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogP6) / ((1 : Rat) - (q11EdgeS000G029082F00LogY ^ 2))))) = N3.frac (73070856852990646715714721716135501884633558077546845044625044458873161598404905144933880981367790158646605499333838306184449493570470857612534122230476959) (1358043084941880239348708119236696153876195390500709674316371682570069097295436683973678861969212517661449607302271081326768588949377917116043388019781140480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1358043084941880239348708119236696153876195390500709674316371682570069097295436683973678861969212517661449607302271081326768588949377917116043388019781140480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160292466422 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (12222387764476922154138373073130265384885758514506387068847345143130621875658930155763109757722912658953046465720439731940917300544401254044390492178030264320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((73070856852990646715714721716135501884633558077546845044625044458873161598404905144933880981367790158646605499333838306184449493570470857612534122230476959 : Int) * 1160292466422 + (1 : Int) * 1358043084941880239348708119236696153876195390500709674316371682570069097295436683973678861969212517661449607302271081326768588949377917116043388019781140480) * (12222387764476922154138373073130265384885758514506387068847345143130621875658930155763109757722912658953046465720439731940917300544401254044390492178030264320 : Int) = (657637711687449705748959453527150212495973906757042112904392838510070677660289681798003931635336439597432680587221229439694698818292842867816146522980087191 : Int) * 1358043084941880239348708119236696153876195390500709674316371682570069097295436683973678861969212517661449607302271081326768588949377917116043388019781140480 * 1160292466422 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogP6) / ((1 : Rat) - (q11EdgeS000G029082F00LogY ^ 2))))) + ((q11EdgeS000G029082F00LogUp - q11EdgeS000G029082F00LogDown) / q11EdgeS000G029082F00LogDown)) = N3.frac (657637711687449705748959453527150212495973906757042112904392838510070677660289681798003931635336439597432680587221229439694698818292842867816146522980087191) (12222387764476922154138373073130265384885758514506387068847345143130621875658930155763109757722912658953046465720439731940917300544401254044390492178030264320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G029082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (12222387764476922154138373073130265384885758514506387068847345143130621875658930155763109757722912658953046465720439731940917300544401254044390492178030264320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1165617729613964286245190913498903788078857280207289416203245653451025188032048240257559753200808778662972113201183293527690630011024594692648934572032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((657637711687449705748959453527150212495973906757042112904392838510070677660289681798003931635336439597432680587221229439694698818292842867816146522980087191 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 12222387764476922154138373073130265384885758514506387068847345143130621875658930155763109757722912658953046465720439731940917300544401254044390492178030264320) * (1165617729613964286245190913498903788078857280207289416203245653451025188032048240257559753200808778662972113201183293527690630011024594692648934572032000000000000000000000 : Int) = (2486551148191461954138850954377137478248085622264027472986709889818395012500050602886226870301682769776382869981140877594832594608404080543524448401386420092079281624726503 : Int) * 12222387764476922154138373073130265384885758514506387068847345143130621875658930155763109757722912658953046465720439731940917300544401254044390492178030264320 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogP6) / ((1 : Rat) - (q11EdgeS000G029082F00LogY ^ 2))))) + ((q11EdgeS000G029082F00LogUp - q11EdgeS000G029082F00LogDown) / q11EdgeS000G029082F00LogDown)) + ((q11EdgeS000G029082F00LogK : Rat) * L2.hi)) = N3.frac (2486551148191461954138850954377137478248085622264027472986709889818395012500050602886226870301682769776382869981140877594832594608404080543524448401386420092079281624726503) (1165617729613964286245190913498903788078857280207289416203245653451025188032048240257559753200808778662972113201183293527690630011024594692648934572032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1165617729613964286245190913498903788078857280207289416203245653451025188032048240257559753200808778662972113201183293527690630011024594692648934572032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2345530469410 : Int) * 1165617729613964286245190913498903788078857280207289416203245653451025188032048240257559753200808778662972113201183293527690630011024594692648934572032000000000000000000000 ≤ (2486551148190457364530390579779954191655115036422597245829539826076403607235620031443687519415854760141520591136648714361148723486819296650587453529590721816309745465541657 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1111463337078502500763317588400530752543979100768124089761165805051129246202580526605307376591576421967277741270282651200056276550985553888456709776403502229942205606264832 rfl
  have hInt114 : (2486551148190457364530390579779954191655115036422597245829539826076403607235620031443687519415854760141520591136648714361148723486819296650587453529590721816309745465541657 : Int) * 1099511627776 < ((2345530469410 : Int)+1) * 1165617729613964286245190913498903788078857280207289416203245653451025188032048240257559753200808778662972113201183293527690630011024594692648934572032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54154392535461785481873325098373035534878179439165326442079848399895941829467713652252376609232356695694371930900642327634353460039040804192224795628497770057794393735167 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogP6) / ((1 : Rat) - (q11EdgeS000G029082F00LogY ^ 2))))) + ((q11EdgeS000G029082F00LogK : Rat) * L2.lo))) = N3.frac (2345530469410) 1099511627776 := root129_rdn_cert (2345530469410 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1165617729613964286245190913498903788078857280207289416203245653451025188032048240257559753200808778662972113201183293527690630011024594692648934572032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2345530469412 : Int)-1) * 1165617729613964286245190913498903788078857280207289416203245653451025188032048240257559753200808778662972113201183293527690630011024594692648934572032000000000000000000000 < (2486551148191461954138850954377137478248085622264027472986709889818395012500050602886226870301682769776382869981140877594832594608404080543524448401386420092079281624726503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1050403563109659189061842421360232962264409502070332448172567837695857378694834429758930026592403253192692397212352367563050193456302300093660418510290743647763284338147327 rfl
  have hInt118 : (2486551148191461954138850954377137478248085622264027472986709889818395012500050602886226870301682769776382869981140877594832594608404080543524448401386420092079281624726503 : Int) * 1099511627776 ≤ (2345530469412 : Int) * 1165617729613964286245190913498903788078857280207289416203245653451025188032048240257559753200808778662972113201183293527690630011024594692648934572032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115214166504305097183348492138670825814447778136956968030677815755167809337213810498629726608405525470279715988830925964640436554722294598988516061741256352236715661852672 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogP6) / ((1 : Rat) - (q11EdgeS000G029082F00LogY ^ 2))))) + ((q11EdgeS000G029082F00LogUp - q11EdgeS000G029082F00LogDown) / q11EdgeS000G029082F00LogDown)) + ((q11EdgeS000G029082F00LogK : Rat) * L2.hi))) = N3.frac (2345530469412) 1099511627776 := root129_rup_cert (2345530469412 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G029082F00LogPositive.lo = N3.frac (1172765234705) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G029082F00LogPositive.hi = N3.frac (586382617353) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2345530469410 : Int) * 549755813888 = (1172765234705 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogP6) / ((1 : Rat) - (q11EdgeS000G029082F00LogY ^ 2))))) + ((q11EdgeS000G029082F00LogK : Rat) * L2.lo))) = q11EdgeS000G029082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2345530469412 : Int) * 274877906944 = (586382617353 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G029082F00LogY * q11EdgeS000G029082F00LogP6) / ((1 : Rat) - (q11EdgeS000G029082F00LogY ^ 2))))) + ((q11EdgeS000G029082F00LogUp - q11EdgeS000G029082F00LogDown) / q11EdgeS000G029082F00LogDown)) + ((q11EdgeS000G029082F00LogK : Rat) * L2.hi))) = q11EdgeS000G029082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G029082F00LogValue : QI := ⟨((1172765234705 : Rat) / 549755813888), ((586382617353 : Rat) / 274877906944)⟩
theorem q11EdgeS000G029082F00LogValue_exact : logI q11EdgeS000G029082F00LogArgument = q11EdgeS000G029082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G029082F00LogArgument q11EdgeS000G029082F00LogK q11EdgeS000G029082F00LogPositive q11EdgeS000G029082F00LogValue q11EdgeS000G029082F00LogK_exact q11EdgeS000G029082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F00LogArgument = N3.frac (211272197664279214889950401447986182147009081) (25025612580461848892700651683230752025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25025612580461848892700651683230752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25025612580461848892700651683230752024999999 rfl
  have hInt7 : (0 : Int) * 25025612580461848892700651683230752025000000 < (211272197664279214889950401447986182147009081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211272197664279214889950401447986182147009080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G029082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082F00LogPositive.lo = N3.frac (1172765234705) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G029082F00LogPositive.hi = N3.frac (586382617353) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G029082F00LogValue.lo = N3.frac (1172765234705) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G029082F00LogValue.hi = N3.frac (586382617353) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1172765234705 : Int) * 549755813888 = (1172765234705 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G029082F00LogPositive.lo = q11EdgeS000G029082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (586382617353 : Int) * 274877906944 = (586382617353 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G029082F00LogPositive.hi = q11EdgeS000G029082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G029082F00AtanMagnitude : Rat := ((14532895698711730375509 : Rat) / 259114404550000000000)
def q11EdgeS000G029082F00AtanReduced : Rat := ((259114404550000000000 : Rat) / 14532895698711730375509)
def q11EdgeS000G029082F00AtanRatio : Rat := ((259114404550000000000 : Rat) / 14532895698711730375509)
def q11EdgeS000G029082F00AtanDown : Rat := ((19603753211 : Rat) / 1099511627776)
def q11EdgeS000G029082F00AtanUp : Rat := ((4900938303 : Rat) / 274877906944)
def q11EdgeS000G029082F00AtanIndex : Nat := 0
theorem q11EdgeS000G029082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G029082F00AtanArgument = q11EdgeS000G029082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G029082F00AtanArgument = N3.frac (14532895698711730375509) (259114404550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt5 : (0 : Int) * 259114404550000000000 ≤ (14532895698711730375509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532895698711730375509 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G029082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G029082F00AtanMagnitude = N3.frac (14532895698711730375509) (259114404550000000000) := rfl
  have hInt8 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14532895698711730375509 : Int) * 259114404550000000000 = (14532895698711730375509 : Int) * 259114404550000000000 := rfl
  have hBridge11 : q11EdgeS000G029082F00AtanArgument = q11EdgeS000G029082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G029082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G029082F00AtanMagnitude = q11EdgeS000G029082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G029082F00AtanMagnitude = N3.frac (14532895698711730375509) (259114404550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt5 : (1 : Int) * 259114404550000000000 < (14532895698711730375509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14273781294161730375508 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G029082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (259114404550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14532895698711730375509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14532895698711730375509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 259114404550000000000 * (14532895698711730375509 : Int) = (259114404550000000000 : Int) * 1 * (14532895698711730375509 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G029082F00AtanMagnitude) = N3.frac (259114404550000000000) (14532895698711730375509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G029082F00AtanReduced = N3.frac (259114404550000000000) (14532895698711730375509) := rfl
  have hInt14 : (14532895698711730375509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14532895698711730375509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (259114404550000000000 : Int) * 14532895698711730375509 = (259114404550000000000 : Int) * 14532895698711730375509 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G029082F00AtanMagnitude) = q11EdgeS000G029082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G029082F00AtanIndex_exact : atIdx q11EdgeS000G029082F00AtanReduced = q11EdgeS000G029082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G029082F00AtanReduced = N3.frac (259114404550000000000) (14532895698711730375509) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14532895698711730375509 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14532895698711730375508 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (259114404550000000000 : Int) * 8 < (1 : Int) * 14532895698711730375509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12459980462311730375508 rfl
  have hBridge13 : q11EdgeS000G029082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G029082F00AtanIndex]
theorem q11EdgeS000G029082F00AtanRatio_exact : (q11EdgeS000G029082F00AtanReduced - (q11EdgeS000G029082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G029082F00AtanReduced * ((q11EdgeS000G029082F00AtanIndex : Rat) / 4)) = q11EdgeS000G029082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G029082F00AtanReduced = N3.frac (259114404550000000000) (14532895698711730375509) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G029082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G029082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G029082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G029082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14532895698711730375509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14532895698711730375509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((259114404550000000000 : Int) * 1 - (0 : Int) * 14532895698711730375509) * (14532895698711730375509 : Int) = (259114404550000000000 : Int) * 14532895698711730375509 * 1 := rfl
  have hBridge16 : (q11EdgeS000G029082F00AtanReduced - ((q11EdgeS000G029082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (259114404550000000000) (14532895698711730375509) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14532895698711730375509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259114404550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14532895698711730375509 * 1 := rfl
  have hBridge22 : (q11EdgeS000G029082F00AtanReduced * ((q11EdgeS000G029082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G029082F00AtanReduced * ((q11EdgeS000G029082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14532895698711730375509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14532895698711730375509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (259114404550000000000 : Int) * 1 * (14532895698711730375509 : Int) = (259114404550000000000 : Int) * 14532895698711730375509 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082F00AtanReduced - ((q11EdgeS000G029082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082F00AtanReduced * ((q11EdgeS000G029082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (259114404550000000000) (14532895698711730375509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G029082F00AtanRatio = N3.frac (259114404550000000000) (14532895698711730375509) := rfl
  have hInt35 : (14532895698711730375509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14532895698711730375509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (259114404550000000000 : Int) * 14532895698711730375509 = (259114404550000000000 : Int) * 14532895698711730375509 := rfl
  have hBridge38 : ((q11EdgeS000G029082F00AtanReduced - ((q11EdgeS000G029082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082F00AtanReduced * ((q11EdgeS000G029082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G029082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G029082F00AtanDown_exact : rdn q11EdgeS000G029082F00AtanRatio = q11EdgeS000G029082F00AtanDown := by
  have hBridge1 : q11EdgeS000G029082F00AtanRatio = N3.frac (259114404550000000000) (14532895698711730375509) := rfl
  have hInt2 : 0 < (14532895698711730375509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (19603753211 : Int) * 14532895698711730375509 ≤ (259114404550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8231307868549205490601 rfl
  have hInt4 : (259114404550000000000 : Int) * 1099511627776 < ((19603753211 : Int)+1) * 14532895698711730375509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6301587830162524884907 rfl
  have hBridge5 : (rdn q11EdgeS000G029082F00AtanRatio) = N3.frac (19603753211) 1099511627776 := root129_rdn_cert (19603753211 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082F00AtanDown = N3.frac (19603753211) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19603753211 : Int) * 1099511627776 = (19603753211 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G029082F00AtanRatio) = q11EdgeS000G029082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G029082F00AtanUp_exact : rup q11EdgeS000G029082F00AtanRatio = q11EdgeS000G029082F00AtanUp := by
  have hBridge1 : q11EdgeS000G029082F00AtanRatio = N3.frac (259114404550000000000) (14532895698711730375509) := rfl
  have hInt2 : 0 < (14532895698711730375509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((19603753212 : Int)-1) * 14532895698711730375509 < (259114404550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8231307868549205490600 rfl
  have hInt4 : (259114404550000000000 : Int) * 1099511627776 ≤ (19603753212 : Int) * 14532895698711730375509 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6301587830162524884908 rfl
  have hBridge5 : (rup q11EdgeS000G029082F00AtanRatio) = N3.frac (19603753212) 1099511627776 := root129_rup_cert (19603753212 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082F00AtanUp = N3.frac (4900938303) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19603753212 : Int) * 274877906944 = (4900938303 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G029082F00AtanRatio) = q11EdgeS000G029082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G029082F00AtanH0 : Rat := ((1278078271094774139667537007430022869692408238522829566526154131953228250033618465222650234966367877163401885768329482490939 : Rat) / (495 * 2 ^ 400))
def q11EdgeS000G029082F00AtanH1 : Rat := ((352370654004723375952367736799816516398641941537030813809442714090192503711814714459806502071480461 : Rat) / (495 * 2 ^ 320))
def q11EdgeS000G029082F00AtanH2 : Rat := ((174878151455028283068184360171776708521676730600286519699797227348963253099 : Rat) / (495 * 2 ^ 240))
def q11EdgeS000G029082F00AtanH3 : Rat := ((144652897290893885113798422978545001422331375332815 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G029082F00AtanH4 : Rat := ((13294725251501300786473247 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G029082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082F00AtanP1 : Rat := ((384307139957792810521 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G029082F00AtanP2 : Rat := ((147691977822538551449556286723716208291441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G029082F00AtanP3 : Rat := ((56759081591689554954837680341997733875904435062359718859050761 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G029082F00AtanP4 : Rat := ((21812920313133219321172036138743353730446416477042269642752393239992414836393856481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G029082F00AtanP5 : Rat := ((8382861019667469895565624856399129580492016975688116914011923245912958666907012324261128054434900836601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G029082F00AtanP6 : Rat := ((3221593343132072103167695923420993517375216608903649400669795261537919839711793593485907219729763436229921145259005974679121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G029082F00AtanH6_exact : hsum (-q11EdgeS000G029082F00AtanDown ^ 2) 6 0 = q11EdgeS000G029082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G029082F00AtanDown = N3.frac (19603753211) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19603753211 : Int) * (19603753211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (384307139957792810521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanDown) = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F00AtanDown ^ 2) = (q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanDown) := pow_two q11EdgeS000G029082F00AtanDown
  have hBridge8 : (q11EdgeS000G029082F00AtanDown ^ 2) = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F00AtanDown ^ 2)) = N3.frac (-384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G029082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G029082F00AtanH5_exact : hsum (-q11EdgeS000G029082F00AtanDown ^ 2) 5 1 = q11EdgeS000G029082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G029082F00AtanDown = N3.frac (19603753211) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19603753211 : Int) * (19603753211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (384307139957792810521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanDown) = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F00AtanDown ^ 2) = (q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanDown) := pow_two q11EdgeS000G029082F00AtanDown
  have hBridge8 : (q11EdgeS000G029082F00AtanDown ^ 2) = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F00AtanDown ^ 2)) = N3.frac (-384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-384307139957792810521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F00AtanDown ^ 2)) * q11EdgeS000G029082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082F00AtanDown ^ 2)) * q11EdgeS000G029082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082F00AtanDown ^ 2)) * q11EdgeS000G029082F00AtanH6)) = q11EdgeS000G029082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F00AtanDown ^ 2) 5 0 q11EdgeS000G029082F00AtanH6 q11EdgeS000G029082F00AtanH5 q11EdgeS000G029082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_17fdbb1be194f9c0 : q11EdgeS000G029082F00AtanH4 = N3.frac (13294725251501300786473247) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G029082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F00AtanH4_exact : hsum (-q11EdgeS000G029082F00AtanDown ^ 2) 4 2 = q11EdgeS000G029082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G029082F00AtanDown = N3.frac (19603753211) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19603753211 : Int) * (19603753211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (384307139957792810521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanDown) = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F00AtanDown ^ 2) = (q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanDown) := pow_two q11EdgeS000G029082F00AtanDown
  have hBridge8 : (q11EdgeS000G029082F00AtanDown ^ 2) = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F00AtanDown ^ 2)) = N3.frac (-384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F00AtanH4 = N3.frac (13294725251501300786473247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_17fdbb1be194f9c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-384307139957792810521 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-384307139957792810521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F00AtanDown ^ 2)) * q11EdgeS000G029082F00AtanH5) = N3.frac (-384307139957792810521) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-384307139957792810521 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294725251501300786473247 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082F00AtanDown ^ 2)) * q11EdgeS000G029082F00AtanH5)) = N3.frac (13294725251501300786473247) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294725251501300786473247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294725251501300786473247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082F00AtanDown ^ 2)) * q11EdgeS000G029082F00AtanH5)) = q11EdgeS000G029082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F00AtanDown ^ 2) 4 1 q11EdgeS000G029082F00AtanH5 q11EdgeS000G029082F00AtanH4 q11EdgeS000G029082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6b78bc5710512c03 : q11EdgeS000G029082F00AtanH3 = N3.frac (144652897290893885113798422978545001422331375332815) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G029082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F00AtanH3_exact : hsum (-q11EdgeS000G029082F00AtanDown ^ 2) 3 3 = q11EdgeS000G029082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G029082F00AtanDown = N3.frac (19603753211) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19603753211 : Int) * (19603753211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (384307139957792810521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanDown) = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F00AtanDown ^ 2) = (q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanDown) := pow_two q11EdgeS000G029082F00AtanDown
  have hBridge8 : (q11EdgeS000G029082F00AtanDown ^ 2) = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F00AtanDown ^ 2)) = N3.frac (-384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F00AtanH3 = N3.frac (144652897290893885113798422978545001422331375332815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6b78bc5710512c03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F00AtanH4 = N3.frac (13294725251501300786473247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_17fdbb1be194f9c0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-384307139957792810521 : Int) * (13294725251501300786473247 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-5109257837929112623767922909573931943706631687 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F00AtanDown ^ 2)) * q11EdgeS000G029082F00AtanH4) = N3.frac (-5109257837929112623767922909573931943706631687) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-5109257837929112623767922909573931943706631687 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144652897290893885113798422978545001422331375332815 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082F00AtanDown ^ 2)) * q11EdgeS000G029082F00AtanH4)) = N3.frac (144652897290893885113798422978545001422331375332815) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144652897290893885113798422978545001422331375332815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144652897290893885113798422978545001422331375332815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082F00AtanDown ^ 2)) * q11EdgeS000G029082F00AtanH4)) = q11EdgeS000G029082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F00AtanDown ^ 2) 3 2 q11EdgeS000G029082F00AtanH4 q11EdgeS000G029082F00AtanH3 q11EdgeS000G029082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a954b1760d4d5a13 : q11EdgeS000G029082F00AtanH2 = N3.frac (174878151455028283068184360171776708521676730600286519699797227348963253099) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G029082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F00AtanH2_exact : hsum (-q11EdgeS000G029082F00AtanDown ^ 2) 2 4 = q11EdgeS000G029082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G029082F00AtanDown = N3.frac (19603753211) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19603753211 : Int) * (19603753211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (384307139957792810521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanDown) = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F00AtanDown ^ 2) = (q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanDown) := pow_two q11EdgeS000G029082F00AtanDown
  have hBridge8 : (q11EdgeS000G029082F00AtanDown ^ 2) = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F00AtanDown ^ 2)) = N3.frac (-384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F00AtanH2 = N3.frac (174878151455028283068184360171776708521676730600286519699797227348963253099) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a954b1760d4d5a13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F00AtanH3 = N3.frac (144652897290893885113798422978545001422331375332815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6b78bc5710512c03
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-384307139957792810521 : Int) * (144652897290893885113798422978545001422331375332815 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-7941591606353112112418480354444909048835038079951430848357315801220945 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F00AtanDown ^ 2)) * q11EdgeS000G029082F00AtanH3) = N3.frac (-7941591606353112112418480354444909048835038079951430848357315801220945) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-7941591606353112112418480354444909048835038079951430848357315801220945 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174878151455028283068184360171776708521676730600286519699797227348963253099 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082F00AtanDown ^ 2)) * q11EdgeS000G029082F00AtanH3)) = N3.frac (174878151455028283068184360171776708521676730600286519699797227348963253099) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174878151455028283068184360171776708521676730600286519699797227348963253099 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174878151455028283068184360171776708521676730600286519699797227348963253099 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082F00AtanDown ^ 2)) * q11EdgeS000G029082F00AtanH3)) = q11EdgeS000G029082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F00AtanDown ^ 2) 2 3 q11EdgeS000G029082F00AtanH3 q11EdgeS000G029082F00AtanH2 q11EdgeS000G029082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2b972aa49f86a3c8 : q11EdgeS000G029082F00AtanH1 = N3.frac (352370654004723375952367736799816516398641941537030813809442714090192503711814714459806502071480461) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G029082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F00AtanH1_exact : hsum (-q11EdgeS000G029082F00AtanDown ^ 2) 1 5 = q11EdgeS000G029082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G029082F00AtanDown = N3.frac (19603753211) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19603753211 : Int) * (19603753211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (384307139957792810521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanDown) = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F00AtanDown ^ 2) = (q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanDown) := pow_two q11EdgeS000G029082F00AtanDown
  have hBridge8 : (q11EdgeS000G029082F00AtanDown ^ 2) = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F00AtanDown ^ 2)) = N3.frac (-384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F00AtanH1 = N3.frac (352370654004723375952367736799816516398641941537030813809442714090192503711814714459806502071480461) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2b972aa49f86a3c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F00AtanH2 = N3.frac (174878151455028283068184360171776708521676730600286519699797227348963253099) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a954b1760d4d5a13
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-384307139957792810521 : Int) * (174878151455028283068184360171776708521676730600286519699797227348963253099 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-67206922226787642810844718159582510804304651816893231819151200473751041990976293982242273054579 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F00AtanDown ^ 2)) * q11EdgeS000G029082F00AtanH2) = N3.frac (-67206922226787642810844718159582510804304651816893231819151200473751041990976293982242273054579) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-67206922226787642810844718159582510804304651816893231819151200473751041990976293982242273054579 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352370654004723375952367736799816516398641941537030813809442714090192503711814714459806502071480461 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082F00AtanDown ^ 2)) * q11EdgeS000G029082F00AtanH2)) = N3.frac (352370654004723375952367736799816516398641941537030813809442714090192503711814714459806502071480461) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352370654004723375952367736799816516398641941537030813809442714090192503711814714459806502071480461 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352370654004723375952367736799816516398641941537030813809442714090192503711814714459806502071480461 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082F00AtanDown ^ 2)) * q11EdgeS000G029082F00AtanH2)) = q11EdgeS000G029082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F00AtanDown ^ 2) 1 4 q11EdgeS000G029082F00AtanH2 q11EdgeS000G029082F00AtanH1 q11EdgeS000G029082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ae982a27309fd427 : q11EdgeS000G029082F00AtanH0 = N3.frac (1278078271094774139667537007430022869692408238522829566526154131953228250033618465222650234966367877163401885768329482490939) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G029082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F00AtanH0_exact : hsum (-q11EdgeS000G029082F00AtanDown ^ 2) 0 6 = q11EdgeS000G029082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G029082F00AtanDown = N3.frac (19603753211) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19603753211 : Int) * (19603753211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (384307139957792810521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanDown) = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082F00AtanDown ^ 2) = (q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanDown) := pow_two q11EdgeS000G029082F00AtanDown
  have hBridge8 : (q11EdgeS000G029082F00AtanDown ^ 2) = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082F00AtanDown ^ 2)) = N3.frac (-384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082F00AtanH0 = N3.frac (1278078271094774139667537007430022869692408238522829566526154131953228250033618465222650234966367877163401885768329482490939) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ae982a27309fd427
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082F00AtanH1 = N3.frac (352370654004723375952367736799816516398641941537030813809442714090192503711814714459806502071480461) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2b972aa49f86a3c8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-384307139957792810521 : Int) * (352370654004723375952367736799816516398641941537030813809442714090192503711814714459806502071480461 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-135418558245612212142982711468008100796128927636072325022249534392322864717926119024214907300349397370184358180526730181 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082F00AtanDown ^ 2)) * q11EdgeS000G029082F00AtanH1) = N3.frac (-135418558245612212142982711468008100796128927636072325022249534392322864717926119024214907300349397370184358180526730181) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-135418558245612212142982711468008100796128927636072325022249534392322864717926119024214907300349397370184358180526730181 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1278078271094774139667537007430022869692408238522829566526154131953228250033618465222650234966367877163401885768329482490939 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082F00AtanDown ^ 2)) * q11EdgeS000G029082F00AtanH1)) = N3.frac (1278078271094774139667537007430022869692408238522829566526154131953228250033618465222650234966367877163401885768329482490939) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1278078271094774139667537007430022869692408238522829566526154131953228250033618465222650234966367877163401885768329482490939 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1278078271094774139667537007430022869692408238522829566526154131953228250033618465222650234966367877163401885768329482490939 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082F00AtanDown ^ 2)) * q11EdgeS000G029082F00AtanH1)) = q11EdgeS000G029082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082F00AtanDown ^ 2) 0 5 q11EdgeS000G029082F00AtanH1 q11EdgeS000G029082F00AtanH0 q11EdgeS000G029082F00AtanH1_exact hBridge33
theorem q11EdgeS000G029082F00AtanP0_exact : (q11EdgeS000G029082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G029082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G029082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c54b190331c7b40f : q11EdgeS000G029082F00AtanP1 = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G029082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F00AtanP1_exact : (q11EdgeS000G029082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G029082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G029082F00AtanP1 = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c54b190331c7b40f
  have hBridge2 : q11EdgeS000G029082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082F00AtanDown = N3.frac (19603753211) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19603753211 : Int) * (19603753211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (384307139957792810521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanDown) = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F00AtanDown ^ 2) = (q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanDown) := pow_two q11EdgeS000G029082F00AtanDown
  have hBridge10 : (q11EdgeS000G029082F00AtanDown ^ 2) = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (384307139957792810521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (384307139957792810521 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F00AtanP0 * (q11EdgeS000G029082F00AtanDown ^ 2)) = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (384307139957792810521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (384307139957792810521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F00AtanP0 * (q11EdgeS000G029082F00AtanDown ^ 2)) = q11EdgeS000G029082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F00AtanDown ^ 2) 0 q11EdgeS000G029082F00AtanP0 q11EdgeS000G029082F00AtanP1 q11EdgeS000G029082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0613b1b11661d582 : q11EdgeS000G029082F00AtanP2 = N3.frac (147691977822538551449556286723716208291441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G029082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F00AtanP2_exact : (q11EdgeS000G029082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G029082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G029082F00AtanP2 = N3.frac (147691977822538551449556286723716208291441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0613b1b11661d582
  have hBridge2 : q11EdgeS000G029082F00AtanP1 = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c54b190331c7b40f
  have hBridge3 : q11EdgeS000G029082F00AtanDown = N3.frac (19603753211) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19603753211 : Int) * (19603753211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (384307139957792810521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanDown) = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F00AtanDown ^ 2) = (q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanDown) := pow_two q11EdgeS000G029082F00AtanDown
  have hBridge10 : (q11EdgeS000G029082F00AtanDown ^ 2) = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (384307139957792810521 : Int) * (384307139957792810521 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (147691977822538551449556286723716208291441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F00AtanP1 * (q11EdgeS000G029082F00AtanDown ^ 2)) = N3.frac (147691977822538551449556286723716208291441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (147691977822538551449556286723716208291441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (147691977822538551449556286723716208291441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F00AtanP1 * (q11EdgeS000G029082F00AtanDown ^ 2)) = q11EdgeS000G029082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F00AtanDown ^ 2) 1 q11EdgeS000G029082F00AtanP1 q11EdgeS000G029082F00AtanP2 q11EdgeS000G029082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1a1bf062a3c5c1b6 : q11EdgeS000G029082F00AtanP3 = N3.frac (56759081591689554954837680341997733875904435062359718859050761) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G029082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F00AtanP3_exact : (q11EdgeS000G029082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G029082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G029082F00AtanP3 = N3.frac (56759081591689554954837680341997733875904435062359718859050761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1a1bf062a3c5c1b6
  have hBridge2 : q11EdgeS000G029082F00AtanP2 = N3.frac (147691977822538551449556286723716208291441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0613b1b11661d582
  have hBridge3 : q11EdgeS000G029082F00AtanDown = N3.frac (19603753211) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19603753211 : Int) * (19603753211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (384307139957792810521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanDown) = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F00AtanDown ^ 2) = (q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanDown) := pow_two q11EdgeS000G029082F00AtanDown
  have hBridge10 : (q11EdgeS000G029082F00AtanDown ^ 2) = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (147691977822538551449556286723716208291441 : Int) * (384307139957792810521 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (56759081591689554954837680341997733875904435062359718859050761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F00AtanP2 * (q11EdgeS000G029082F00AtanDown ^ 2)) = N3.frac (56759081591689554954837680341997733875904435062359718859050761) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56759081591689554954837680341997733875904435062359718859050761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (56759081591689554954837680341997733875904435062359718859050761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F00AtanP2 * (q11EdgeS000G029082F00AtanDown ^ 2)) = q11EdgeS000G029082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F00AtanDown ^ 2) 2 q11EdgeS000G029082F00AtanP2 q11EdgeS000G029082F00AtanP3 q11EdgeS000G029082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_063d15256dbda0c9 : q11EdgeS000G029082F00AtanP4 = N3.frac (21812920313133219321172036138743353730446416477042269642752393239992414836393856481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G029082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F00AtanP4_exact : (q11EdgeS000G029082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G029082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G029082F00AtanP4 = N3.frac (21812920313133219321172036138743353730446416477042269642752393239992414836393856481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_063d15256dbda0c9
  have hBridge2 : q11EdgeS000G029082F00AtanP3 = N3.frac (56759081591689554954837680341997733875904435062359718859050761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1a1bf062a3c5c1b6
  have hBridge3 : q11EdgeS000G029082F00AtanDown = N3.frac (19603753211) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19603753211 : Int) * (19603753211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (384307139957792810521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanDown) = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F00AtanDown ^ 2) = (q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanDown) := pow_two q11EdgeS000G029082F00AtanDown
  have hBridge10 : (q11EdgeS000G029082F00AtanDown ^ 2) = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56759081591689554954837680341997733875904435062359718859050761 : Int) * (384307139957792810521 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (21812920313133219321172036138743353730446416477042269642752393239992414836393856481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F00AtanP3 * (q11EdgeS000G029082F00AtanDown ^ 2)) = N3.frac (21812920313133219321172036138743353730446416477042269642752393239992414836393856481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21812920313133219321172036138743353730446416477042269642752393239992414836393856481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (21812920313133219321172036138743353730446416477042269642752393239992414836393856481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F00AtanP3 * (q11EdgeS000G029082F00AtanDown ^ 2)) = q11EdgeS000G029082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F00AtanDown ^ 2) 3 q11EdgeS000G029082F00AtanP3 q11EdgeS000G029082F00AtanP4 q11EdgeS000G029082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_362b4e60f658ee99 : q11EdgeS000G029082F00AtanP5 = N3.frac (8382861019667469895565624856399129580492016975688116914011923245912958666907012324261128054434900836601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G029082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F00AtanP5_exact : (q11EdgeS000G029082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G029082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G029082F00AtanP5 = N3.frac (8382861019667469895565624856399129580492016975688116914011923245912958666907012324261128054434900836601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_362b4e60f658ee99
  have hBridge2 : q11EdgeS000G029082F00AtanP4 = N3.frac (21812920313133219321172036138743353730446416477042269642752393239992414836393856481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_063d15256dbda0c9
  have hBridge3 : q11EdgeS000G029082F00AtanDown = N3.frac (19603753211) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19603753211 : Int) * (19603753211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (384307139957792810521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanDown) = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F00AtanDown ^ 2) = (q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanDown) := pow_two q11EdgeS000G029082F00AtanDown
  have hBridge10 : (q11EdgeS000G029082F00AtanDown ^ 2) = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21812920313133219321172036138743353730446416477042269642752393239992414836393856481 : Int) * (384307139957792810521 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8382861019667469895565624856399129580492016975688116914011923245912958666907012324261128054434900836601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F00AtanP4 * (q11EdgeS000G029082F00AtanDown ^ 2)) = N3.frac (8382861019667469895565624856399129580492016975688116914011923245912958666907012324261128054434900836601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8382861019667469895565624856399129580492016975688116914011923245912958666907012324261128054434900836601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8382861019667469895565624856399129580492016975688116914011923245912958666907012324261128054434900836601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F00AtanP4 * (q11EdgeS000G029082F00AtanDown ^ 2)) = q11EdgeS000G029082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F00AtanDown ^ 2) 4 q11EdgeS000G029082F00AtanP4 q11EdgeS000G029082F00AtanP5 q11EdgeS000G029082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_958249ed568d9b8f : q11EdgeS000G029082F00AtanP6 = N3.frac (3221593343132072103167695923420993517375216608903649400669795261537919839711793593485907219729763436229921145259005974679121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G029082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F00AtanP6_exact : (q11EdgeS000G029082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G029082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G029082F00AtanP6 = N3.frac (3221593343132072103167695923420993517375216608903649400669795261537919839711793593485907219729763436229921145259005974679121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_958249ed568d9b8f
  have hBridge2 : q11EdgeS000G029082F00AtanP5 = N3.frac (8382861019667469895565624856399129580492016975688116914011923245912958666907012324261128054434900836601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_362b4e60f658ee99
  have hBridge3 : q11EdgeS000G029082F00AtanDown = N3.frac (19603753211) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19603753211 : Int) * (19603753211 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (384307139957792810521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanDown) = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082F00AtanDown ^ 2) = (q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanDown) := pow_two q11EdgeS000G029082F00AtanDown
  have hBridge10 : (q11EdgeS000G029082F00AtanDown ^ 2) = N3.frac (384307139957792810521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8382861019667469895565624856399129580492016975688116914011923245912958666907012324261128054434900836601 : Int) * (384307139957792810521 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3221593343132072103167695923420993517375216608903649400669795261537919839711793593485907219729763436229921145259005974679121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082F00AtanP5 * (q11EdgeS000G029082F00AtanDown ^ 2)) = N3.frac (3221593343132072103167695923420993517375216608903649400669795261537919839711793593485907219729763436229921145259005974679121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3221593343132072103167695923420993517375216608903649400669795261537919839711793593485907219729763436229921145259005974679121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3221593343132072103167695923420993517375216608903649400669795261537919839711793593485907219729763436229921145259005974679121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082F00AtanP5 * (q11EdgeS000G029082F00AtanDown ^ 2)) = q11EdgeS000G029082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082F00AtanDown ^ 2) 5 q11EdgeS000G029082F00AtanP5 q11EdgeS000G029082F00AtanP6 q11EdgeS000G029082F00AtanP5_exact hBridge19
def q11EdgeS000G029082F00AtanSeries : QI := ⟨((393767332307495329822112421315714295178973264644990124534558658162073183762924779740917187800226443139804531117422993333749458474576261263992817430630171169307 : Rat) / (6435 * 2 ^ 520)), ((393767332327583781743458355092291385320148951492290287135261091558871588091760765617387375280748063485201241848355084813705820176190260542933793709544571907557 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G029082F00AtanShifted : QI := ⟨((393767332307495329822112421315714295178973264644990124534558658162073183762924779740917187800226443139804531117422993333749458474576261263992817430630171169307 : Rat) / (6435 * 2 ^ 520)), ((393767332327583781743458355092291385320148951492290287135261091558871588091760765617387375280748063485201241848355084813705820176190260542933793709544571907557 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G029082F00AtanPositive : QI := ⟨((654242997840687489690042623884146120416072645902821149045918504902481517611970770267855792114226026127211782460994073239863434810817469441374249845492960884500474744335031151 : Rat) / (122737884521484375 * 2 ^ 520)), ((654242997841070646505224038796063392486593943661925345136302501366025482572116137256536013928256318868680562767811571287370789854440906323061665469364951894128480433577075857 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS000G029082F00AtanValue : QI := ⟨((853753574929 : Rat) / 549755813888), ((426876787465 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_7f247ea8c74ec1b7 : q11EdgeS000G029082F00AtanSeries.lo = N3.frac (393767332307495329822112421315714295178973264644990124534558658162073183762924779740917187800226443139804531117422993333749458474576261263992817430630171169307) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2e8f3655543b87a8 : q11EdgeS000G029082F00AtanSeries.hi = N3.frac (393767332327583781743458355092291385320148951492290287135261091558871588091760765617387375280748063485201241848355084813705820176190260542933793709544571907557) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F00AtanSeries_exact : atser q11EdgeS000G029082F00AtanRatio = q11EdgeS000G029082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G029082F00AtanRatio q11EdgeS000G029082F00AtanDown q11EdgeS000G029082F00AtanUp q11EdgeS000G029082F00AtanH0 q11EdgeS000G029082F00AtanP6 q11EdgeS000G029082F00AtanSeries
    q11EdgeS000G029082F00AtanDown_exact q11EdgeS000G029082F00AtanUp_exact q11EdgeS000G029082F00AtanH0_exact q11EdgeS000G029082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F00AtanDown = N3.frac (19603753211) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G029082F00AtanUp = N3.frac (4900938303) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G029082F00AtanH0 = N3.frac (1278078271094774139667537007430022869692408238522829566526154131953228250033618465222650234966367877163401885768329482490939) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ae982a27309fd427
  have hBridge7 : q11EdgeS000G029082F00AtanP6 = N3.frac (3221593343132072103167695923420993517375216608903649400669795261537919839711793593485907219729763436229921145259005974679121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_958249ed568d9b8f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (19603753211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19603753211 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G029082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (19603753211 : Int) * (1278078271094774139667537007430022869692408238522829566526154131953228250033618465222650234966367877163401885768329482490939 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (25055131010883507025827241081867641689535982588264774011592832179759016008412458845557421373651838748949293289814344294487713699655129 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanH0) = N3.frac (25055131010883507025827241081867641689535982588264774011592832179759016008412458845557421373651838748949293289814344294487713699655129) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19603753211 : Int) * (3221593343132072103167695923420993517375216608903649400669795261537919839711793593485907219729763436229921145259005974679121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (63155320844961583289557242230235911771054586888615448127998724409086580856010678972868582342025432515262710385648035802784002998407531 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanP6) = N3.frac (63155320844961583289557242230235911771054586888615448127998724409086580856010678972868582342025432515262710385648035802784002998407531) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (63155320844961583289557242230235911771054586888615448127998724409086580856010678972868582342025432515262710385648035802784002998407531 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (63155320844961583289557242230235911771054586888615448127998724409086580856010678972868582342025432515262710385648035802784002998407531 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanP6) / (13 : Rat)) = N3.frac (63155320844961583289557242230235911771054586888615448127998724409086580856010678972868582342025432515262710385648035802784002998407531) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((25055131010883507025827241081867641689535982588264774011592832179759016008412458845557421373651838748949293289814344294487713699655129 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (63155320844961583289557242230235911771054586888615448127998724409086580856010678972868582342025432515262710385648035802784002998407531 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (393767332307495329822112421315714295178973264644990124534558658162073183762924779740917187800226443139804531117422993333749458474576261263992817430630171169307 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanH0) - ((q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanP6) / (13 : Rat))) = N3.frac (393767332307495329822112421315714295178973264644990124534558658162073183762924779740917187800226443139804531117422993333749458474576261263992817430630171169307) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((25055131010883507025827241081867641689535982588264774011592832179759016008412458845557421373651838748949293289814344294487713699655129 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (63155320844961583289557242230235911771054586888615448127998724409086580856010678972868582342025432515262710385648035802784002998407531 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (393767332307495329822174945083350807146429926314798058087212002203092913056571498478082183515273893711987671013941598511939568557858052819437573593598594624997 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanH0) + ((q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanP6) / (13 : Rat))) = N3.frac (393767332307495329822174945083350807146429926314798058087212002203092913056571498478082183515273893711987671013941598511939568557858052819437573593598594624997) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4900938303 : Int) * 1099511627776 - (19603753211 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G029082F00AtanUp - q11EdgeS000G029082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((393767332307495329822174945083350807146429926314798058087212002203092913056571498478082183515273893711987671013941598511939568557858052819437573593598594624997 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (393767332327583781743458355092291385320148951492290287135261091558871588091760765617387375280748063485201241848355084813705820176190260542933793709544571907557 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanH0) + ((q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G029082F00AtanUp - q11EdgeS000G029082F00AtanDown)) = N3.frac (393767332327583781743458355092291385320148951492290287135261091558871588091760765617387375280748063485201241848355084813705820176190260542933793709544571907557) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G029082F00AtanSeries.lo = N3.frac (393767332307495329822112421315714295178973264644990124534558658162073183762924779740917187800226443139804531117422993333749458474576261263992817430630171169307) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f247ea8c74ec1b7
  have hBridge52 : q11EdgeS000G029082F00AtanSeries.hi = N3.frac (393767332327583781743458355092291385320148951492290287135261091558871588091760765617387375280748063485201241848355084813705820176190260542933793709544571907557) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e8f3655543b87a8
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (393767332307495329822112421315714295178973264644990124534558658162073183762924779740917187800226443139804531117422993333749458474576261263992817430630171169307 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (393767332307495329822112421315714295178973264644990124534558658162073183762924779740917187800226443139804531117422993333749458474576261263992817430630171169307 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanH0) - ((q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanP6) / (13 : Rat))) = q11EdgeS000G029082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (393767332327583781743458355092291385320148951492290287135261091558871588091760765617387375280748063485201241848355084813705820176190260542933793709544571907557 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (393767332327583781743458355092291385320148951492290287135261091558871588091760765617387375280748063485201241848355084813705820176190260542933793709544571907557 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanH0) + ((q11EdgeS000G029082F00AtanDown * q11EdgeS000G029082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G029082F00AtanUp - q11EdgeS000G029082F00AtanDown)) = q11EdgeS000G029082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_07572755e20a4950 : q11EdgeS000G029082F00AtanShifted.lo = N3.frac (393767332307495329822112421315714295178973264644990124534558658162073183762924779740917187800226443139804531117422993333749458474576261263992817430630171169307) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_66cdab8d03593705 : q11EdgeS000G029082F00AtanShifted.hi = N3.frac (393767332327583781743458355092291385320148951492290287135261091558871588091760765617387375280748063485201241848355084813705820176190260542933793709544571907557) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F00AtanShifted_exact : atanS q11EdgeS000G029082F00AtanReduced = q11EdgeS000G029082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G029082F00AtanReduced q11EdgeS000G029082F00AtanRatio q11EdgeS000G029082F00AtanIndex q11EdgeS000G029082F00AtanSeries q11EdgeS000G029082F00AtanShifted
    q11EdgeS000G029082F00AtanIndex_exact q11EdgeS000G029082F00AtanRatio_exact q11EdgeS000G029082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F00AtanSeries.lo = N3.frac (393767332307495329822112421315714295178973264644990124534558658162073183762924779740917187800226443139804531117422993333749458474576261263992817430630171169307) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f247ea8c74ec1b7
  have hBridge5 : q11EdgeS000G029082F00AtanSeries.hi = N3.frac (393767332327583781743458355092291385320148951492290287135261091558871588091760765617387375280748063485201241848355084813705820176190260542933793709544571907557) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e8f3655543b87a8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (393767332307495329822112421315714295178973264644990124534558658162073183762924779740917187800226443139804531117422993333749458474576261263992817430630171169307 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (393767332307495329822112421315714295178973264644990124534558658162073183762924779740917187800226443139804531117422993333749458474576261263992817430630171169307 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G029082F00AtanSeries.lo) = N3.frac (393767332307495329822112421315714295178973264644990124534558658162073183762924779740917187800226443139804531117422993333749458474576261263992817430630171169307) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (393767332327583781743458355092291385320148951492290287135261091558871588091760765617387375280748063485201241848355084813705820176190260542933793709544571907557 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (393767332327583781743458355092291385320148951492290287135261091558871588091760765617387375280748063485201241848355084813705820176190260542933793709544571907557 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G029082F00AtanSeries.hi) = N3.frac (393767332327583781743458355092291385320148951492290287135261091558871588091760765617387375280748063485201241848355084813705820176190260542933793709544571907557) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G029082F00AtanShifted.lo = N3.frac (393767332307495329822112421315714295178973264644990124534558658162073183762924779740917187800226443139804531117422993333749458474576261263992817430630171169307) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07572755e20a4950
  have hBridge17 : q11EdgeS000G029082F00AtanShifted.hi = N3.frac (393767332327583781743458355092291385320148951492290287135261091558871588091760765617387375280748063485201241848355084813705820176190260542933793709544571907557) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66cdab8d03593705
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (393767332307495329822112421315714295178973264644990124534558658162073183762924779740917187800226443139804531117422993333749458474576261263992817430630171169307 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (393767332307495329822112421315714295178973264644990124534558658162073183762924779740917187800226443139804531117422993333749458474576261263992817430630171169307 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G029082F00AtanSeries.lo) = q11EdgeS000G029082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (393767332327583781743458355092291385320148951492290287135261091558871588091760765617387375280748063485201241848355084813705820176190260542933793709544571907557 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (393767332327583781743458355092291385320148951492290287135261091558871588091760765617387375280748063485201241848355084813705820176190260542933793709544571907557 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G029082F00AtanSeries.hi) = q11EdgeS000G029082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G029082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_25019ab5edbfbc4e : q11EdgeS000G029082F00AtanPositive.lo = N3.frac (654242997840687489690042623884146120416072645902821149045918504902481517611970770267855792114226026127211782460994073239863434810817469441374249845492960884500474744335031151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9ffd16ba42aaec57 : q11EdgeS000G029082F00AtanPositive.hi = N3.frac (654242997841070646505224038796063392486593943661925345136302501366025482572116137256536013928256318868680562767811571287370789854440906323061665469364951894128480433577075857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G029082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082F00AtanPositive_exact : atanP q11EdgeS000G029082F00AtanMagnitude = q11EdgeS000G029082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G029082F00AtanMagnitude q11EdgeS000G029082F00AtanReduced q11EdgeS000G029082F00AtanShifted q11EdgeS000G029082F00AtanPositive
    q11EdgeS000G029082F00AtanReduced_exact q11EdgeS000G029082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F00AtanMagnitude = N3.frac (14532895698711730375509) (259114404550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt7 : (1 : Int) * 259114404550000000000 < (14532895698711730375509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14273781294161730375508 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G029082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G029082F00AtanShifted.lo = N3.frac (393767332307495329822112421315714295178973264644990124534558658162073183762924779740917187800226443139804531117422993333749458474576261263992817430630171169307) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07572755e20a4950
  have hBridge24 : q11EdgeS000G029082F00AtanShifted.hi = N3.frac (393767332327583781743458355092291385320148951492290287135261091558871588091760765617387375280748063485201241848355084813705820176190260542933793709544571907557) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66cdab8d03593705
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (393767332327583781743458355092291385320148951492290287135261091558871588091760765617387375280748063485201241848355084813705820176190260542933793709544571907557 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (654242997840687489690042623884146120416072645902821149045918504902481517611970770267855792114226026127211782460994073239863434810817469441374249845492960884500474744335031151 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082F00AtanShifted.hi) = N3.frac (654242997840687489690042623884146120416072645902821149045918504902481517611970770267855792114226026127211782460994073239863434810817469441374249845492960884500474744335031151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (393767332307495329822112421315714295178973264644990124534558658162073183762924779740917187800226443139804531117422993333749458474576261263992817430630171169307 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (654242997841070646505224038796063392486593943661925345136302501366025482572116137256536013928256318868680562767811571287370789854440906323061665469364951894128480433577075857 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082F00AtanShifted.lo) = N3.frac (654242997841070646505224038796063392486593943661925345136302501366025482572116137256536013928256318868680562767811571287370789854440906323061665469364951894128480433577075857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G029082F00AtanPositive.lo = N3.frac (654242997840687489690042623884146120416072645902821149045918504902481517611970770267855792114226026127211782460994073239863434810817469441374249845492960884500474744335031151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25019ab5edbfbc4e
  have hBridge46 : q11EdgeS000G029082F00AtanPositive.hi = N3.frac (654242997841070646505224038796063392486593943661925345136302501366025482572116137256536013928256318868680562767811571287370789854440906323061665469364951894128480433577075857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ffd16ba42aaec57
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (654242997840687489690042623884146120416072645902821149045918504902481517611970770267855792114226026127211782460994073239863434810817469441374249845492960884500474744335031151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (654242997840687489690042623884146120416072645902821149045918504902481517611970770267855792114226026127211782460994073239863434810817469441374249845492960884500474744335031151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082F00AtanShifted.hi) = q11EdgeS000G029082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (654242997841070646505224038796063392486593943661925345136302501366025482572116137256536013928256318868680562767811571287370789854440906323061665469364951894128480433577075857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (654242997841070646505224038796063392486593943661925345136302501366025482572116137256536013928256318868680562767811571287370789854440906323061665469364951894128480433577075857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082F00AtanShifted.lo) = q11EdgeS000G029082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G029082F00AtanValue_exact : atanI q11EdgeS000G029082F00AtanArgument = q11EdgeS000G029082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G029082F00AtanArgument q11EdgeS000G029082F00AtanMagnitude q11EdgeS000G029082F00AtanPositive q11EdgeS000G029082F00AtanValue
    q11EdgeS000G029082F00AtanMagnitude_exact q11EdgeS000G029082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F00AtanArgument = N3.frac (14532895698711730375509) (259114404550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259114404550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259114404549999999999 rfl
  have hInt7 : (0 : Int) * 259114404550000000000 ≤ (14532895698711730375509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532895698711730375509 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G029082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082F00AtanPositive.lo = N3.frac (654242997840687489690042623884146120416072645902821149045918504902481517611970770267855792114226026127211782460994073239863434810817469441374249845492960884500474744335031151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25019ab5edbfbc4e
  have hBridge10 : q11EdgeS000G029082F00AtanPositive.hi = N3.frac (654242997841070646505224038796063392486593943661925345136302501366025482572116137256536013928256318868680562767811571287370789854440906323061665469364951894128480433577075857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ffd16ba42aaec57
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1707507149858 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (654242997840687489690042623884146120416072645902821149045918504902481517611970770267855792114226026127211782460994073239863434810817469441374249845492960884500474744335031151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 413907878117633605920455647880354332298966108799319057149347274638399002796138560898778469440038991765152306092185069185486660730624211522731486631815865188587535535676850176 rfl
  have hInt13 : (654242997840687489690042623884146120416072645902821149045918504902481517611970770267855792114226026127211782460994073239863434810817469441374249845492960884500474744335031151 : Int) * 1099511627776 < ((1707507149858 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7377493118599852750241866101357678591315722526423381257152324435573416801143054314698391442304873260166810155031911953399600186831238563231894868936826011412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS000G029082F00AtanPositive.lo) = N3.frac (1707507149858) 1099511627776 := root129_rdn_cert (1707507149858 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1707507149860 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (654242997841070646505224038796063392486593943661925345136302501366025482572116137256536013928256318868680562767811571287370789854440906323061665469364951894128480433577075857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 413907880434985645794757609206976285397320044403579791274300030634966006507542998366492335703831298974073178219481811393368974780892639654915503981189397603696921888300204031 rfl
  have hInt17 : (654242997841070646505224038796063392486593943661925345136302501366025482572116137256536013928256318868680562767811571287370789854440906323061665469364951894128480433577075857 : Int) * 1099511627776 ≤ (1707507149860 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7377490801247812875939904774735725492961786922162647132199568439006413089738616846984525178512566051245938027735169745517286136562810431047877519563293596303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS000G029082F00AtanPositive.hi) = N3.frac (1707507149860) 1099511627776 := root129_rup_cert (1707507149860 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G029082F00AtanValue.lo = N3.frac (853753574929) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G029082F00AtanValue.hi = N3.frac (426876787465) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1707507149858 : Int) * 549755813888 = (853753574929 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G029082F00AtanPositive.lo) = q11EdgeS000G029082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1707507149860 : Int) * 274877906944 = (426876787465 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G029082F00AtanPositive.hi) = q11EdgeS000G029082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G029082F00 : EV := ⟨⟨((150625534325 : Rat) / 549755813888), ((150625534327 : Rat) / 549755813888)⟩, ⟨((1172765234705 : Rat) / 1099511627776), ((586382617353 : Rat) / 549755813888)⟩, ⟨((853753574929 : Rat) / 549755813888), ((426876787465 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G029082F00AtU_exact : edge q11EdgeS000G029082F00U q11EdgeS000G029082Y = q11EdgeS000G029082F00 := by
  refine q11Edge082_exact q11EdgeS000G029082F00U q11EdgeS000G029082Y q11EdgeS000G029082F00LogArgument q11EdgeS000G029082F00AtanArgument q11EdgeS000G029082F00LogValue q11EdgeS000G029082F00AtanValue q11EdgeS000G029082F00
    q11EdgeS000G029082F00LogArgument_exact q11EdgeS000G029082F00AtanArgument_exact q11EdgeS000G029082F00LogValue_exact q11EdgeS000G029082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082F00U = N3.frac (14532895698711730375509) (5002560602377731205000) := rfl
  have hBridge5 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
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
  have hInt17 : 0 < (5002560602377731205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5002560602377731204999 rfl
  have hInt18 : (0 : Int) * 5002560602377731205000 ≤ (14532895698711730375509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532895698711730375509 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G029082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000512120475546241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000512120475546240 rfl
  have hInt22 : (0 : Int) * 1000512120475546241 ≤ (51822880910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51822880910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G029082F00LogValue.lo = N3.frac (1172765234705) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G029082F00LogValue.hi = N3.frac (586382617353) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1172765234705 : Int) * (1099511627776 : Int) = (1172765234705 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F00LogValue.lo) = N3.frac (1172765234705) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (586382617353 : Int) * (549755813888 : Int) = (586382617353 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F00LogValue.hi) = N3.frac (586382617353) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G029082F00AtanValue.lo = N3.frac (853753574929) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G029082F00AtanValue.hi = N3.frac (426876787465) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1172765234705 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (73253606929 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F00LogValue.lo) - (1 : Rat)) = N3.frac (73253606929) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5500373550968426333223339950080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14532895698711730375509 : Int) * (73253606929 : Int) * (5500373550968426333223339950080000 : Int) = (1064587029053583908608965854301861 : Int) * 5002560602377731205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F00LogValue.lo) - (1 : Rat))) = N3.frac (1064587029053583908608965854301861) (5500373550968426333223339950080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4297166836694083072830734336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51822880910000000 : Int) * (853753574929 : Int) * (4297166836694083072830734336 : Int) = (345656014375252568010859375 : Int) * 1000512120475546241 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G029082Y * q11EdgeS000G029082F00AtanValue.lo) = N3.frac (345656014375252568010859375) (4297166836694083072830734336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5500373550968426333223339950080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4297166836694083072830734336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5500373550968426333223339950080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1064587029053583908608965854301861 : Int) * 4297166836694083072830734336 + (345656014375252568010859375 : Int) * 5500373550968426333223339950080000) * (5500373550968426333223339950080000 : Int) = (1507026727453907195662865854301861 : Int) * 5500373550968426333223339950080000 * 4297166836694083072830734336 := rfl
  have hBridge57 : ((q11EdgeS000G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F00AtanValue.lo)) = N3.frac (1507026727453907195662865854301861) (5500373550968426333223339950080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((586382617353 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (36626803465 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F00LogValue.hi) - (1 : Rat)) = N3.frac (36626803465) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (550037355096842633322333995008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14532895698711730375509 : Int) * (36626803465 : Int) * (550037355096842633322333995008000 : Int) = (106458702906811680430767758467737 : Int) * 5002560602377731205000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F00LogValue.hi) - (1 : Rat))) = N3.frac (106458702906811680430767758467737) (550037355096842633322333995008000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148583418347041536415367168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51822880910000000 : Int) * (426876787465 : Int) * (2148583418347041536415367168 : Int) = (172828007187828717133984375 : Int) * 1000512120475546241 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G029082Y * q11EdgeS000G029082F00AtanValue.hi) = N3.frac (172828007187828717133984375) (2148583418347041536415367168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (550037355096842633322333995008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148583418347041536415367168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (550037355096842633322333995008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((106458702906811680430767758467737 : Int) * 2148583418347041536415367168 + (172828007187828717133984375 : Int) * 550037355096842633322333995008000) * (550037355096842633322333995008000 : Int) = (150702672746895832017067758467737 : Int) * 550037355096842633322333995008000 * 2148583418347041536415367168 := rfl
  have hBridge77 : ((q11EdgeS000G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F00AtanValue.hi)) = N3.frac (150702672746895832017067758467737) (550037355096842633322333995008000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5500373550968426333223339950080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (301251068650 : Int) * 5500373550968426333223339950080000 ≤ (1507026727453907195662865854301861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1350133422184803696730387184091136 rfl
  have hInt80 : (1507026727453907195662865854301861 : Int) * 1099511627776 < ((301251068650 : Int)+1) * 5500373550968426333223339950080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4150240128783622636492952765988863 rfl
  have hBridge81 : (rdn ((q11EdgeS000G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F00AtanValue.lo))) = N3.frac (301251068650) 1099511627776 := root129_rdn_cert (301251068650 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (550037355096842633322333995008000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((301251068654 : Int)-1) * 550037355096842633322333995008000 < (150702672746895832017067758467737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139789917672284718998349164838911 rfl
  have hInt84 : (150702672746895832017067758467737 : Int) * 1099511627776 ≤ (301251068654 : Int) * 550037355096842633322333995008000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 410247437424557914323984830169088 rfl
  have hBridge85 : (rup ((q11EdgeS000G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F00AtanValue.hi))) = N3.frac (301251068654) 1099511627776 := root129_rup_cert (301251068654 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G029082F00.g.lo = N3.frac (150625534325) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (301251068650 : Int) * 549755813888 = (150625534325 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F00AtanValue.lo))) = q11EdgeS000G029082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G029082F00.g.hi = N3.frac (150625534327) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (301251068654 : Int) * 549755813888 = (150625534327 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082F00AtanValue.hi))) = q11EdgeS000G029082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G029082F00.l.lo = N3.frac (1172765234705) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1172765234705 : Int) * 1099511627776 = (1172765234705 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F00LogValue.lo) = q11EdgeS000G029082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G029082F00.l.hi = N3.frac (586382617353) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (586382617353 : Int) * 549755813888 = (586382617353 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082F00LogValue.hi) = q11EdgeS000G029082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G029082F00.a.lo = N3.frac (853753574929) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (853753574929 : Int) * 549755813888 = (853753574929 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G029082F00AtanValue.lo = q11EdgeS000G029082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G029082F00.a.hi = N3.frac (426876787465) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (426876787465 : Int) * 274877906944 = (426876787465 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G029082F00AtanValue.hi = q11EdgeS000G029082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G029082F00_exact : edge (q11EdgeS000G029082X + frequencyEdge 0) q11EdgeS000G029082Y = q11EdgeS000G029082F00 := by
  rw [q11EdgeS000G029082F00U_exact]
  exact q11EdgeS000G029082F00AtU_exact

end Li2Lean.P0.Q11Data
end
