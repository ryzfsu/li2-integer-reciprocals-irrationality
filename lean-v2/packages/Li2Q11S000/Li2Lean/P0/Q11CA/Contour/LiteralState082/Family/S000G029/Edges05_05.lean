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
def q11EdgeS000G029082P05U : Rat := ((3827187435221174984317 : Rat) / 2501280301188865602500)
def q11EdgeS000G029082P05LogArgument : Rat := ((14664148732976160732053232287477625195956489 : Rat) / 6256403145115462223175162920807688006250000)
def q11EdgeS000G029082P05AtanArgument : Rat := ((3827187435221174984317 : Rat) / 129557202275000000000)
theorem q11EdgeS000G029082P05U_exact : q11EdgeS000G029082X - pinnedEdge 5 = q11EdgeS000G029082P05U := by
  have hBridge1 : q11EdgeS000G029082X = N3.frac (12031615397522864773009) (5002560602377731205000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002560602377731205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2501280301188865602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031615397522864773009 : Int) * 32 - (28 : Int) * 5002560602377731205000) * (2501280301188865602500 : Int) = (3827187435221174984317 : Int) * 5002560602377731205000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G029082X - pinnedEdge 5) = N3.frac (3827187435221174984317) (2501280301188865602500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G029082P05U = N3.frac (3827187435221174984317) (2501280301188865602500) := rfl
  have hInt9 : (2501280301188865602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2501280301188865602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3827187435221174984317 : Int) * 2501280301188865602500 = (3827187435221174984317 : Int) * 2501280301188865602500 := rfl
  have hBridge12 : (q11EdgeS000G029082X - pinnedEdge 5) = q11EdgeS000G029082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G029082P05LogArgument_exact : q11EdgeS000G029082P05U ^ 2 + q11EdgeS000G029082Y ^ 2 = q11EdgeS000G029082P05LogArgument := by
  have hBridge1 : q11EdgeS000G029082P05U = N3.frac (3827187435221174984317) (2501280301188865602500) := rfl
  have hInt2 : (2501280301188865602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2501280301188865602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6256403145115462223175162920807688006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3827187435221174984317 : Int) * (3827187435221174984317 : Int) * (6256403145115462223175162920807688006250000 : Int) = (14647363664314835466877607287477625195956489 : Int) * 2501280301188865602500 * 2501280301188865602500 := rfl
  have hBridge6 : (q11EdgeS000G029082P05U * q11EdgeS000G029082P05U) = N3.frac (14647363664314835466877607287477625195956489) (6256403145115462223175162920807688006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P05U ^ 2) = (q11EdgeS000G029082P05U * q11EdgeS000G029082P05U) := pow_two q11EdgeS000G029082P05U
  have hBridge8 : (q11EdgeS000G029082P05U ^ 2) = N3.frac (14647363664314835466877607287477625195956489) (6256403145115462223175162920807688006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
  have hInt10 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001024503218473955708026067329230081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51822880910000000 : Int) * (51822880910000000 : Int) * (1001024503218473955708026067329230081 : Int) = (2685610985812042428100000000000000 : Int) * 1000512120475546241 * 1000512120475546241 := rfl
  have hBridge14 : (q11EdgeS000G029082Y * q11EdgeS000G029082Y) = N3.frac (2685610985812042428100000000000000) (1001024503218473955708026067329230081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G029082Y ^ 2) = (q11EdgeS000G029082Y * q11EdgeS000G029082Y) := pow_two q11EdgeS000G029082Y
  have hBridge16 : (q11EdgeS000G029082Y ^ 2) = N3.frac (2685610985812042428100000000000000) (1001024503218473955708026067329230081) := hBridge15.trans hBridge14
  have hInt17 : (6256403145115462223175162920807688006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1001024503218473955708026067329230081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6256403145115462223175162920807688006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14647363664314835466877607287477625195956489 : Int) * 1001024503218473955708026067329230081 + (2685610985812042428100000000000000 : Int) * 6256403145115462223175162920807688006250000) * (6256403145115462223175162920807688006250000 : Int) = (14664148732976160732053232287477625195956489 : Int) * 6256403145115462223175162920807688006250000 * 1001024503218473955708026067329230081 := rfl
  have hBridge21 : ((q11EdgeS000G029082P05U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = N3.frac (14664148732976160732053232287477625195956489) (6256403145115462223175162920807688006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G029082P05LogArgument = N3.frac (14664148732976160732053232287477625195956489) (6256403145115462223175162920807688006250000) := rfl
  have hInt23 : (6256403145115462223175162920807688006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6256403145115462223175162920807688006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14664148732976160732053232287477625195956489 : Int) * 6256403145115462223175162920807688006250000 = (14664148732976160732053232287477625195956489 : Int) * 6256403145115462223175162920807688006250000 := rfl
  have hBridge26 : ((q11EdgeS000G029082P05U ^ 2) + (q11EdgeS000G029082Y ^ 2)) = q11EdgeS000G029082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G029082P05AtanArgument_exact : q11EdgeS000G029082P05U / q11EdgeS000G029082Y = q11EdgeS000G029082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G029082P05U = N3.frac (3827187435221174984317) (2501280301188865602500) := rfl
  have hBridge2 : q11EdgeS000G029082Y = N3.frac (51822880910000000) (1000512120475546241) := rfl
  have hInt3 : (2501280301188865602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129557202275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51822880910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3827187435221174984317 : Int) * 1000512120475546241 * (129557202275000000000 : Int) = (3827187435221174984317 : Int) * 2501280301188865602500 * (51822880910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G029082P05U / q11EdgeS000G029082Y) = N3.frac (3827187435221174984317) (129557202275000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G029082P05AtanArgument = N3.frac (3827187435221174984317) (129557202275000000000) := rfl
  have hInt10 : (129557202275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (129557202275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3827187435221174984317 : Int) * 129557202275000000000 = (3827187435221174984317 : Int) * 129557202275000000000 := rfl
  have hBridge13 : (q11EdgeS000G029082P05U / q11EdgeS000G029082Y) = q11EdgeS000G029082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G029082P05LogK : Int := 1
def q11EdgeS000G029082P05LogDown : Rat := ((1288552037757 : Rat) / 1099511627776)
def q11EdgeS000G029082P05LogUp : Rat := ((644276018879 : Rat) / 549755813888)
def q11EdgeS000G029082P05LogY : Rat := ((189040409981 : Rat) / 2388063665533)
theorem q11EdgeS000G029082P05LogK_exact : logRed q11EdgeS000G029082P05LogArgument = q11EdgeS000G029082P05LogK := by
  have hBridge1 : q11EdgeS000G029082P05LogArgument = N3.frac (14664148732976160732053232287477625195956489) (6256403145115462223175162920807688006250000) := rfl
  have hInt2 : (6256403145115462223175162920807688006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3124382809567088254848890631812273540935591 : Int) * 14664148732976160732053232287477625195956489 + (7323123711108001236004863713669456757886590 : Int) * 6256403145115462223175162920807688006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G029082P05LogArgument.num = (14664148732976160732053232287477625195956489 : Int) ∧ q11EdgeS000G029082P05LogArgument.den = (6256403145115462223175162920807688006250000 : Nat) := N3.canonical hInt2 (-3124382809567088254848890631812273540935591) (7323123711108001236004863713669456757886590) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14664148732976160732053232287477625195956489 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14664148732976160732053232287477625195956489 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14664148732976160732053232287477625195956489 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6256403145115462223175162920807688006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6256403145115462223175162920807688006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6256403145115462223175162920807688006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6256403145115462223175162920807688006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12512806290230924446350325841615376012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14664148732976160732053232287477625195956489 : Int) * 1 * (12512806290230924446350325841615376012500000 : Int) = (14664148732976160732053232287477625195956489 : Int) * 6256403145115462223175162920807688006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G029082P05LogArgument / pow2z (1 : Int)) = N3.frac (14664148732976160732053232287477625195956489) (12512806290230924446350325841615376012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12512806290230924446350325841615376012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12512806290230924446350325841615376012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14664148732976160732053232287477625195956489 : Int) * 3 ≤ (4 : Int) * 12512806290230924446350325841615376012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6058778961995215589241606504028628462130533 rfl
  have hBridge42 : (q11EdgeS000G029082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12512806290230924446350325841615376012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12512806290230924446350325841615376012499999 rfl
  have hInt45 : (2 : Int) * 12512806290230924446350325841615376012500000 ≤ (14664148732976160732053232287477625195956489 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18966833618466633303459045179202123562869467 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G029082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G029082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G029082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14664148732976160732053232287477625195956489 : Int) - (Nat.log2 6256403145115462223175162920807688006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G029082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G029082P05LogDown_exact : rdn (q11EdgeS000G029082P05LogArgument / pow2z q11EdgeS000G029082P05LogK) = q11EdgeS000G029082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G029082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G029082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P05LogArgument = N3.frac (14664148732976160732053232287477625195956489) (6256403145115462223175162920807688006250000) := rfl
  have hInt10 : (6256403145115462223175162920807688006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12512806290230924446350325841615376012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14664148732976160732053232287477625195956489 : Int) * 1 * (12512806290230924446350325841615376012500000 : Int) = (14664148732976160732053232287477625195956489 : Int) * 6256403145115462223175162920807688006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P05LogArgument / pow2z q11EdgeS000G029082P05LogK) = N3.frac (14664148732976160732053232287477625195956489) (12512806290230924446350325841615376012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12512806290230924446350325841615376012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1288552037757 : Int) * 12512806290230924446350325841615376012500000 ≤ (14664148732976160732053232287477625195956489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8321198060241826372334866854298089697338464 rfl
  have hInt18 : (14664148732976160732053232287477625195956489 : Int) * 1099511627776 < ((1288552037757 : Int)+1) * 12512806290230924446350325841615376012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4191608229989098074015458987317286315161535 rfl
  have hBridge19 : (rdn (q11EdgeS000G029082P05LogArgument / pow2z q11EdgeS000G029082P05LogK)) = N3.frac (1288552037757) 1099511627776 := root129_rdn_cert (1288552037757 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082P05LogDown = N3.frac (1288552037757) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288552037757 : Int) * 1099511627776 = (1288552037757 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G029082P05LogArgument / pow2z q11EdgeS000G029082P05LogK)) = q11EdgeS000G029082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082P05LogUp_exact : rup (q11EdgeS000G029082P05LogArgument / pow2z q11EdgeS000G029082P05LogK) = q11EdgeS000G029082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G029082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G029082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G029082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P05LogArgument = N3.frac (14664148732976160732053232287477625195956489) (6256403145115462223175162920807688006250000) := rfl
  have hInt10 : (6256403145115462223175162920807688006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12512806290230924446350325841615376012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14664148732976160732053232287477625195956489 : Int) * 1 * (12512806290230924446350325841615376012500000 : Int) = (14664148732976160732053232287477625195956489 : Int) * 6256403145115462223175162920807688006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P05LogArgument / pow2z q11EdgeS000G029082P05LogK) = N3.frac (14664148732976160732053232287477625195956489) (12512806290230924446350325841615376012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12512806290230924446350325841615376012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1288552037758 : Int)-1) * 12512806290230924446350325841615376012500000 < (14664148732976160732053232287477625195956489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8321198060241826372334866854298089697338463 rfl
  have hInt18 : (14664148732976160732053232287477625195956489 : Int) * 1099511627776 ≤ (1288552037758 : Int) * 12512806290230924446350325841615376012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4191608229989098074015458987317286315161536 rfl
  have hBridge19 : (rup (q11EdgeS000G029082P05LogArgument / pow2z q11EdgeS000G029082P05LogK)) = N3.frac (1288552037758) 1099511627776 := root129_rup_cert (1288552037758 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G029082P05LogUp = N3.frac (644276018879) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288552037758 : Int) * 549755813888 = (644276018879 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G029082P05LogArgument / pow2z q11EdgeS000G029082P05LogK)) = q11EdgeS000G029082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G029082P05LogY_exact : logCoordinate q11EdgeS000G029082P05LogDown = q11EdgeS000G029082P05LogY := by
  have hBridge1 : q11EdgeS000G029082P05LogDown = N3.frac (1288552037757) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1288552037757 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (189040409981 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G029082P05LogDown - (1 : Rat)) = N3.frac (189040409981) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1288552037757 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2388063665533 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G029082P05LogDown + (1 : Rat)) = N3.frac (2388063665533) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189040409981 : Int) * 1099511627776 * (2388063665533 : Int) = (189040409981 : Int) * 1099511627776 * (2388063665533 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G029082P05LogDown - (1 : Rat)) / (q11EdgeS000G029082P05LogDown + (1 : Rat))) = N3.frac (189040409981) (2388063665533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G029082P05LogDown = ((q11EdgeS000G029082P05LogDown - (1 : Rat)) / (q11EdgeS000G029082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G029082P05LogDown = N3.frac (189040409981) (2388063665533) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G029082P05LogY = N3.frac (189040409981) (2388063665533) := rfl
  have hInt23 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189040409981 : Int) * 2388063665533 = (189040409981 : Int) * 2388063665533 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G029082P05LogDown = q11EdgeS000G029082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G029082P05LogH0 : Rat := ((2992084355393050564230160824632570128415755320749674720634281668390704344555931284398799299338106373707183974641359240497331796 : Rat) / 2985824020264437819139455416259670137881978016735976546333226126665199603417532419451368220109930458345672441094465033696077255)
def q11EdgeS000G029082P05LogH1 : Rat := ((175181516464963681287862394653788583527531853465467014334367127005097601022397774732936816461721377381 : Rat) / 523567169119749409349452950919871890755412691076007186636404625118535800573892615114108976322137289295)
def q11EdgeS000G029082P05LogH2 : Rat := ((18444192316159015273863062805011468621393267051015373697766090362134035383456 : Rat) / 91808016386642494712922572137185523370506545587939001493205724740141616149655)
def q11EdgeS000G029082P05LogH3 : Rat := ((462214011501958195896186848867520520871558474964905 : Rat) / 3219725135562201729652164491890637426362981615012179)
def q11EdgeS000G029082P05LogH4 : Rat := ((63052955266480050093698228 : Rat) / 564581958993251901125234811)
def q11EdgeS000G029082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082P05LogP1 : Rat := ((35736276605784564420361 : Rat) / 5702848070638908092174089)
def q11EdgeS000G029082P05LogP2 : Rat := ((1277081465645145148306539921238506391911370321 : Rat) / 32522476116789916461132974665561994205686682979921)
def q11EdgeS000G029082P05LogP3 : Rat := ((45638136504415664475103917594049010472457259796446977959780583505881 : Rat) / 185470740175035342854389034620576814889912213308967679784253989374023466969)
def q11EdgeS000G029082P05LogP4 : Rat := ((1630937069894352047690128805775980104592689741730524249374603309384749456083038883999643041 : Rat) / 1057711452767170523938288789737114930819015537527287245730110353774819799139177000230523184489166241)
def q11EdgeS000G029082P05LogP5 : Rat := ((58283618256372358100389524389092426018146252451004457728529541677093039193388535716126751861947960064793072357801 : Rat) / 6031967717705934988160515992443778056327228316638336457238840659929696168520267514043168121434202946152873618372656633729449)
def q11EdgeS000G029082P05LogP6 : Rat := ((2082839503595677646125484978440615411345617998783036701296708389216483347493792291713656095286356606105513834646736818363411473161586161 : Rat) / 34399395461075469161351864246081520650655702017838328802654882236881352760164157913160274675014998504809241242450091604961102941989532525510634046961)
theorem q11EdgeS000G029082P05LogH6_exact : hsum (q11EdgeS000G029082P05LogY ^ 2) 6 0 = q11EdgeS000G029082P05LogH6 := by
  have hBridge1 : q11EdgeS000G029082P05LogY = N3.frac (189040409981) (2388063665533) := rfl
  have hInt2 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189040409981 : Int) * (189040409981 : Int) * (5702848070638908092174089 : Int) = (35736276605784564420361 : Int) * 2388063665533 * 2388063665533 := rfl
  have hBridge6 : (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogY) = N3.frac (35736276605784564420361) (5702848070638908092174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P05LogY ^ 2) = (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogY) := pow_two q11EdgeS000G029082P05LogY
  have hBridge8 : (q11EdgeS000G029082P05LogY ^ 2) = N3.frac (35736276605784564420361) (5702848070638908092174089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G029082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G029082P05LogH5_exact : hsum (q11EdgeS000G029082P05LogY ^ 2) 5 1 = q11EdgeS000G029082P05LogH5 := by
  have hBridge1 : q11EdgeS000G029082P05LogY = N3.frac (189040409981) (2388063665533) := rfl
  have hInt2 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189040409981 : Int) * (189040409981 : Int) * (5702848070638908092174089 : Int) = (35736276605784564420361 : Int) * 2388063665533 * 2388063665533 := rfl
  have hBridge6 : (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogY) = N3.frac (35736276605784564420361) (5702848070638908092174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P05LogY ^ 2) = (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogY) := pow_two q11EdgeS000G029082P05LogY
  have hBridge8 : (q11EdgeS000G029082P05LogY ^ 2) = N3.frac (35736276605784564420361) (5702848070638908092174089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35736276605784564420361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5702848070638908092174089 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G029082P05LogY ^ 2) * q11EdgeS000G029082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082P05LogY ^ 2) * q11EdgeS000G029082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G029082P05LogY ^ 2) * q11EdgeS000G029082P05LogH6)) = q11EdgeS000G029082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P05LogY ^ 2) 5 0 q11EdgeS000G029082P05LogH6 q11EdgeS000G029082P05LogH5 q11EdgeS000G029082P05LogH6_exact hBridge32
theorem q11EdgeS000G029082P05LogH4_exact : hsum (q11EdgeS000G029082P05LogY ^ 2) 4 2 = q11EdgeS000G029082P05LogH4 := by
  have hBridge1 : q11EdgeS000G029082P05LogY = N3.frac (189040409981) (2388063665533) := rfl
  have hInt2 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189040409981 : Int) * (189040409981 : Int) * (5702848070638908092174089 : Int) = (35736276605784564420361 : Int) * 2388063665533 * 2388063665533 := rfl
  have hBridge6 : (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogY) = N3.frac (35736276605784564420361) (5702848070638908092174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P05LogY ^ 2) = (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogY) := pow_two q11EdgeS000G029082P05LogY
  have hBridge8 : (q11EdgeS000G029082P05LogY ^ 2) = N3.frac (35736276605784564420361) (5702848070638908092174089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P05LogH4 = N3.frac (63052955266480050093698228) (564581958993251901125234811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62731328777027989013914979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35736276605784564420361 : Int) * (1 : Int) * (62731328777027989013914979 : Int) = (35736276605784564420361 : Int) * 5702848070638908092174089 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G029082P05LogY ^ 2) * q11EdgeS000G029082P05LogH5) = N3.frac (35736276605784564420361) (62731328777027989013914979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62731328777027989013914979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (564581958993251901125234811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62731328777027989013914979 + (35736276605784564420361 : Int) * 9) * (564581958993251901125234811 : Int) = (63052955266480050093698228 : Int) * 9 * 62731328777027989013914979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082P05LogY ^ 2) * q11EdgeS000G029082P05LogH5)) = N3.frac (63052955266480050093698228) (564581958993251901125234811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (564581958993251901125234811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (564581958993251901125234811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63052955266480050093698228 : Int) * 564581958993251901125234811 = (63052955266480050093698228 : Int) * 564581958993251901125234811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G029082P05LogY ^ 2) * q11EdgeS000G029082P05LogH5)) = q11EdgeS000G029082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P05LogY ^ 2) 4 1 q11EdgeS000G029082P05LogH5 q11EdgeS000G029082P05LogH4 q11EdgeS000G029082P05LogH5_exact hBridge32
theorem q11EdgeS000G029082P05LogH3_exact : hsum (q11EdgeS000G029082P05LogY ^ 2) 3 3 = q11EdgeS000G029082P05LogH3 := by
  have hBridge1 : q11EdgeS000G029082P05LogY = N3.frac (189040409981) (2388063665533) := rfl
  have hInt2 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189040409981 : Int) * (189040409981 : Int) * (5702848070638908092174089 : Int) = (35736276605784564420361 : Int) * 2388063665533 * 2388063665533 := rfl
  have hBridge6 : (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogY) = N3.frac (35736276605784564420361) (5702848070638908092174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P05LogY ^ 2) = (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogY) := pow_two q11EdgeS000G029082P05LogY
  have hBridge8 : (q11EdgeS000G029082P05LogY ^ 2) = N3.frac (35736276605784564420361) (5702848070638908092174089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P05LogH3 = N3.frac (462214011501958195896186848867520520871558474964905) (3219725135562201729652164491890637426362981615012179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P05LogH4 = N3.frac (63052955266480050093698228) (564581958993251901125234811) := rfl
  have hInt19 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (564581958993251901125234811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3219725135562201729652164491890637426362981615012179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35736276605784564420361 : Int) * (63052955266480050093698228 : Int) * (3219725135562201729652164491890637426362981615012179 : Int) = (2253277850215091660163350026000888533989672820308 : Int) * 5702848070638908092174089 * 564581958993251901125234811 := rfl
  have hBridge23 : ((q11EdgeS000G029082P05LogY ^ 2) * q11EdgeS000G029082P05LogH4) = N3.frac (2253277850215091660163350026000888533989672820308) (3219725135562201729652164491890637426362981615012179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3219725135562201729652164491890637426362981615012179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3219725135562201729652164491890637426362981615012179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3219725135562201729652164491890637426362981615012179 + (2253277850215091660163350026000888533989672820308 : Int) * 7) * (3219725135562201729652164491890637426362981615012179 : Int) = (462214011501958195896186848867520520871558474964905 : Int) * 7 * 3219725135562201729652164491890637426362981615012179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082P05LogY ^ 2) * q11EdgeS000G029082P05LogH4)) = N3.frac (462214011501958195896186848867520520871558474964905) (3219725135562201729652164491890637426362981615012179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3219725135562201729652164491890637426362981615012179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3219725135562201729652164491890637426362981615012179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (462214011501958195896186848867520520871558474964905 : Int) * 3219725135562201729652164491890637426362981615012179 = (462214011501958195896186848867520520871558474964905 : Int) * 3219725135562201729652164491890637426362981615012179 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G029082P05LogY ^ 2) * q11EdgeS000G029082P05LogH4)) = q11EdgeS000G029082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P05LogY ^ 2) 3 2 q11EdgeS000G029082P05LogH4 q11EdgeS000G029082P05LogH3 q11EdgeS000G029082P05LogH4_exact hBridge32
theorem q11EdgeS000G029082P05LogH2_exact : hsum (q11EdgeS000G029082P05LogY ^ 2) 2 4 = q11EdgeS000G029082P05LogH2 := by
  have hBridge1 : q11EdgeS000G029082P05LogY = N3.frac (189040409981) (2388063665533) := rfl
  have hInt2 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189040409981 : Int) * (189040409981 : Int) * (5702848070638908092174089 : Int) = (35736276605784564420361 : Int) * 2388063665533 * 2388063665533 := rfl
  have hBridge6 : (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogY) = N3.frac (35736276605784564420361) (5702848070638908092174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P05LogY ^ 2) = (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogY) := pow_two q11EdgeS000G029082P05LogY
  have hBridge8 : (q11EdgeS000G029082P05LogY ^ 2) = N3.frac (35736276605784564420361) (5702848070638908092174089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P05LogH2 = N3.frac (18444192316159015273863062805011468621393267051015373697766090362134035383456) (91808016386642494712922572137185523370506545587939001493205724740141616149655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P05LogH3 = N3.frac (462214011501958195896186848867520520871558474964905) (3219725135562201729652164491890637426362981615012179) := rfl
  have hInt19 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3219725135562201729652164491890637426362981615012179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18361603277328498942584514427437104674101309117587800298641144948028323229931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35736276605784564420361 : Int) * (462214011501958195896186848867520520871558474964905 : Int) * (18361603277328498942584514427437104674101309117587800298641144948028323229931 : Int) = (16517807766103266255709675514872789458391586685514679824989082821142430705 : Int) * 5702848070638908092174089 * 3219725135562201729652164491890637426362981615012179 := rfl
  have hBridge23 : ((q11EdgeS000G029082P05LogY ^ 2) * q11EdgeS000G029082P05LogH3) = N3.frac (16517807766103266255709675514872789458391586685514679824989082821142430705) (18361603277328498942584514427437104674101309117587800298641144948028323229931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18361603277328498942584514427437104674101309117587800298641144948028323229931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91808016386642494712922572137185523370506545587939001493205724740141616149655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18361603277328498942584514427437104674101309117587800298641144948028323229931 + (16517807766103266255709675514872789458391586685514679824989082821142430705 : Int) * 5) * (91808016386642494712922572137185523370506545587939001493205724740141616149655 : Int) = (18444192316159015273863062805011468621393267051015373697766090362134035383456 : Int) * 5 * 18361603277328498942584514427437104674101309117587800298641144948028323229931 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082P05LogY ^ 2) * q11EdgeS000G029082P05LogH3)) = N3.frac (18444192316159015273863062805011468621393267051015373697766090362134035383456) (91808016386642494712922572137185523370506545587939001493205724740141616149655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91808016386642494712922572137185523370506545587939001493205724740141616149655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91808016386642494712922572137185523370506545587939001493205724740141616149655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18444192316159015273863062805011468621393267051015373697766090362134035383456 : Int) * 91808016386642494712922572137185523370506545587939001493205724740141616149655 = (18444192316159015273863062805011468621393267051015373697766090362134035383456 : Int) * 91808016386642494712922572137185523370506545587939001493205724740141616149655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G029082P05LogY ^ 2) * q11EdgeS000G029082P05LogH3)) = q11EdgeS000G029082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P05LogY ^ 2) 2 3 q11EdgeS000G029082P05LogH3 q11EdgeS000G029082P05LogH2 q11EdgeS000G029082P05LogH3_exact hBridge32
theorem q11EdgeS000G029082P05LogH1_exact : hsum (q11EdgeS000G029082P05LogY ^ 2) 1 5 = q11EdgeS000G029082P05LogH1 := by
  have hBridge1 : q11EdgeS000G029082P05LogY = N3.frac (189040409981) (2388063665533) := rfl
  have hInt2 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189040409981 : Int) * (189040409981 : Int) * (5702848070638908092174089 : Int) = (35736276605784564420361 : Int) * 2388063665533 * 2388063665533 := rfl
  have hBridge6 : (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogY) = N3.frac (35736276605784564420361) (5702848070638908092174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P05LogY ^ 2) = (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogY) := pow_two q11EdgeS000G029082P05LogY
  have hBridge8 : (q11EdgeS000G029082P05LogY ^ 2) = N3.frac (35736276605784564420361) (5702848070638908092174089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P05LogH1 = N3.frac (175181516464963681287862394653788583527531853465467014334367127005097601022397774732936816461721377381) (523567169119749409349452950919871890755412691076007186636404625118535800573892615114108976322137289295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P05LogH2 = N3.frac (18444192316159015273863062805011468621393267051015373697766090362134035383456) (91808016386642494712922572137185523370506545587939001493205724740141616149655) := rfl
  have hInt19 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91808016386642494712922572137185523370506545587939001493205724740141616149655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (523567169119749409349452950919871890755412691076007186636404625118535800573892615114108976322137289295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35736276605784564420361 : Int) * (18444192316159015273863062805011468621393267051015373697766090362134035383456 : Int) * (523567169119749409349452950919871890755412691076007186636404625118535800573892615114108976322137289295 : Int) = (659126758380544838044744347164619942394289773464618788898918632252334164433569694900491021008947616 : Int) * 5702848070638908092174089 * 91808016386642494712922572137185523370506545587939001493205724740141616149655 := rfl
  have hBridge23 : ((q11EdgeS000G029082P05LogY ^ 2) * q11EdgeS000G029082P05LogH2) = N3.frac (659126758380544838044744347164619942394289773464618788898918632252334164433569694900491021008947616) (523567169119749409349452950919871890755412691076007186636404625118535800573892615114108976322137289295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (523567169119749409349452950919871890755412691076007186636404625118535800573892615114108976322137289295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (523567169119749409349452950919871890755412691076007186636404625118535800573892615114108976322137289295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 523567169119749409349452950919871890755412691076007186636404625118535800573892615114108976322137289295 + (659126758380544838044744347164619942394289773464618788898918632252334164433569694900491021008947616 : Int) * 3) * (523567169119749409349452950919871890755412691076007186636404625118535800573892615114108976322137289295 : Int) = (175181516464963681287862394653788583527531853465467014334367127005097601022397774732936816461721377381 : Int) * 3 * 523567169119749409349452950919871890755412691076007186636404625118535800573892615114108976322137289295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082P05LogY ^ 2) * q11EdgeS000G029082P05LogH2)) = N3.frac (175181516464963681287862394653788583527531853465467014334367127005097601022397774732936816461721377381) (523567169119749409349452950919871890755412691076007186636404625118535800573892615114108976322137289295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (523567169119749409349452950919871890755412691076007186636404625118535800573892615114108976322137289295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (523567169119749409349452950919871890755412691076007186636404625118535800573892615114108976322137289295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (175181516464963681287862394653788583527531853465467014334367127005097601022397774732936816461721377381 : Int) * 523567169119749409349452950919871890755412691076007186636404625118535800573892615114108976322137289295 = (175181516464963681287862394653788583527531853465467014334367127005097601022397774732936816461721377381 : Int) * 523567169119749409349452950919871890755412691076007186636404625118535800573892615114108976322137289295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G029082P05LogY ^ 2) * q11EdgeS000G029082P05LogH2)) = q11EdgeS000G029082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P05LogY ^ 2) 1 4 q11EdgeS000G029082P05LogH2 q11EdgeS000G029082P05LogH1 q11EdgeS000G029082P05LogH2_exact hBridge32
theorem q11EdgeS000G029082P05LogH0_exact : hsum (q11EdgeS000G029082P05LogY ^ 2) 0 6 = q11EdgeS000G029082P05LogH0 := by
  have hBridge1 : q11EdgeS000G029082P05LogY = N3.frac (189040409981) (2388063665533) := rfl
  have hInt2 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189040409981 : Int) * (189040409981 : Int) * (5702848070638908092174089 : Int) = (35736276605784564420361 : Int) * 2388063665533 * 2388063665533 := rfl
  have hBridge6 : (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogY) = N3.frac (35736276605784564420361) (5702848070638908092174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P05LogY ^ 2) = (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogY) := pow_two q11EdgeS000G029082P05LogY
  have hBridge8 : (q11EdgeS000G029082P05LogY ^ 2) = N3.frac (35736276605784564420361) (5702848070638908092174089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G029082P05LogH0 = N3.frac (2992084355393050564230160824632570128415755320749674720634281668390704344555931284398799299338106373707183974641359240497331796) (2985824020264437819139455416259670137881978016735976546333226126665199603417532419451368220109930458345672441094465033696077255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G029082P05LogH1 = N3.frac (175181516464963681287862394653788583527531853465467014334367127005097601022397774732936816461721377381) (523567169119749409349452950919871890755412691076007186636404625118535800573892615114108976322137289295) := rfl
  have hInt19 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (523567169119749409349452950919871890755412691076007186636404625118535800573892615114108976322137289295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2985824020264437819139455416259670137881978016735976546333226126665199603417532419451368220109930458345672441094465033696077255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35736276605784564420361 : Int) * (175181516464963681287862394653788583527531853465467014334367127005097601022397774732936816461721377381 : Int) * (2985824020264437819139455416259670137881978016735976546333226126665199603417532419451368220109930458345672441094465033696077255 : Int) = (6260335128612745090705408372899990533777304013698174301055541725504741138398864947431079228175915361511533546894206801254541 : Int) * 5702848070638908092174089 * 523567169119749409349452950919871890755412691076007186636404625118535800573892615114108976322137289295 := rfl
  have hBridge23 : ((q11EdgeS000G029082P05LogY ^ 2) * q11EdgeS000G029082P05LogH1) = N3.frac (6260335128612745090705408372899990533777304013698174301055541725504741138398864947431079228175915361511533546894206801254541) (2985824020264437819139455416259670137881978016735976546333226126665199603417532419451368220109930458345672441094465033696077255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2985824020264437819139455416259670137881978016735976546333226126665199603417532419451368220109930458345672441094465033696077255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2985824020264437819139455416259670137881978016735976546333226126665199603417532419451368220109930458345672441094465033696077255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2985824020264437819139455416259670137881978016735976546333226126665199603417532419451368220109930458345672441094465033696077255 + (6260335128612745090705408372899990533777304013698174301055541725504741138398864947431079228175915361511533546894206801254541 : Int) * 1) * (2985824020264437819139455416259670137881978016735976546333226126665199603417532419451368220109930458345672441094465033696077255 : Int) = (2992084355393050564230160824632570128415755320749674720634281668390704344555931284398799299338106373707183974641359240497331796 : Int) * 1 * 2985824020264437819139455416259670137881978016735976546333226126665199603417532419451368220109930458345672441094465033696077255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082P05LogY ^ 2) * q11EdgeS000G029082P05LogH1)) = N3.frac (2992084355393050564230160824632570128415755320749674720634281668390704344555931284398799299338106373707183974641359240497331796) (2985824020264437819139455416259670137881978016735976546333226126665199603417532419451368220109930458345672441094465033696077255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2985824020264437819139455416259670137881978016735976546333226126665199603417532419451368220109930458345672441094465033696077255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2985824020264437819139455416259670137881978016735976546333226126665199603417532419451368220109930458345672441094465033696077255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2992084355393050564230160824632570128415755320749674720634281668390704344555931284398799299338106373707183974641359240497331796 : Int) * 2985824020264437819139455416259670137881978016735976546333226126665199603417532419451368220109930458345672441094465033696077255 = (2992084355393050564230160824632570128415755320749674720634281668390704344555931284398799299338106373707183974641359240497331796 : Int) * 2985824020264437819139455416259670137881978016735976546333226126665199603417532419451368220109930458345672441094465033696077255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G029082P05LogY ^ 2) * q11EdgeS000G029082P05LogH1)) = q11EdgeS000G029082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G029082P05LogY ^ 2) 0 5 q11EdgeS000G029082P05LogH1 q11EdgeS000G029082P05LogH0 q11EdgeS000G029082P05LogH1_exact hBridge32
theorem q11EdgeS000G029082P05LogP0_exact : (q11EdgeS000G029082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G029082P05LogP0 := by
  have hBridge1 : q11EdgeS000G029082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G029082P05LogP1_exact : (q11EdgeS000G029082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G029082P05LogP1 := by
  have hBridge1 : q11EdgeS000G029082P05LogP1 = N3.frac (35736276605784564420361) (5702848070638908092174089) := rfl
  have hBridge2 : q11EdgeS000G029082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082P05LogY = N3.frac (189040409981) (2388063665533) := rfl
  have hInt4 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189040409981 : Int) * (189040409981 : Int) * (5702848070638908092174089 : Int) = (35736276605784564420361 : Int) * 2388063665533 * 2388063665533 := rfl
  have hBridge8 : (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogY) = N3.frac (35736276605784564420361) (5702848070638908092174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P05LogY ^ 2) = (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogY) := pow_two q11EdgeS000G029082P05LogY
  have hBridge10 : (q11EdgeS000G029082P05LogY ^ 2) = N3.frac (35736276605784564420361) (5702848070638908092174089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35736276605784564420361 : Int) * (5702848070638908092174089 : Int) = (35736276605784564420361 : Int) * 1 * 5702848070638908092174089 := rfl
  have hBridge15 : (q11EdgeS000G029082P05LogP0 * (q11EdgeS000G029082P05LogY ^ 2)) = N3.frac (35736276605784564420361) (5702848070638908092174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35736276605784564420361 : Int) * 5702848070638908092174089 = (35736276605784564420361 : Int) * 5702848070638908092174089 := rfl
  have hBridge19 : (q11EdgeS000G029082P05LogP0 * (q11EdgeS000G029082P05LogY ^ 2)) = q11EdgeS000G029082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P05LogY ^ 2) 0 q11EdgeS000G029082P05LogP0 q11EdgeS000G029082P05LogP1 q11EdgeS000G029082P05LogP0_exact hBridge19
theorem q11EdgeS000G029082P05LogP2_exact : (q11EdgeS000G029082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G029082P05LogP2 := by
  have hBridge1 : q11EdgeS000G029082P05LogP2 = N3.frac (1277081465645145148306539921238506391911370321) (32522476116789916461132974665561994205686682979921) := rfl
  have hBridge2 : q11EdgeS000G029082P05LogP1 = N3.frac (35736276605784564420361) (5702848070638908092174089) := rfl
  have hBridge3 : q11EdgeS000G029082P05LogY = N3.frac (189040409981) (2388063665533) := rfl
  have hInt4 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189040409981 : Int) * (189040409981 : Int) * (5702848070638908092174089 : Int) = (35736276605784564420361 : Int) * 2388063665533 * 2388063665533 := rfl
  have hBridge8 : (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogY) = N3.frac (35736276605784564420361) (5702848070638908092174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P05LogY ^ 2) = (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogY) := pow_two q11EdgeS000G029082P05LogY
  have hBridge10 : (q11EdgeS000G029082P05LogY ^ 2) = N3.frac (35736276605784564420361) (5702848070638908092174089) := hBridge9.trans hBridge8
  have hInt11 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32522476116789916461132974665561994205686682979921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35736276605784564420361 : Int) * (35736276605784564420361 : Int) * (32522476116789916461132974665561994205686682979921 : Int) = (1277081465645145148306539921238506391911370321 : Int) * 5702848070638908092174089 * 5702848070638908092174089 := rfl
  have hBridge15 : (q11EdgeS000G029082P05LogP1 * (q11EdgeS000G029082P05LogY ^ 2)) = N3.frac (1277081465645145148306539921238506391911370321) (32522476116789916461132974665561994205686682979921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32522476116789916461132974665561994205686682979921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32522476116789916461132974665561994205686682979921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1277081465645145148306539921238506391911370321 : Int) * 32522476116789916461132974665561994205686682979921 = (1277081465645145148306539921238506391911370321 : Int) * 32522476116789916461132974665561994205686682979921 := rfl
  have hBridge19 : (q11EdgeS000G029082P05LogP1 * (q11EdgeS000G029082P05LogY ^ 2)) = q11EdgeS000G029082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P05LogY ^ 2) 1 q11EdgeS000G029082P05LogP1 q11EdgeS000G029082P05LogP2 q11EdgeS000G029082P05LogP1_exact hBridge19
theorem q11EdgeS000G029082P05LogP3_exact : (q11EdgeS000G029082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G029082P05LogP3 := by
  have hBridge1 : q11EdgeS000G029082P05LogP3 = N3.frac (45638136504415664475103917594049010472457259796446977959780583505881) (185470740175035342854389034620576814889912213308967679784253989374023466969) := rfl
  have hBridge2 : q11EdgeS000G029082P05LogP2 = N3.frac (1277081465645145148306539921238506391911370321) (32522476116789916461132974665561994205686682979921) := rfl
  have hBridge3 : q11EdgeS000G029082P05LogY = N3.frac (189040409981) (2388063665533) := rfl
  have hInt4 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189040409981 : Int) * (189040409981 : Int) * (5702848070638908092174089 : Int) = (35736276605784564420361 : Int) * 2388063665533 * 2388063665533 := rfl
  have hBridge8 : (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogY) = N3.frac (35736276605784564420361) (5702848070638908092174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P05LogY ^ 2) = (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogY) := pow_two q11EdgeS000G029082P05LogY
  have hBridge10 : (q11EdgeS000G029082P05LogY ^ 2) = N3.frac (35736276605784564420361) (5702848070638908092174089) := hBridge9.trans hBridge8
  have hInt11 : (32522476116789916461132974665561994205686682979921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185470740175035342854389034620576814889912213308967679784253989374023466969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1277081465645145148306539921238506391911370321 : Int) * (35736276605784564420361 : Int) * (185470740175035342854389034620576814889912213308967679784253989374023466969 : Int) = (45638136504415664475103917594049010472457259796446977959780583505881 : Int) * 32522476116789916461132974665561994205686682979921 * 5702848070638908092174089 := rfl
  have hBridge15 : (q11EdgeS000G029082P05LogP2 * (q11EdgeS000G029082P05LogY ^ 2)) = N3.frac (45638136504415664475103917594049010472457259796446977959780583505881) (185470740175035342854389034620576814889912213308967679784253989374023466969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185470740175035342854389034620576814889912213308967679784253989374023466969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185470740175035342854389034620576814889912213308967679784253989374023466969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45638136504415664475103917594049010472457259796446977959780583505881 : Int) * 185470740175035342854389034620576814889912213308967679784253989374023466969 = (45638136504415664475103917594049010472457259796446977959780583505881 : Int) * 185470740175035342854389034620576814889912213308967679784253989374023466969 := rfl
  have hBridge19 : (q11EdgeS000G029082P05LogP2 * (q11EdgeS000G029082P05LogY ^ 2)) = q11EdgeS000G029082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P05LogY ^ 2) 2 q11EdgeS000G029082P05LogP2 q11EdgeS000G029082P05LogP3 q11EdgeS000G029082P05LogP2_exact hBridge19
theorem q11EdgeS000G029082P05LogP4_exact : (q11EdgeS000G029082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G029082P05LogP4 := by
  have hBridge1 : q11EdgeS000G029082P05LogP4 = N3.frac (1630937069894352047690128805775980104592689741730524249374603309384749456083038883999643041) (1057711452767170523938288789737114930819015537527287245730110353774819799139177000230523184489166241) := rfl
  have hBridge2 : q11EdgeS000G029082P05LogP3 = N3.frac (45638136504415664475103917594049010472457259796446977959780583505881) (185470740175035342854389034620576814889912213308967679784253989374023466969) := rfl
  have hBridge3 : q11EdgeS000G029082P05LogY = N3.frac (189040409981) (2388063665533) := rfl
  have hInt4 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189040409981 : Int) * (189040409981 : Int) * (5702848070638908092174089 : Int) = (35736276605784564420361 : Int) * 2388063665533 * 2388063665533 := rfl
  have hBridge8 : (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogY) = N3.frac (35736276605784564420361) (5702848070638908092174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P05LogY ^ 2) = (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogY) := pow_two q11EdgeS000G029082P05LogY
  have hBridge10 : (q11EdgeS000G029082P05LogY ^ 2) = N3.frac (35736276605784564420361) (5702848070638908092174089) := hBridge9.trans hBridge8
  have hInt11 : (185470740175035342854389034620576814889912213308967679784253989374023466969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1057711452767170523938288789737114930819015537527287245730110353774819799139177000230523184489166241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45638136504415664475103917594049010472457259796446977959780583505881 : Int) * (35736276605784564420361 : Int) * (1057711452767170523938288789737114930819015537527287245730110353774819799139177000230523184489166241 : Int) = (1630937069894352047690128805775980104592689741730524249374603309384749456083038883999643041 : Int) * 185470740175035342854389034620576814889912213308967679784253989374023466969 * 5702848070638908092174089 := rfl
  have hBridge15 : (q11EdgeS000G029082P05LogP3 * (q11EdgeS000G029082P05LogY ^ 2)) = N3.frac (1630937069894352047690128805775980104592689741730524249374603309384749456083038883999643041) (1057711452767170523938288789737114930819015537527287245730110353774819799139177000230523184489166241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1057711452767170523938288789737114930819015537527287245730110353774819799139177000230523184489166241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1057711452767170523938288789737114930819015537527287245730110353774819799139177000230523184489166241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1630937069894352047690128805775980104592689741730524249374603309384749456083038883999643041 : Int) * 1057711452767170523938288789737114930819015537527287245730110353774819799139177000230523184489166241 = (1630937069894352047690128805775980104592689741730524249374603309384749456083038883999643041 : Int) * 1057711452767170523938288789737114930819015537527287245730110353774819799139177000230523184489166241 := rfl
  have hBridge19 : (q11EdgeS000G029082P05LogP3 * (q11EdgeS000G029082P05LogY ^ 2)) = q11EdgeS000G029082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P05LogY ^ 2) 3 q11EdgeS000G029082P05LogP3 q11EdgeS000G029082P05LogP4 q11EdgeS000G029082P05LogP3_exact hBridge19
theorem q11EdgeS000G029082P05LogP5_exact : (q11EdgeS000G029082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G029082P05LogP5 := by
  have hBridge1 : q11EdgeS000G029082P05LogP5 = N3.frac (58283618256372358100389524389092426018146252451004457728529541677093039193388535716126751861947960064793072357801) (6031967717705934988160515992443778056327228316638336457238840659929696168520267514043168121434202946152873618372656633729449) := rfl
  have hBridge2 : q11EdgeS000G029082P05LogP4 = N3.frac (1630937069894352047690128805775980104592689741730524249374603309384749456083038883999643041) (1057711452767170523938288789737114930819015537527287245730110353774819799139177000230523184489166241) := rfl
  have hBridge3 : q11EdgeS000G029082P05LogY = N3.frac (189040409981) (2388063665533) := rfl
  have hInt4 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189040409981 : Int) * (189040409981 : Int) * (5702848070638908092174089 : Int) = (35736276605784564420361 : Int) * 2388063665533 * 2388063665533 := rfl
  have hBridge8 : (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogY) = N3.frac (35736276605784564420361) (5702848070638908092174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P05LogY ^ 2) = (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogY) := pow_two q11EdgeS000G029082P05LogY
  have hBridge10 : (q11EdgeS000G029082P05LogY ^ 2) = N3.frac (35736276605784564420361) (5702848070638908092174089) := hBridge9.trans hBridge8
  have hInt11 : (1057711452767170523938288789737114930819015537527287245730110353774819799139177000230523184489166241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6031967717705934988160515992443778056327228316638336457238840659929696168520267514043168121434202946152873618372656633729449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1630937069894352047690128805775980104592689741730524249374603309384749456083038883999643041 : Int) * (35736276605784564420361 : Int) * (6031967717705934988160515992443778056327228316638336457238840659929696168520267514043168121434202946152873618372656633729449 : Int) = (58283618256372358100389524389092426018146252451004457728529541677093039193388535716126751861947960064793072357801 : Int) * 1057711452767170523938288789737114930819015537527287245730110353774819799139177000230523184489166241 * 5702848070638908092174089 := rfl
  have hBridge15 : (q11EdgeS000G029082P05LogP4 * (q11EdgeS000G029082P05LogY ^ 2)) = N3.frac (58283618256372358100389524389092426018146252451004457728529541677093039193388535716126751861947960064793072357801) (6031967717705934988160515992443778056327228316638336457238840659929696168520267514043168121434202946152873618372656633729449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6031967717705934988160515992443778056327228316638336457238840659929696168520267514043168121434202946152873618372656633729449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6031967717705934988160515992443778056327228316638336457238840659929696168520267514043168121434202946152873618372656633729449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58283618256372358100389524389092426018146252451004457728529541677093039193388535716126751861947960064793072357801 : Int) * 6031967717705934988160515992443778056327228316638336457238840659929696168520267514043168121434202946152873618372656633729449 = (58283618256372358100389524389092426018146252451004457728529541677093039193388535716126751861947960064793072357801 : Int) * 6031967717705934988160515992443778056327228316638336457238840659929696168520267514043168121434202946152873618372656633729449 := rfl
  have hBridge19 : (q11EdgeS000G029082P05LogP4 * (q11EdgeS000G029082P05LogY ^ 2)) = q11EdgeS000G029082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P05LogY ^ 2) 4 q11EdgeS000G029082P05LogP4 q11EdgeS000G029082P05LogP5 q11EdgeS000G029082P05LogP4_exact hBridge19
theorem q11EdgeS000G029082P05LogP6_exact : (q11EdgeS000G029082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G029082P05LogP6 := by
  have hBridge1 : q11EdgeS000G029082P05LogP6 = N3.frac (2082839503595677646125484978440615411345617998783036701296708389216483347493792291713656095286356606105513834646736818363411473161586161) (34399395461075469161351864246081520650655702017838328802654882236881352760164157913160274675014998504809241242450091604961102941989532525510634046961) := rfl
  have hBridge2 : q11EdgeS000G029082P05LogP5 = N3.frac (58283618256372358100389524389092426018146252451004457728529541677093039193388535716126751861947960064793072357801) (6031967717705934988160515992443778056327228316638336457238840659929696168520267514043168121434202946152873618372656633729449) := rfl
  have hBridge3 : q11EdgeS000G029082P05LogY = N3.frac (189040409981) (2388063665533) := rfl
  have hInt4 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189040409981 : Int) * (189040409981 : Int) * (5702848070638908092174089 : Int) = (35736276605784564420361 : Int) * 2388063665533 * 2388063665533 := rfl
  have hBridge8 : (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogY) = N3.frac (35736276605784564420361) (5702848070638908092174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P05LogY ^ 2) = (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogY) := pow_two q11EdgeS000G029082P05LogY
  have hBridge10 : (q11EdgeS000G029082P05LogY ^ 2) = N3.frac (35736276605784564420361) (5702848070638908092174089) := hBridge9.trans hBridge8
  have hInt11 : (6031967717705934988160515992443778056327228316638336457238840659929696168520267514043168121434202946152873618372656633729449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34399395461075469161351864246081520650655702017838328802654882236881352760164157913160274675014998504809241242450091604961102941989532525510634046961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58283618256372358100389524389092426018146252451004457728529541677093039193388535716126751861947960064793072357801 : Int) * (35736276605784564420361 : Int) * (34399395461075469161351864246081520650655702017838328802654882236881352760164157913160274675014998504809241242450091604961102941989532525510634046961 : Int) = (2082839503595677646125484978440615411345617998783036701296708389216483347493792291713656095286356606105513834646736818363411473161586161 : Int) * 6031967717705934988160515992443778056327228316638336457238840659929696168520267514043168121434202946152873618372656633729449 * 5702848070638908092174089 := rfl
  have hBridge15 : (q11EdgeS000G029082P05LogP5 * (q11EdgeS000G029082P05LogY ^ 2)) = N3.frac (2082839503595677646125484978440615411345617998783036701296708389216483347493792291713656095286356606105513834646736818363411473161586161) (34399395461075469161351864246081520650655702017838328802654882236881352760164157913160274675014998504809241242450091604961102941989532525510634046961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34399395461075469161351864246081520650655702017838328802654882236881352760164157913160274675014998504809241242450091604961102941989532525510634046961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34399395461075469161351864246081520650655702017838328802654882236881352760164157913160274675014998504809241242450091604961102941989532525510634046961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2082839503595677646125484978440615411345617998783036701296708389216483347493792291713656095286356606105513834646736818363411473161586161 : Int) * 34399395461075469161351864246081520650655702017838328802654882236881352760164157913160274675014998504809241242450091604961102941989532525510634046961 = (2082839503595677646125484978440615411345617998783036701296708389216483347493792291713656095286356606105513834646736818363411473161586161 : Int) * 34399395461075469161351864246081520650655702017838328802654882236881352760164157913160274675014998504809241242450091604961102941989532525510634046961 := rfl
  have hBridge19 : (q11EdgeS000G029082P05LogP5 * (q11EdgeS000G029082P05LogY ^ 2)) = q11EdgeS000G029082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P05LogY ^ 2) 5 q11EdgeS000G029082P05LogP5 q11EdgeS000G029082P05LogP6 q11EdgeS000G029082P05LogP5_exact hBridge19
def q11EdgeS000G029082P05LogPositive : QI := ⟨((468282118099 : Rat) / 549755813888), ((117070529525 : Rat) / 137438953472)⟩
theorem q11EdgeS000G029082P05LogPositive_exact : logPos q11EdgeS000G029082P05LogArgument q11EdgeS000G029082P05LogK = q11EdgeS000G029082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G029082P05LogArgument q11EdgeS000G029082P05LogK q11EdgeS000G029082P05LogDown q11EdgeS000G029082P05LogUp q11EdgeS000G029082P05LogY q11EdgeS000G029082P05LogH0 q11EdgeS000G029082P05LogP6 q11EdgeS000G029082P05LogPositive
    q11EdgeS000G029082P05LogDown_exact q11EdgeS000G029082P05LogUp_exact q11EdgeS000G029082P05LogY_exact q11EdgeS000G029082P05LogH0_exact q11EdgeS000G029082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P05LogDown = N3.frac (1288552037757) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G029082P05LogUp = N3.frac (644276018879) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G029082P05LogY = N3.frac (189040409981) (2388063665533) := rfl
  have hBridge7 : q11EdgeS000G029082P05LogH0 = N3.frac (2992084355393050564230160824632570128415755320749674720634281668390704344555931284398799299338106373707183974641359240497331796) (2985824020264437819139455416259670137881978016735976546333226126665199603417532419451368220109930458345672441094465033696077255) := rfl
  have hBridge8 : q11EdgeS000G029082P05LogP6 = N3.frac (2082839503595677646125484978440615411345617998783036701296708389216483347493792291713656095286356606105513834646736818363411473161586161) (34399395461075469161351864246081520650655702017838328802654882236881352760164157913160274675014998504809241242450091604961102941989532525510634046961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1288552037757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1288552037756 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G029082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2388063665533 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2388063665532 rfl
  have hInt15 : (0 : Int) * 2388063665533 ≤ (189040409981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189040409981 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G029082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2985824020264437819139455416259670137881978016735976546333226126665199603417532419451368220109930458345672441094465033696077255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7130337854469171850339720405058498198027895943587041771510841794513460318406370383472896460547826494570689300867788190685952608658448751915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189040409981 : Int) * (2992084355393050564230160824632570128415755320749674720634281668390704344555931284398799299338106373707183974641359240497331796 : Int) * (7130337854469171850339720405058498198027895943587041771510841794513460318406370383472896460547826494570689300867788190685952608658448751915 : Int) = (565624853241238387060332975934106100761448203854300665461096246956011437784211135388012928651011170821795257411195658262718381052427055876 : Int) * 2388063665533 * 2985824020264437819139455416259670137881978016735976546333226126665199603417532419451368220109930458345672441094465033696077255 := rfl
  have hBridge21 : (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogH0) = N3.frac (565624853241238387060332975934106100761448203854300665461096246956011437784211135388012928651011170821795257411195658262718381052427055876) (7130337854469171850339720405058498198027895943587041771510841794513460318406370383472896460547826494570689300867788190685952608658448751915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (7130337854469171850339720405058498198027895943587041771510841794513460318406370383472896460547826494570689300867788190685952608658448751915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7130337854469171850339720405058498198027895943587041771510841794513460318406370383472896460547826494570689300867788190685952608658448751915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (565624853241238387060332975934106100761448203854300665461096246956011437784211135388012928651011170821795257411195658262718381052427055876 : Int) * (7130337854469171850339720405058498198027895943587041771510841794513460318406370383472896460547826494570689300867788190685952608658448751915 : Int) = (1131249706482476774120665951868212201522896407708601330922192493912022875568422270776025857302022341643590514822391316525436762104854111752 : Int) * 1 * 7130337854469171850339720405058498198027895943587041771510841794513460318406370383472896460547826494570689300867788190685952608658448751915 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogH0)) = N3.frac (1131249706482476774120665951868212201522896407708601330922192493912022875568422270776025857302022341643590514822391316525436762104854111752) (7130337854469171850339720405058498198027895943587041771510841794513460318406370383472896460547826494570689300867788190685952608658448751915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34399395461075469161351864246081520650655702017838328802654882236881352760164157913160274675014998504809241242450091604961102941989532525510634046961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (82147946416895127507805634349080441736939490920666384033450909056565333674853245968907773440537427661147270970377844919955042499534073302588051574756635719095213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189040409981 : Int) * (2082839503595677646125484978440615411345617998783036701296708389216483347493792291713656095286356606105513834646736818363411473161586161 : Int) * (82147946416895127507805634349080441736939490920666384033450909056565333674853245968907773440537427661147270970377844919955042499534073302588051574756635719095213 : Int) = (393740833684349425883078716496870883422722585377758017081299588223286131373285783678007097309372454413954063046286570447226834336265426135695872941 : Int) * 2388063665533 * 34399395461075469161351864246081520650655702017838328802654882236881352760164157913160274675014998504809241242450091604961102941989532525510634046961 := rfl
  have hBridge31 : (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogP6) = N3.frac (393740833684349425883078716496870883422722585377758017081299588223286131373285783678007097309372454413954063046286570447226834336265426135695872941) (82147946416895127507805634349080441736939490920666384033450909056565333674853245968907773440537427661147270970377844919955042499534073302588051574756635719095213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2388063665533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (189040409981 : Int) * (189040409981 : Int) * (5702848070638908092174089 : Int) = (35736276605784564420361 : Int) * 2388063665533 * 2388063665533 := rfl
  have hBridge36 : (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogY) = N3.frac (35736276605784564420361) (5702848070638908092174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G029082P05LogY ^ 2) = (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogY) := pow_two q11EdgeS000G029082P05LogY
  have hBridge38 : (q11EdgeS000G029082P05LogY ^ 2) = N3.frac (35736276605784564420361) (5702848070638908092174089) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5702848070638908092174089 - (35736276605784564420361 : Int) * 1) * (5702848070638908092174089 : Int) = (5667111794033123527753728 : Int) * 1 * 5702848070638908092174089 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G029082P05LogY ^ 2)) = N3.frac (5667111794033123527753728) (5702848070638908092174089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (82147946416895127507805634349080441736939490920666384033450909056565333674853245968907773440537427661147270970377844919955042499534073302588051574756635719095213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5702848070638908092174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81633175253541578477351513917161979891704847527298269043926283921802215114186577179245975022529706675799292874257528563022151090065262619929367342103208212299776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5667111794033123527753728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (393740833684349425883078716496870883422722585377758017081299588223286131373285783678007097309372454413954063046286570447226834336265426135695872941 : Int) * 5702848070638908092174089 * (81633175253541578477351513917161979891704847527298269043926283921802215114186577179245975022529706675799292874257528563022151090065262619929367342103208212299776 : Int) = (393740833684349425883078716496870883422722585377758017081299588223286131373285783678007097309372454413954063046286570447226834336265426135695872941 : Int) * 82147946416895127507805634349080441736939490920666384033450909056565333674853245968907773440537427661147270970377844919955042499534073302588051574756635719095213 * (5667111794033123527753728 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogP6) / ((1 : Rat) - (q11EdgeS000G029082P05LogY ^ 2))) = N3.frac (393740833684349425883078716496870883422722585377758017081299588223286131373285783678007097309372454413954063046286570447226834336265426135695872941) (81633175253541578477351513917161979891704847527298269043926283921802215114186577179245975022529706675799292874257528563022151090065262619929367342103208212299776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81633175253541578477351513917161979891704847527298269043926283921802215114186577179245975022529706675799292874257528563022151090065262619929367342103208212299776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40816587626770789238675756958580989945852423763649134521963141960901107557093288589622987511264853337899646437128764281511075545032631309964683671051604106149888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (393740833684349425883078716496870883422722585377758017081299588223286131373285783678007097309372454413954063046286570447226834336265426135695872941 : Int) * (40816587626770789238675756958580989945852423763649134521963141960901107557093288589622987511264853337899646437128764281511075545032631309964683671051604106149888 : Int) = (393740833684349425883078716496870883422722585377758017081299588223286131373285783678007097309372454413954063046286570447226834336265426135695872941 : Int) * 1 * 81633175253541578477351513917161979891704847527298269043926283921802215114186577179245975022529706675799292874257528563022151090065262619929367342103208212299776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogP6) / ((1 : Rat) - (q11EdgeS000G029082P05LogY ^ 2)))) = N3.frac (393740833684349425883078716496870883422722585377758017081299588223286131373285783678007097309372454413954063046286570447226834336265426135695872941) (40816587626770789238675756958580989945852423763649134521963141960901107557093288589622987511264853337899646437128764281511075545032631309964683671051604106149888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G029082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G029082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G029082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G029082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((644276018879 : Int) * 1099511627776 - (1288552037757 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G029082P05LogUp - q11EdgeS000G029082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1288552037757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1288552037757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1288552037757 : Int) = (1 : Int) * 1099511627776 * (1288552037757 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G029082P05LogUp - q11EdgeS000G029082P05LogDown) / q11EdgeS000G029082P05LogDown) = N3.frac (1) (1288552037757) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (7130337854469171850339720405058498198027895943587041771510841794513460318406370383472896460547826494570689300867788190685952608658448751915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40816587626770789238675756958580989945852423763649134521963141960901107557093288589622987511264853337899646437128764281511075545032631309964683671051604106149888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6734736958417180224381499898165863341065649921002107196123918423548682746920392617287792939358700800753441662126246106449327464930384166144172805723514677514731520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1131249706482476774120665951868212201522896407708601330922192493912022875568422270776025857302022341643590514822391316525436762104854111752 : Int) * 40816587626770789238675756958580989945852423763649134521963141960901107557093288589622987511264853337899646437128764281511075545032631309964683671051604106149888 - (393740833684349425883078716496870883422722585377758017081299588223286131373285783678007097309372454413954063046286570447226834336265426135695872941 : Int) * 7130337854469171850339720405058498198027895943587041771510841794513460318406370383472896460547826494570689300867788190685952608658448751915) * (6734736958417180224381499898165863341065649921002107196123918423548682746920392617287792939358700800753441662126246106449327464930384166144172805723514677514731520 : Int) = (1068486425600493926429003577042840081155814637476609261477019754342768898643978963468641261471549565016344495647868203493179587059065909965269568690928588388733311 : Int) * 7130337854469171850339720405058498198027895943587041771510841794513460318406370383472896460547826494570689300867788190685952608658448751915 * 40816587626770789238675756958580989945852423763649134521963141960901107557093288589622987511264853337899646437128764281511075545032631309964683671051604106149888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogP6) / ((1 : Rat) - (q11EdgeS000G029082P05LogY ^ 2))))) = N3.frac (1068486425600493926429003577042840081155814637476609261477019754342768898643978963468641261471549565016344495647868203493179587059065909965269568690928588388733311) (6734736958417180224381499898165863341065649921002107196123918423548682746920392617287792939358700800753441662126246106449327464930384166144172805723514677514731520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G029082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6734736958417180224381499898165863341065649921002107196123918423548682746920392617287792939358700800753441662126246106449327464930384166144172805723514677514731520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (642274566499441168249273290459238370997014038181505889522926180224293017093695890167979520736570434642166296208023653645451303952253738989274292538024394752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1068486425600493926429003577042840081155814637476609261477019754342768898643978963468641261471549565016344495647868203493179587059065909965269568690928588388733311 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 6734736958417180224381499898165863341065649921002107196123918423548682746920392617287792939358700800753441662126246106449327464930384166144172805723514677514731520) * (642274566499441168249273290459238370997014038181505889522926180224293017093695890167979520736570434642166296208023653645451303952253738989274292538024394752000000000000000000000 : Int) = (547089611066839602712041942495035922642696992338789499860167242128199934209340745021972936035755130223137864730281835021157300802666738283801517552103712494759495468029109338959 : Int) * 6734736958417180224381499898165863341065649921002107196123918423548682746920392617287792939358700800753441662126246106449327464930384166144172805723514677514731520 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogP6) / ((1 : Rat) - (q11EdgeS000G029082P05LogY ^ 2))))) + ((q11EdgeS000G029082P05LogK : Rat) * L2.lo)) = N3.frac (547089611066839602712041942495035922642696992338789499860167242128199934209340745021972936035755130223137864730281835021157300802666738283801517552103712494759495468029109338959) (642274566499441168249273290459238370997014038181505889522926180224293017093695890167979520736570434642166296208023653645451303952253738989274292538024394752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (7130337854469171850339720405058498198027895943587041771510841794513460318406370383472896460547826494570689300867788190685952608658448751915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40816587626770789238675756958580989945852423763649134521963141960901107557093288589622987511264853337899646437128764281511075545032631309964683671051604106149888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6734736958417180224381499898165863341065649921002107196123918423548682746920392617287792939358700800753441662126246106449327464930384166144172805723514677514731520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1131249706482476774120665951868212201522896407708601330922192493912022875568422270776025857302022341643590514822391316525436762104854111752 : Int) * 40816587626770789238675756958580989945852423763649134521963141960901107557093288589622987511264853337899646437128764281511075545032631309964683671051604106149888 + (393740833684349425883078716496870883422722585377758017081299588223286131373285783678007097309372454413954063046286570447226834336265426135695872941 : Int) * 7130337854469171850339720405058498198027895943587041771510841794513460318406370383472896460547826494570689300867788190685952608658448751915) * (6734736958417180224381499898165863341065649921002107196123918423548682746920392617287792939358700800753441662126246106449327464930384166144172805723514677514731520 : Int) = (1068486425600623860904119412353381497132258604868138759930194414488405727508092647891994445780163307358456588557824808333984861627313494820600536281553368026803841 : Int) * 7130337854469171850339720405058498198027895943587041771510841794513460318406370383472896460547826494570689300867788190685952608658448751915 * 40816587626770789238675756958580989945852423763649134521963141960901107557093288589622987511264853337899646437128764281511075545032631309964683671051604106149888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogP6) / ((1 : Rat) - (q11EdgeS000G029082P05LogY ^ 2))))) = N3.frac (1068486425600623860904119412353381497132258604868138759930194414488405727508092647891994445780163307358456588557824808333984861627313494820600536281553368026803841) (6734736958417180224381499898165863341065649921002107196123918423548682746920392617287792939358700800753441662126246106449327464930384166144172805723514677514731520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6734736958417180224381499898165863341065649921002107196123918423548682746920392617287792939358700800753441662126246106449327464930384166144172805723514677514731520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1288552037757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6734736958417180224381499898165863341065649921002107196123918423548682746920392617287792939358700800753441662126246106449327464930384166144172805723514677514731520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1068486425600623860904119412353381497132258604868138759930194414488405727508092647891994445780163307358456588557824808333984861627313494820600536281553368026803841 : Int) * 1288552037757 + (1 : Int) * 6734736958417180224381499898165863341065649921002107196123918423548682746920392617287792939358700800753441662126246106449327464930384166144172805723514677514731520) * (6734736958417180224381499898165863341065649921002107196123918423548682746920392617287792939358700800753441662126246106449327464930384166144172805723514677514731520 : Int) = (1068486425605850453824759566045099966359694999146949169704854238332761989057637652999083360149883468501999555006987634080315187762584095910442699280775459524931201 : Int) * 6734736958417180224381499898165863341065649921002107196123918423548682746920392617287792939358700800753441662126246106449327464930384166144172805723514677514731520 * 1288552037757 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogP6) / ((1 : Rat) - (q11EdgeS000G029082P05LogY ^ 2))))) + ((q11EdgeS000G029082P05LogUp - q11EdgeS000G029082P05LogDown) / q11EdgeS000G029082P05LogDown)) = N3.frac (1068486425605850453824759566045099966359694999146949169704854238332761989057637652999083360149883468501999555006987634080315187762584095910442699280775459524931201) (6734736958417180224381499898165863341065649921002107196123918423548682746920392617287792939358700800753441662126246106449327464930384166144172805723514677514731520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G029082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6734736958417180224381499898165863341065649921002107196123918423548682746920392617287792939358700800753441662126246106449327464930384166144172805723514677514731520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (642274566499441168249273290459238370997014038181505889522926180224293017093695890167979520736570434642166296208023653645451303952253738989274292538024394752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1068486425605850453824759566045099966359694999146949169704854238332761989057637652999083360149883468501999555006987634080315187762584095910442699280775459524931201 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 6734736958417180224381499898165863341065649921002107196123918423548682746920392617287792939358700800753441662126246106449327464930384166144172805723514677514731520) * (642274566499441168249273290459238370997014038181505889522926180224293017093695890167979520736570434642166296208023653645451303952253738989274292538024394752000000000000000000000 : Int) = (547089611067350440972930111398451322711767985911835780870690097306174177145454351279792186278489495314742369534747904375013296206494828193509775041763713801516665459114497014961 : Int) * 6734736958417180224381499898165863341065649921002107196123918423548682746920392617287792939358700800753441662126246106449327464930384166144172805723514677514731520 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogP6) / ((1 : Rat) - (q11EdgeS000G029082P05LogY ^ 2))))) + ((q11EdgeS000G029082P05LogUp - q11EdgeS000G029082P05LogDown) / q11EdgeS000G029082P05LogDown)) + ((q11EdgeS000G029082P05LogK : Rat) * L2.hi)) = N3.frac (547089611067350440972930111398451322711767985911835780870690097306174177145454351279792186278489495314742369534747904375013296206494828193509775041763713801516665459114497014961) (642274566499441168249273290459238370997014038181505889522926180224293017093695890167979520736570434642166296208023653645451303952253738989274292538024394752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (642274566499441168249273290459238370997014038181505889522926180224293017093695890167979520736570434642166296208023653645451303952253738989274292538024394752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (936564236198 : Int) * 642274566499441168249273290459238370997014038181505889522926180224293017093695890167979520736570434642166296208023653645451303952253738989274292538024394752000000000000000000000 ≤ (547089611066839602712041942495035922642696992338789499860167242128199934209340745021972936035755130223137864730281835021157300802666738283801517552103712494759495468029109338959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 488879178600932241983148518833577277016171946191480184267150256386100926884594032138860282315811095886782727787548421840915054895852911820959675487603098789180975830293423325184 rfl
  have hInt114 : (547089611066839602712041942495035922642696992338789499860167242128199934209340745021972936035755130223137864730281835021157300802666738283801517552103712494759495468029109338959 : Int) * 1099511627776 < ((936564236198 : Int)+1) * 642274566499441168249273290459238370997014038181505889522926180224293017093695890167979520736570434642166296208023653645451303952253738989274292538024394752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153395387898508926266124771625661093980842091990025705255775923838192090209101858029119238420759338755383568420475231804536249056400827168314617050421295962819024169706576674815 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogP6) / ((1 : Rat) - (q11EdgeS000G029082P05LogY ^ 2))))) + ((q11EdgeS000G029082P05LogK : Rat) * L2.lo))) = N3.frac (936564236198) 1099511627776 := root129_rdn_cert (936564236198 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (642274566499441168249273290459238370997014038181505889522926180224293017093695890167979520736570434642166296208023653645451303952253738989274292538024394752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((936564236200 : Int)-1) * 642274566499441168249273290459238370997014038181505889522926180224293017093695890167979520736570434642166296208023653645451303952253738989274292538024394752000000000000000000000 < (547089611067350440972930111398451322711767985911835780870690097306174177145454351279792186278489495314742369534747904375013296206494828193509775041763713801516665459114497014961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408277219860902620228166684224849881624908700873076976329794109049348701587281904347625640623181090417516941398238816955261349239806230556296908540441788894614988479262135156735 rfl
  have hInt118 : (547089611067350440972930111398451322711767985911835780870690097306174177145454351279792186278489495314742369534747904375013296206494828193509775041763713801516665459114497014961 : Int) * 1099511627776 ≤ (936564236200 : Int) * 642274566499441168249273290459238370997014038181505889522926180224293017093695890167979520736570434642166296208023653645451303952253738989274292538024394752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233997346638538548021106606234388489372105337308428913193132071174944315506413985820353880113389344224649354809784836690189954712447508432977383997582605857385011520737864843264 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogP6) / ((1 : Rat) - (q11EdgeS000G029082P05LogY ^ 2))))) + ((q11EdgeS000G029082P05LogUp - q11EdgeS000G029082P05LogDown) / q11EdgeS000G029082P05LogDown)) + ((q11EdgeS000G029082P05LogK : Rat) * L2.hi))) = N3.frac (936564236200) 1099511627776 := root129_rup_cert (936564236200 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G029082P05LogPositive.lo = N3.frac (468282118099) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G029082P05LogPositive.hi = N3.frac (117070529525) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (936564236198 : Int) * 549755813888 = (468282118099 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogP6) / ((1 : Rat) - (q11EdgeS000G029082P05LogY ^ 2))))) + ((q11EdgeS000G029082P05LogK : Rat) * L2.lo))) = q11EdgeS000G029082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (936564236200 : Int) * 137438953472 = (117070529525 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G029082P05LogY * q11EdgeS000G029082P05LogP6) / ((1 : Rat) - (q11EdgeS000G029082P05LogY ^ 2))))) + ((q11EdgeS000G029082P05LogUp - q11EdgeS000G029082P05LogDown) / q11EdgeS000G029082P05LogDown)) + ((q11EdgeS000G029082P05LogK : Rat) * L2.hi))) = q11EdgeS000G029082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G029082P05LogValue : QI := ⟨((468282118099 : Rat) / 549755813888), ((117070529525 : Rat) / 137438953472)⟩
theorem q11EdgeS000G029082P05LogValue_exact : logI q11EdgeS000G029082P05LogArgument = q11EdgeS000G029082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G029082P05LogArgument q11EdgeS000G029082P05LogK q11EdgeS000G029082P05LogPositive q11EdgeS000G029082P05LogValue q11EdgeS000G029082P05LogK_exact q11EdgeS000G029082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P05LogArgument = N3.frac (14664148732976160732053232287477625195956489) (6256403145115462223175162920807688006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6256403145115462223175162920807688006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6256403145115462223175162920807688006249999 rfl
  have hInt7 : (0 : Int) * 6256403145115462223175162920807688006250000 < (14664148732976160732053232287477625195956489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14664148732976160732053232287477625195956488 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G029082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082P05LogPositive.lo = N3.frac (468282118099) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G029082P05LogPositive.hi = N3.frac (117070529525) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G029082P05LogValue.lo = N3.frac (468282118099) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G029082P05LogValue.hi = N3.frac (117070529525) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (468282118099 : Int) * 549755813888 = (468282118099 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G029082P05LogPositive.lo = q11EdgeS000G029082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (117070529525 : Int) * 137438953472 = (117070529525 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G029082P05LogPositive.hi = q11EdgeS000G029082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G029082P05AtanMagnitude : Rat := ((3827187435221174984317 : Rat) / 129557202275000000000)
def q11EdgeS000G029082P05AtanReduced : Rat := ((129557202275000000000 : Rat) / 3827187435221174984317)
def q11EdgeS000G029082P05AtanRatio : Rat := ((129557202275000000000 : Rat) / 3827187435221174984317)
def q11EdgeS000G029082P05AtanDown : Rat := ((4652556635 : Rat) / 137438953472)
def q11EdgeS000G029082P05AtanUp : Rat := ((37220453081 : Rat) / 1099511627776)
def q11EdgeS000G029082P05AtanIndex : Nat := 0
theorem q11EdgeS000G029082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G029082P05AtanArgument = q11EdgeS000G029082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G029082P05AtanArgument = N3.frac (3827187435221174984317) (129557202275000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (129557202275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129557202274999999999 rfl
  have hInt5 : (0 : Int) * 129557202275000000000 ≤ (3827187435221174984317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3827187435221174984317 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G029082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G029082P05AtanMagnitude = N3.frac (3827187435221174984317) (129557202275000000000) := rfl
  have hInt8 : (129557202275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129557202275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3827187435221174984317 : Int) * 129557202275000000000 = (3827187435221174984317 : Int) * 129557202275000000000 := rfl
  have hBridge11 : q11EdgeS000G029082P05AtanArgument = q11EdgeS000G029082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G029082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G029082P05AtanMagnitude = q11EdgeS000G029082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G029082P05AtanMagnitude = N3.frac (3827187435221174984317) (129557202275000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (129557202275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129557202274999999999 rfl
  have hInt5 : (1 : Int) * 129557202275000000000 < (3827187435221174984317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3697630232946174984316 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G029082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (129557202275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3827187435221174984317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3827187435221174984317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 129557202275000000000 * (3827187435221174984317 : Int) = (129557202275000000000 : Int) * 1 * (3827187435221174984317 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G029082P05AtanMagnitude) = N3.frac (129557202275000000000) (3827187435221174984317) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G029082P05AtanReduced = N3.frac (129557202275000000000) (3827187435221174984317) := rfl
  have hInt14 : (3827187435221174984317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3827187435221174984317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (129557202275000000000 : Int) * 3827187435221174984317 = (129557202275000000000 : Int) * 3827187435221174984317 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G029082P05AtanMagnitude) = q11EdgeS000G029082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G029082P05AtanIndex_exact : atIdx q11EdgeS000G029082P05AtanReduced = q11EdgeS000G029082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G029082P05AtanReduced = N3.frac (129557202275000000000) (3827187435221174984317) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3827187435221174984317 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3827187435221174984316 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (129557202275000000000 : Int) * 8 < (1 : Int) * 3827187435221174984317 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2790729817021174984316 rfl
  have hBridge13 : q11EdgeS000G029082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G029082P05AtanIndex]
theorem q11EdgeS000G029082P05AtanRatio_exact : (q11EdgeS000G029082P05AtanReduced - (q11EdgeS000G029082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G029082P05AtanReduced * ((q11EdgeS000G029082P05AtanIndex : Rat) / 4)) = q11EdgeS000G029082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G029082P05AtanReduced = N3.frac (129557202275000000000) (3827187435221174984317) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G029082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G029082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G029082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G029082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3827187435221174984317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3827187435221174984317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((129557202275000000000 : Int) * 1 - (0 : Int) * 3827187435221174984317) * (3827187435221174984317 : Int) = (129557202275000000000 : Int) * 3827187435221174984317 * 1 := rfl
  have hBridge16 : (q11EdgeS000G029082P05AtanReduced - ((q11EdgeS000G029082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (129557202275000000000) (3827187435221174984317) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3827187435221174984317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129557202275000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3827187435221174984317 * 1 := rfl
  have hBridge22 : (q11EdgeS000G029082P05AtanReduced * ((q11EdgeS000G029082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G029082P05AtanReduced * ((q11EdgeS000G029082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3827187435221174984317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3827187435221174984317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (129557202275000000000 : Int) * 1 * (3827187435221174984317 : Int) = (129557202275000000000 : Int) * 3827187435221174984317 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082P05AtanReduced - ((q11EdgeS000G029082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082P05AtanReduced * ((q11EdgeS000G029082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (129557202275000000000) (3827187435221174984317) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G029082P05AtanRatio = N3.frac (129557202275000000000) (3827187435221174984317) := rfl
  have hInt35 : (3827187435221174984317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3827187435221174984317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (129557202275000000000 : Int) * 3827187435221174984317 = (129557202275000000000 : Int) * 3827187435221174984317 := rfl
  have hBridge38 : ((q11EdgeS000G029082P05AtanReduced - ((q11EdgeS000G029082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G029082P05AtanReduced * ((q11EdgeS000G029082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G029082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G029082P05AtanDown_exact : rdn q11EdgeS000G029082P05AtanRatio = q11EdgeS000G029082P05AtanDown := by
  have hBridge1 : q11EdgeS000G029082P05AtanRatio = N3.frac (129557202275000000000) (3827187435221174984317) := rfl
  have hInt2 : 0 < (3827187435221174984317 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (37220453080 : Int) * 3827187435221174984317 ≤ (129557202275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2474457464159365653640 rfl
  have hInt4 : (129557202275000000000 : Int) * 1099511627776 < ((37220453080 : Int)+1) * 3827187435221174984317 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1352729971061809330676 rfl
  have hBridge5 : (rdn q11EdgeS000G029082P05AtanRatio) = N3.frac (37220453080) 1099511627776 := root129_rdn_cert (37220453080 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082P05AtanDown = N3.frac (4652556635) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37220453080 : Int) * 137438953472 = (4652556635 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G029082P05AtanRatio) = q11EdgeS000G029082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G029082P05AtanUp_exact : rup q11EdgeS000G029082P05AtanRatio = q11EdgeS000G029082P05AtanUp := by
  have hBridge1 : q11EdgeS000G029082P05AtanRatio = N3.frac (129557202275000000000) (3827187435221174984317) := rfl
  have hInt2 : 0 < (3827187435221174984317 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((37220453081 : Int)-1) * 3827187435221174984317 < (129557202275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2474457464159365653639 rfl
  have hInt4 : (129557202275000000000 : Int) * 1099511627776 ≤ (37220453081 : Int) * 3827187435221174984317 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1352729971061809330677 rfl
  have hBridge5 : (rup q11EdgeS000G029082P05AtanRatio) = N3.frac (37220453081) 1099511627776 := root129_rup_cert (37220453081 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G029082P05AtanUp = N3.frac (37220453081) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37220453081 : Int) * 1099511627776 = (37220453081 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G029082P05AtanRatio) = q11EdgeS000G029082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G029082P05AtanH0 : Rat := ((1665964796607691996922783239456452039708630974190559832291768591980409041067258377568984541315975254177222340516857 : Rat) / (693 * 2 ^ 370))
def q11EdgeS000G029082P05AtanH1 : Rat := ((29389502306701676062014719623783526360516596732979919264879807997040358300489104072358707551 : Rat) / (693 * 2 ^ 296))
def q11EdgeS000G029082P05AtanH2 : Rat := ((4666990956760128006292275671457768619231524193425330160794667964282797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS000G029082P05AtanH3 : Rat := ((35292925635654200862689143694474342758438621519 : Rat) / (693 * 2 ^ 148))
def q11EdgeS000G029082P05AtanH4 : Rat := ((207589308697087446693599 : Rat) / (99 * 2 ^ 74))
def q11EdgeS000G029082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G029082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G029082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G029082P05AtanP1 : Rat := ((21646283241882523225 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G029082P05AtanP2 : Rat := ((468561578187804159472000391692664400625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G029082P05AtanP3 : Rat := ((10142616637716692802862244069928001120764120821307267015625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G029082P05AtanP4 : Rat := ((219549952553845710669598703011250399604355590715263016083345260643190500390625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G029082P05AtanP5 : Rat := ((4752440458722413489143486195920316916247621367845827647916843948354572137587283945709723134765625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G029082P05AtanP6 : Rat := ((102872672259687470461371164419287210560946266948863540995007038839513582040704781095083407289585602675141093994140625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G029082P05AtanH6_exact : hsum (-q11EdgeS000G029082P05AtanDown ^ 2) 6 0 = q11EdgeS000G029082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G029082P05AtanDown = N3.frac (4652556635) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4652556635 : Int) * (4652556635 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21646283241882523225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanDown) = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P05AtanDown ^ 2) = (q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanDown) := pow_two q11EdgeS000G029082P05AtanDown
  have hBridge8 : (q11EdgeS000G029082P05AtanDown ^ 2) = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P05AtanDown ^ 2)) = N3.frac (-21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G029082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G029082P05AtanH5_exact : hsum (-q11EdgeS000G029082P05AtanDown ^ 2) 5 1 = q11EdgeS000G029082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G029082P05AtanDown = N3.frac (4652556635) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4652556635 : Int) * (4652556635 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21646283241882523225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanDown) = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P05AtanDown ^ 2) = (q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanDown) := pow_two q11EdgeS000G029082P05AtanDown
  have hBridge8 : (q11EdgeS000G029082P05AtanDown ^ 2) = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P05AtanDown ^ 2)) = N3.frac (-21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-21646283241882523225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P05AtanDown ^ 2)) * q11EdgeS000G029082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082P05AtanDown ^ 2)) * q11EdgeS000G029082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G029082P05AtanDown ^ 2)) * q11EdgeS000G029082P05AtanH6)) = q11EdgeS000G029082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P05AtanDown ^ 2) 5 0 q11EdgeS000G029082P05AtanH6 q11EdgeS000G029082P05AtanH5 q11EdgeS000G029082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dcf5b3257fd184e9 : q11EdgeS000G029082P05AtanH4 = N3.frac (207589308697087446693599) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G029082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P05AtanH4_exact : hsum (-q11EdgeS000G029082P05AtanDown ^ 2) 4 2 = q11EdgeS000G029082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G029082P05AtanDown = N3.frac (4652556635) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4652556635 : Int) * (4652556635 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21646283241882523225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanDown) = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P05AtanDown ^ 2) = (q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanDown) := pow_two q11EdgeS000G029082P05AtanDown
  have hBridge8 : (q11EdgeS000G029082P05AtanDown ^ 2) = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P05AtanDown ^ 2)) = N3.frac (-21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P05AtanH4 = N3.frac (207589308697087446693599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_dcf5b3257fd184e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-21646283241882523225 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-21646283241882523225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P05AtanDown ^ 2)) * q11EdgeS000G029082P05AtanH5) = N3.frac (-21646283241882523225) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-21646283241882523225 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207589308697087446693599 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082P05AtanDown ^ 2)) * q11EdgeS000G029082P05AtanH5)) = N3.frac (207589308697087446693599) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207589308697087446693599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207589308697087446693599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G029082P05AtanDown ^ 2)) * q11EdgeS000G029082P05AtanH5)) = q11EdgeS000G029082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P05AtanDown ^ 2) 4 1 q11EdgeS000G029082P05AtanH5 q11EdgeS000G029082P05AtanH4 q11EdgeS000G029082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7ac852cbfdc16edc : q11EdgeS000G029082P05AtanH3 = N3.frac (35292925635654200862689143694474342758438621519) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G029082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P05AtanH3_exact : hsum (-q11EdgeS000G029082P05AtanDown ^ 2) 3 3 = q11EdgeS000G029082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G029082P05AtanDown = N3.frac (4652556635) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4652556635 : Int) * (4652556635 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21646283241882523225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanDown) = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P05AtanDown ^ 2) = (q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanDown) := pow_two q11EdgeS000G029082P05AtanDown
  have hBridge8 : (q11EdgeS000G029082P05AtanDown ^ 2) = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P05AtanDown ^ 2)) = N3.frac (-21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P05AtanH3 = N3.frac (35292925635654200862689143694474342758438621519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7ac852cbfdc16edc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P05AtanH4 = N3.frac (207589308697087446693599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_dcf5b3257fd184e9
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-21646283241882523225 : Int) * (207589308697087446693599 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-4493536974043741929062007057237409576336775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P05AtanDown ^ 2)) * q11EdgeS000G029082P05AtanH4) = N3.frac (-4493536974043741929062007057237409576336775) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-4493536974043741929062007057237409576336775 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35292925635654200862689143694474342758438621519 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082P05AtanDown ^ 2)) * q11EdgeS000G029082P05AtanH4)) = N3.frac (35292925635654200862689143694474342758438621519) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35292925635654200862689143694474342758438621519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35292925635654200862689143694474342758438621519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G029082P05AtanDown ^ 2)) * q11EdgeS000G029082P05AtanH4)) = q11EdgeS000G029082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P05AtanDown ^ 2) 3 2 q11EdgeS000G029082P05AtanH4 q11EdgeS000G029082P05AtanH3 q11EdgeS000G029082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d786b4f45a7e842a : q11EdgeS000G029082P05AtanH2 = N3.frac (4666990956760128006292275671457768619231524193425330160794667964282797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G029082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P05AtanH2_exact : hsum (-q11EdgeS000G029082P05AtanDown ^ 2) 2 4 = q11EdgeS000G029082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G029082P05AtanDown = N3.frac (4652556635) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4652556635 : Int) * (4652556635 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21646283241882523225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanDown) = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P05AtanDown ^ 2) = (q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanDown) := pow_two q11EdgeS000G029082P05AtanDown
  have hBridge8 : (q11EdgeS000G029082P05AtanDown ^ 2) = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P05AtanDown ^ 2)) = N3.frac (-21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P05AtanH2 = N3.frac (4666990956760128006292275671457768619231524193425330160794667964282797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d786b4f45a7e842a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P05AtanH3 = N3.frac (35292925635654200862689143694474342758438621519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7ac852cbfdc16edc
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-21646283241882523225 : Int) * (35292925635654200862689143694474342758438621519 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-763960664744067626756938473676478995222215555964804311306502278775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P05AtanDown ^ 2)) * q11EdgeS000G029082P05AtanH3) = N3.frac (-763960664744067626756938473676478995222215555964804311306502278775) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-763960664744067626756938473676478995222215555964804311306502278775 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4666990956760128006292275671457768619231524193425330160794667964282797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082P05AtanDown ^ 2)) * q11EdgeS000G029082P05AtanH3)) = N3.frac (4666990956760128006292275671457768619231524193425330160794667964282797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4666990956760128006292275671457768619231524193425330160794667964282797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4666990956760128006292275671457768619231524193425330160794667964282797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G029082P05AtanDown ^ 2)) * q11EdgeS000G029082P05AtanH3)) = q11EdgeS000G029082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P05AtanDown ^ 2) 2 3 q11EdgeS000G029082P05AtanH3 q11EdgeS000G029082P05AtanH2 q11EdgeS000G029082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ef36813b2fe788f0 : q11EdgeS000G029082P05AtanH1 = N3.frac (29389502306701676062014719623783526360516596732979919264879807997040358300489104072358707551) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G029082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P05AtanH1_exact : hsum (-q11EdgeS000G029082P05AtanDown ^ 2) 1 5 = q11EdgeS000G029082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G029082P05AtanDown = N3.frac (4652556635) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4652556635 : Int) * (4652556635 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21646283241882523225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanDown) = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P05AtanDown ^ 2) = (q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanDown) := pow_two q11EdgeS000G029082P05AtanDown
  have hBridge8 : (q11EdgeS000G029082P05AtanDown ^ 2) = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P05AtanDown ^ 2)) = N3.frac (-21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P05AtanH1 = N3.frac (29389502306701676062014719623783526360516596732979919264879807997040358300489104072358707551) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ef36813b2fe788f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P05AtanH2 = N3.frac (4666990956760128006292275671457768619231524193425330160794667964282797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d786b4f45a7e842a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-21646283241882523225 : Int) * (4666990956760128006292275671457768619231524193425330160794667964282797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-20204601627466808485965002626870839663978200572035353679469740513521714844069623164092065 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P05AtanDown ^ 2)) * q11EdgeS000G029082P05AtanH2) = N3.frac (-20204601627466808485965002626870839663978200572035353679469740513521714844069623164092065) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-20204601627466808485965002626870839663978200572035353679469740513521714844069623164092065 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29389502306701676062014719623783526360516596732979919264879807997040358300489104072358707551 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082P05AtanDown ^ 2)) * q11EdgeS000G029082P05AtanH2)) = N3.frac (29389502306701676062014719623783526360516596732979919264879807997040358300489104072358707551) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29389502306701676062014719623783526360516596732979919264879807997040358300489104072358707551 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29389502306701676062014719623783526360516596732979919264879807997040358300489104072358707551 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G029082P05AtanDown ^ 2)) * q11EdgeS000G029082P05AtanH2)) = q11EdgeS000G029082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P05AtanDown ^ 2) 1 4 q11EdgeS000G029082P05AtanH2 q11EdgeS000G029082P05AtanH1 q11EdgeS000G029082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6b75cbf020475452 : q11EdgeS000G029082P05AtanH0 = N3.frac (1665964796607691996922783239456452039708630974190559832291768591980409041067258377568984541315975254177222340516857) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G029082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P05AtanH0_exact : hsum (-q11EdgeS000G029082P05AtanDown ^ 2) 0 6 = q11EdgeS000G029082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G029082P05AtanDown = N3.frac (4652556635) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4652556635 : Int) * (4652556635 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21646283241882523225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanDown) = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G029082P05AtanDown ^ 2) = (q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanDown) := pow_two q11EdgeS000G029082P05AtanDown
  have hBridge8 : (q11EdgeS000G029082P05AtanDown ^ 2) = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G029082P05AtanDown ^ 2)) = N3.frac (-21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G029082P05AtanH0 = N3.frac (1665964796607691996922783239456452039708630974190559832291768591980409041067258377568984541315975254177222340516857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_6b75cbf020475452
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G029082P05AtanH1 = N3.frac (29389502306701676062014719623783526360516596732979919264879807997040358300489104072358707551) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ef36813b2fe788f0
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-21646283241882523225 : Int) * (29389502306701676062014719623783526360516596732979919264879807997040358300489104072358707551 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-636173491268824250884655404358773702029384356349014197987714729935513842871441383047106305804930092735740371975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G029082P05AtanDown ^ 2)) * q11EdgeS000G029082P05AtanH1) = N3.frac (-636173491268824250884655404358773702029384356349014197987714729935513842871441383047106305804930092735740371975) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-636173491268824250884655404358773702029384356349014197987714729935513842871441383047106305804930092735740371975 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1665964796607691996922783239456452039708630974190559832291768591980409041067258377568984541315975254177222340516857 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082P05AtanDown ^ 2)) * q11EdgeS000G029082P05AtanH1)) = N3.frac (1665964796607691996922783239456452039708630974190559832291768591980409041067258377568984541315975254177222340516857) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1665964796607691996922783239456452039708630974190559832291768591980409041067258377568984541315975254177222340516857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1665964796607691996922783239456452039708630974190559832291768591980409041067258377568984541315975254177222340516857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G029082P05AtanDown ^ 2)) * q11EdgeS000G029082P05AtanH1)) = q11EdgeS000G029082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G029082P05AtanDown ^ 2) 0 5 q11EdgeS000G029082P05AtanH1 q11EdgeS000G029082P05AtanH0 q11EdgeS000G029082P05AtanH1_exact hBridge33
theorem q11EdgeS000G029082P05AtanP0_exact : (q11EdgeS000G029082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G029082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G029082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G029082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7f42e135cb0aaa0a : q11EdgeS000G029082P05AtanP1 = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G029082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P05AtanP1_exact : (q11EdgeS000G029082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G029082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G029082P05AtanP1 = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7f42e135cb0aaa0a
  have hBridge2 : q11EdgeS000G029082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G029082P05AtanDown = N3.frac (4652556635) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4652556635 : Int) * (4652556635 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21646283241882523225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanDown) = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P05AtanDown ^ 2) = (q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanDown) := pow_two q11EdgeS000G029082P05AtanDown
  have hBridge10 : (q11EdgeS000G029082P05AtanDown ^ 2) = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (21646283241882523225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21646283241882523225 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P05AtanP0 * (q11EdgeS000G029082P05AtanDown ^ 2)) = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21646283241882523225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (21646283241882523225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P05AtanP0 * (q11EdgeS000G029082P05AtanDown ^ 2)) = q11EdgeS000G029082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P05AtanDown ^ 2) 0 q11EdgeS000G029082P05AtanP0 q11EdgeS000G029082P05AtanP1 q11EdgeS000G029082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_352c5cec8ff752c7 : q11EdgeS000G029082P05AtanP2 = N3.frac (468561578187804159472000391692664400625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G029082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P05AtanP2_exact : (q11EdgeS000G029082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G029082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G029082P05AtanP2 = N3.frac (468561578187804159472000391692664400625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_352c5cec8ff752c7
  have hBridge2 : q11EdgeS000G029082P05AtanP1 = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7f42e135cb0aaa0a
  have hBridge3 : q11EdgeS000G029082P05AtanDown = N3.frac (4652556635) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4652556635 : Int) * (4652556635 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21646283241882523225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanDown) = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P05AtanDown ^ 2) = (q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanDown) := pow_two q11EdgeS000G029082P05AtanDown
  have hBridge10 : (q11EdgeS000G029082P05AtanDown ^ 2) = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21646283241882523225 : Int) * (21646283241882523225 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (468561578187804159472000391692664400625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P05AtanP1 * (q11EdgeS000G029082P05AtanDown ^ 2)) = N3.frac (468561578187804159472000391692664400625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (468561578187804159472000391692664400625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (468561578187804159472000391692664400625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P05AtanP1 * (q11EdgeS000G029082P05AtanDown ^ 2)) = q11EdgeS000G029082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P05AtanDown ^ 2) 1 q11EdgeS000G029082P05AtanP1 q11EdgeS000G029082P05AtanP2 q11EdgeS000G029082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a14f86f43c1e271f : q11EdgeS000G029082P05AtanP3 = N3.frac (10142616637716692802862244069928001120764120821307267015625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G029082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P05AtanP3_exact : (q11EdgeS000G029082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G029082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G029082P05AtanP3 = N3.frac (10142616637716692802862244069928001120764120821307267015625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a14f86f43c1e271f
  have hBridge2 : q11EdgeS000G029082P05AtanP2 = N3.frac (468561578187804159472000391692664400625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_352c5cec8ff752c7
  have hBridge3 : q11EdgeS000G029082P05AtanDown = N3.frac (4652556635) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4652556635 : Int) * (4652556635 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21646283241882523225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanDown) = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P05AtanDown ^ 2) = (q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanDown) := pow_two q11EdgeS000G029082P05AtanDown
  have hBridge10 : (q11EdgeS000G029082P05AtanDown ^ 2) = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (468561578187804159472000391692664400625 : Int) * (21646283241882523225 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (10142616637716692802862244069928001120764120821307267015625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P05AtanP2 * (q11EdgeS000G029082P05AtanDown ^ 2)) = N3.frac (10142616637716692802862244069928001120764120821307267015625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10142616637716692802862244069928001120764120821307267015625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (10142616637716692802862244069928001120764120821307267015625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P05AtanP2 * (q11EdgeS000G029082P05AtanDown ^ 2)) = q11EdgeS000G029082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P05AtanDown ^ 2) 2 q11EdgeS000G029082P05AtanP2 q11EdgeS000G029082P05AtanP3 q11EdgeS000G029082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_09ed0218fbfe469c : q11EdgeS000G029082P05AtanP4 = N3.frac (219549952553845710669598703011250399604355590715263016083345260643190500390625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G029082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P05AtanP4_exact : (q11EdgeS000G029082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G029082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G029082P05AtanP4 = N3.frac (219549952553845710669598703011250399604355590715263016083345260643190500390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_09ed0218fbfe469c
  have hBridge2 : q11EdgeS000G029082P05AtanP3 = N3.frac (10142616637716692802862244069928001120764120821307267015625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a14f86f43c1e271f
  have hBridge3 : q11EdgeS000G029082P05AtanDown = N3.frac (4652556635) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4652556635 : Int) * (4652556635 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21646283241882523225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanDown) = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P05AtanDown ^ 2) = (q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanDown) := pow_two q11EdgeS000G029082P05AtanDown
  have hBridge10 : (q11EdgeS000G029082P05AtanDown ^ 2) = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10142616637716692802862244069928001120764120821307267015625 : Int) * (21646283241882523225 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (219549952553845710669598703011250399604355590715263016083345260643190500390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P05AtanP3 * (q11EdgeS000G029082P05AtanDown ^ 2)) = N3.frac (219549952553845710669598703011250399604355590715263016083345260643190500390625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (219549952553845710669598703011250399604355590715263016083345260643190500390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (219549952553845710669598703011250399604355590715263016083345260643190500390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P05AtanP3 * (q11EdgeS000G029082P05AtanDown ^ 2)) = q11EdgeS000G029082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P05AtanDown ^ 2) 3 q11EdgeS000G029082P05AtanP3 q11EdgeS000G029082P05AtanP4 q11EdgeS000G029082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_83f12852f7d8dc02 : q11EdgeS000G029082P05AtanP5 = N3.frac (4752440458722413489143486195920316916247621367845827647916843948354572137587283945709723134765625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G029082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P05AtanP5_exact : (q11EdgeS000G029082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G029082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G029082P05AtanP5 = N3.frac (4752440458722413489143486195920316916247621367845827647916843948354572137587283945709723134765625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_83f12852f7d8dc02
  have hBridge2 : q11EdgeS000G029082P05AtanP4 = N3.frac (219549952553845710669598703011250399604355590715263016083345260643190500390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_09ed0218fbfe469c
  have hBridge3 : q11EdgeS000G029082P05AtanDown = N3.frac (4652556635) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4652556635 : Int) * (4652556635 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21646283241882523225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanDown) = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P05AtanDown ^ 2) = (q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanDown) := pow_two q11EdgeS000G029082P05AtanDown
  have hBridge10 : (q11EdgeS000G029082P05AtanDown ^ 2) = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (219549952553845710669598703011250399604355590715263016083345260643190500390625 : Int) * (21646283241882523225 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (4752440458722413489143486195920316916247621367845827647916843948354572137587283945709723134765625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P05AtanP4 * (q11EdgeS000G029082P05AtanDown ^ 2)) = N3.frac (4752440458722413489143486195920316916247621367845827647916843948354572137587283945709723134765625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4752440458722413489143486195920316916247621367845827647916843948354572137587283945709723134765625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (4752440458722413489143486195920316916247621367845827647916843948354572137587283945709723134765625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P05AtanP4 * (q11EdgeS000G029082P05AtanDown ^ 2)) = q11EdgeS000G029082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P05AtanDown ^ 2) 4 q11EdgeS000G029082P05AtanP4 q11EdgeS000G029082P05AtanP5 q11EdgeS000G029082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_06cd42ab2409eacd : q11EdgeS000G029082P05AtanP6 = N3.frac (102872672259687470461371164419287210560946266948863540995007038839513582040704781095083407289585602675141093994140625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G029082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P05AtanP6_exact : (q11EdgeS000G029082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G029082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G029082P05AtanP6 = N3.frac (102872672259687470461371164419287210560946266948863540995007038839513582040704781095083407289585602675141093994140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_06cd42ab2409eacd
  have hBridge2 : q11EdgeS000G029082P05AtanP5 = N3.frac (4752440458722413489143486195920316916247621367845827647916843948354572137587283945709723134765625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_83f12852f7d8dc02
  have hBridge3 : q11EdgeS000G029082P05AtanDown = N3.frac (4652556635) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4652556635 : Int) * (4652556635 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (21646283241882523225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanDown) = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G029082P05AtanDown ^ 2) = (q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanDown) := pow_two q11EdgeS000G029082P05AtanDown
  have hBridge10 : (q11EdgeS000G029082P05AtanDown ^ 2) = N3.frac (21646283241882523225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4752440458722413489143486195920316916247621367845827647916843948354572137587283945709723134765625 : Int) * (21646283241882523225 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (102872672259687470461371164419287210560946266948863540995007038839513582040704781095083407289585602675141093994140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G029082P05AtanP5 * (q11EdgeS000G029082P05AtanDown ^ 2)) = N3.frac (102872672259687470461371164419287210560946266948863540995007038839513582040704781095083407289585602675141093994140625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102872672259687470461371164419287210560946266948863540995007038839513582040704781095083407289585602675141093994140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (102872672259687470461371164419287210560946266948863540995007038839513582040704781095083407289585602675141093994140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G029082P05AtanP5 * (q11EdgeS000G029082P05AtanDown ^ 2)) = q11EdgeS000G029082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G029082P05AtanDown ^ 2) 5 q11EdgeS000G029082P05AtanP5 q11EdgeS000G029082P05AtanP6 q11EdgeS000G029082P05AtanP5_exact hBridge19
def q11EdgeS000G029082P05AtanSeries : QI := ⟨((1903358167350900335162184067308693411711895405500601405800147534412705508339349837217340141784517330422616746308634722835768571099992789693450275065 : Rat) / (9009 * 2 ^ 481)), ((1903358167402057289475389576020371777122149475833413612365485972450944285134025923451090426746265658417353439747335771658617807069686688752119723783 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS000G029082P05AtanShifted : QI := ⟨((1903358167350900335162184067308693411711895405500601405800147534412705508339349837217340141784517330422616746308634722835768571099992789693450275065 : Rat) / (9009 * 2 ^ 481)), ((1903358167402057289475389576020371777122149475833413612365485972450944285134025923451090426746265658417353439747335771658617807069686688752119723783 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS000G029082P05AtanPositive : QI := ⟨((8244540023961254346024627776514212789256825658135877230920539431066731345891649675079477055577049863759936897945854982348301749532131415642968240393108932819262889 : Rat) / (859165191650390625 * 2 ^ 481)), ((8244540023966133053394855956027156639348323285848592242426641959134408464934578135842111335296595324719502544142572343846623096215101598225377179453982639791694423 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS000G029082P05AtanValue : QI := ⟨((1689902580857 : Rat) / 1099511627776), ((1689902580859 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f83a8b1f636a0ab9 : q11EdgeS000G029082P05AtanSeries.lo = N3.frac (1903358167350900335162184067308693411711895405500601405800147534412705508339349837217340141784517330422616746308634722835768571099992789693450275065) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9261841d8e54af29 : q11EdgeS000G029082P05AtanSeries.hi = N3.frac (1903358167402057289475389576020371777122149475833413612365485972450944285134025923451090426746265658417353439747335771658617807069686688752119723783) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P05AtanSeries_exact : atser q11EdgeS000G029082P05AtanRatio = q11EdgeS000G029082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G029082P05AtanRatio q11EdgeS000G029082P05AtanDown q11EdgeS000G029082P05AtanUp q11EdgeS000G029082P05AtanH0 q11EdgeS000G029082P05AtanP6 q11EdgeS000G029082P05AtanSeries
    q11EdgeS000G029082P05AtanDown_exact q11EdgeS000G029082P05AtanUp_exact q11EdgeS000G029082P05AtanH0_exact q11EdgeS000G029082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P05AtanDown = N3.frac (4652556635) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G029082P05AtanUp = N3.frac (37220453081) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G029082P05AtanH0 = N3.frac (1665964796607691996922783239456452039708630974190559832291768591980409041067258377568984541315975254177222340516857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_6b75cbf020475452
  have hBridge7 : q11EdgeS000G029082P05AtanP6 = N3.frac (102872672259687470461371164419287210560946266948863540995007038839513582040704781095083407289585602675141093994140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_06cd42ab2409eacd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (4652556635 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4652556635 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G029082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (4652556635 : Int) * (1665964796607691996922783239456452039708630974190559832291768591980409041067258377568984541315975254177222340516857 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (7750995568133542892319494743399909730905674505736802902093555218503059874031460445817914197912072300318047266241932364696195 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanH0) = N3.frac (7750995568133542892319494743399909730905674505736802902093555218503059874031460445817914197912072300318047266241932364696195) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4652556635 : Int) * (102872672259687470461371164419287210560946266948863540995007038839513582040704781095083407289585602675141093994140625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (478620933881989383721418922216630633465972626171416273365914500424481616296097869360152872463568862126701446423597615966796875 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanP6) = N3.frac (478620933881989383721418922216630633465972626171416273365914500424481616296097869360152872463568862126701446423597615966796875) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (478620933881989383721418922216630633465972626171416273365914500424481616296097869360152872463568862126701446423597615966796875 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (478620933881989383721418922216630633465972626171416273365914500424481616296097869360152872463568862126701446423597615966796875 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanP6) / (13 : Rat)) = N3.frac (478620933881989383721418922216630633465972626171416273365914500424481616296097869360152872463568862126701446423597615966796875) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((7750995568133542892319494743399909730905674505736802902093555218503059874031460445817914197912072300318047266241932364696195 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (478620933881989383721418922216630633465972626171416273365914500424481616296097869360152872463568862126701446423597615966796875 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1903358167350900335162184067308693411711895405500601405800147534412705508339349837217340141784517330422616746308634722835768571099992789693450275065 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanH0) - ((q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanP6) / (13 : Rat))) = N3.frac (1903358167350900335162184067308693411711895405500601405800147534412705508339349837217340141784517330422616746308634722835768571099992789693450275065) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((7750995568133542892319494743399909730905674505736802902093555218503059874031460445817914197912072300318047266241932364696195 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (478620933881989383721418922216630633465972626171416273365914500424481616296097869360152872463568862126701446423597615966796875 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1903358167350900335825552681669130697549782031692851463783985594286288463224507334805671661970908977355788627543141165743376775843099085423430743815 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanH0) + ((q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanP6) / (13 : Rat))) = N3.frac (1903358167350900335825552681669130697549782031692851463783985594286288463224507334805671661970908977355788627543141165743376775843099085423430743815) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((37220453081 : Int) * 137438953472 - (4652556635 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G029082P05AtanUp - q11EdgeS000G029082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1903358167350900335825552681669130697549782031692851463783985594286288463224507334805671661970908977355788627543141165743376775843099085423430743815 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 481 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1903358167402057289475389576020371777122149475833413612365485972450944285134025923451090426746265658417353439747335771658617807069686688752119723783 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanH0) + ((q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G029082P05AtanUp - q11EdgeS000G029082P05AtanDown)) = N3.frac (1903358167402057289475389576020371777122149475833413612365485972450944285134025923451090426746265658417353439747335771658617807069686688752119723783) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G029082P05AtanSeries.lo = N3.frac (1903358167350900335162184067308693411711895405500601405800147534412705508339349837217340141784517330422616746308634722835768571099992789693450275065) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f83a8b1f636a0ab9
  have hBridge52 : q11EdgeS000G029082P05AtanSeries.hi = N3.frac (1903358167402057289475389576020371777122149475833413612365485972450944285134025923451090426746265658417353439747335771658617807069686688752119723783) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9261841d8e54af29
  have hInt53 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1903358167350900335162184067308693411711895405500601405800147534412705508339349837217340141784517330422616746308634722835768571099992789693450275065 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1903358167350900335162184067308693411711895405500601405800147534412705508339349837217340141784517330422616746308634722835768571099992789693450275065 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanH0) - ((q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanP6) / (13 : Rat))) = q11EdgeS000G029082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1903358167402057289475389576020371777122149475833413612365485972450944285134025923451090426746265658417353439747335771658617807069686688752119723783 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1903358167402057289475389576020371777122149475833413612365485972450944285134025923451090426746265658417353439747335771658617807069686688752119723783 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanH0) + ((q11EdgeS000G029082P05AtanDown * q11EdgeS000G029082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G029082P05AtanUp - q11EdgeS000G029082P05AtanDown)) = q11EdgeS000G029082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c33ec2c06848fd86 : q11EdgeS000G029082P05AtanShifted.lo = N3.frac (1903358167350900335162184067308693411711895405500601405800147534412705508339349837217340141784517330422616746308634722835768571099992789693450275065) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0a09ec4c445c6521 : q11EdgeS000G029082P05AtanShifted.hi = N3.frac (1903358167402057289475389576020371777122149475833413612365485972450944285134025923451090426746265658417353439747335771658617807069686688752119723783) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P05AtanShifted_exact : atanS q11EdgeS000G029082P05AtanReduced = q11EdgeS000G029082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G029082P05AtanReduced q11EdgeS000G029082P05AtanRatio q11EdgeS000G029082P05AtanIndex q11EdgeS000G029082P05AtanSeries q11EdgeS000G029082P05AtanShifted
    q11EdgeS000G029082P05AtanIndex_exact q11EdgeS000G029082P05AtanRatio_exact q11EdgeS000G029082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P05AtanSeries.lo = N3.frac (1903358167350900335162184067308693411711895405500601405800147534412705508339349837217340141784517330422616746308634722835768571099992789693450275065) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f83a8b1f636a0ab9
  have hBridge5 : q11EdgeS000G029082P05AtanSeries.hi = N3.frac (1903358167402057289475389576020371777122149475833413612365485972450944285134025923451090426746265658417353439747335771658617807069686688752119723783) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9261841d8e54af29
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (1903358167350900335162184067308693411711895405500601405800147534412705508339349837217340141784517330422616746308634722835768571099992789693450275065 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1903358167350900335162184067308693411711895405500601405800147534412705508339349837217340141784517330422616746308634722835768571099992789693450275065 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G029082P05AtanSeries.lo) = N3.frac (1903358167350900335162184067308693411711895405500601405800147534412705508339349837217340141784517330422616746308634722835768571099992789693450275065) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (1903358167402057289475389576020371777122149475833413612365485972450944285134025923451090426746265658417353439747335771658617807069686688752119723783 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1903358167402057289475389576020371777122149475833413612365485972450944285134025923451090426746265658417353439747335771658617807069686688752119723783 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G029082P05AtanSeries.hi) = N3.frac (1903358167402057289475389576020371777122149475833413612365485972450944285134025923451090426746265658417353439747335771658617807069686688752119723783) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G029082P05AtanShifted.lo = N3.frac (1903358167350900335162184067308693411711895405500601405800147534412705508339349837217340141784517330422616746308634722835768571099992789693450275065) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c33ec2c06848fd86
  have hBridge17 : q11EdgeS000G029082P05AtanShifted.hi = N3.frac (1903358167402057289475389576020371777122149475833413612365485972450944285134025923451090426746265658417353439747335771658617807069686688752119723783) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0a09ec4c445c6521
  have hInt18 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (1903358167350900335162184067308693411711895405500601405800147534412705508339349837217340141784517330422616746308634722835768571099992789693450275065 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1903358167350900335162184067308693411711895405500601405800147534412705508339349837217340141784517330422616746308634722835768571099992789693450275065 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G029082P05AtanSeries.lo) = q11EdgeS000G029082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (1903358167402057289475389576020371777122149475833413612365485972450944285134025923451090426746265658417353439747335771658617807069686688752119723783 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1903358167402057289475389576020371777122149475833413612365485972450944285134025923451090426746265658417353439747335771658617807069686688752119723783 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G029082P05AtanSeries.hi) = q11EdgeS000G029082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G029082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b78161d8502d41c3 : q11EdgeS000G029082P05AtanPositive.lo = N3.frac (8244540023961254346024627776514212789256825658135877230920539431066731345891649675079477055577049863759936897945854982348301749532131415642968240393108932819262889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19488e45b7ec02ff : q11EdgeS000G029082P05AtanPositive.hi = N3.frac (8244540023966133053394855956027156639348323285848592242426641959134408464934578135842111335296595324719502544142572343846623096215101598225377179453982639791694423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G029082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G029082P05AtanPositive_exact : atanP q11EdgeS000G029082P05AtanMagnitude = q11EdgeS000G029082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G029082P05AtanMagnitude q11EdgeS000G029082P05AtanReduced q11EdgeS000G029082P05AtanShifted q11EdgeS000G029082P05AtanPositive
    q11EdgeS000G029082P05AtanReduced_exact q11EdgeS000G029082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P05AtanMagnitude = N3.frac (3827187435221174984317) (129557202275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (129557202275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129557202274999999999 rfl
  have hInt7 : (1 : Int) * 129557202275000000000 < (3827187435221174984317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3697630232946174984316 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G029082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G029082P05AtanShifted.lo = N3.frac (1903358167350900335162184067308693411711895405500601405800147534412705508339349837217340141784517330422616746308634722835768571099992789693450275065) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c33ec2c06848fd86
  have hBridge24 : q11EdgeS000G029082P05AtanShifted.hi = N3.frac (1903358167402057289475389576020371777122149475833413612365485972450944285134025923451090426746265658417353439747335771658617807069686688752119723783) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0a09ec4c445c6521
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (1903358167402057289475389576020371777122149475833413612365485972450944285134025923451090426746265658417353439747335771658617807069686688752119723783 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8244540023961254346024627776514212789256825658135877230920539431066731345891649675079477055577049863759936897945854982348301749532131415642968240393108932819262889 : Int) * 100000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082P05AtanShifted.hi) = N3.frac (8244540023961254346024627776514212789256825658135877230920539431066731345891649675079477055577049863759936897945854982348301749532131415642968240393108932819262889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (1903358167350900335162184067308693411711895405500601405800147534412705508339349837217340141784517330422616746308634722835768571099992789693450275065 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8244540023966133053394855956027156639348323285848592242426641959134408464934578135842111335296595324719502544142572343846623096215101598225377179453982639791694423 : Int) * 200000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082P05AtanShifted.lo) = N3.frac (8244540023966133053394855956027156639348323285848592242426641959134408464934578135842111335296595324719502544142572343846623096215101598225377179453982639791694423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G029082P05AtanPositive.lo = N3.frac (8244540023961254346024627776514212789256825658135877230920539431066731345891649675079477055577049863759936897945854982348301749532131415642968240393108932819262889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b78161d8502d41c3
  have hBridge46 : q11EdgeS000G029082P05AtanPositive.hi = N3.frac (8244540023966133053394855956027156639348323285848592242426641959134408464934578135842111335296595324719502544142572343846623096215101598225377179453982639791694423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_19488e45b7ec02ff
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8244540023961254346024627776514212789256825658135877230920539431066731345891649675079477055577049863759936897945854982348301749532131415642968240393108932819262889 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8244540023961254346024627776514212789256825658135877230920539431066731345891649675079477055577049863759936897945854982348301749532131415642968240393108932819262889 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G029082P05AtanShifted.hi) = q11EdgeS000G029082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8244540023966133053394855956027156639348323285848592242426641959134408464934578135842111335296595324719502544142572343846623096215101598225377179453982639791694423 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8244540023966133053394855956027156639348323285848592242426641959134408464934578135842111335296595324719502544142572343846623096215101598225377179453982639791694423 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G029082P05AtanShifted.lo) = q11EdgeS000G029082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G029082P05AtanValue_exact : atanI q11EdgeS000G029082P05AtanArgument = q11EdgeS000G029082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G029082P05AtanArgument q11EdgeS000G029082P05AtanMagnitude q11EdgeS000G029082P05AtanPositive q11EdgeS000G029082P05AtanValue
    q11EdgeS000G029082P05AtanMagnitude_exact q11EdgeS000G029082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P05AtanArgument = N3.frac (3827187435221174984317) (129557202275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (129557202275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129557202274999999999 rfl
  have hInt7 : (0 : Int) * 129557202275000000000 ≤ (3827187435221174984317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3827187435221174984317 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G029082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G029082P05AtanPositive.lo = N3.frac (8244540023961254346024627776514212789256825658135877230920539431066731345891649675079477055577049863759936897945854982348301749532131415642968240393108932819262889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b78161d8502d41c3
  have hBridge10 : q11EdgeS000G029082P05AtanPositive.hi = N3.frac (8244540023966133053394855956027156639348323285848592242426641959134408464934578135842111335296595324719502544142572343846623096215101598225377179453982639791694423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_19488e45b7ec02ff
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1689902580857 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8244540023961254346024627776514212789256825658135877230920539431066731345891649675079477055577049863759936897945854982348301749532131415642968240393108932819262889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1118699531666029125988635631093814014484452959740829439230999651944314023352223308858337900563058892301515219377516007430133615368589416432499257393967892858404864 rfl
  have hInt13 : (8244540023961254346024627776514212789256825658135877230920539431066731345891649675079477055577049863759936897945854982348301749532131415642968240393108932819262889 : Int) * 1099511627776 < ((1689902580857 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4245495851367108007136060994273662496228956591358704614207214659515222337393639360450102819518079559881041089840461948514898659429748169460057542606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS000G029082P05AtanPositive.lo) = N3.frac (1689902580857) 1099511627776 := root129_rdn_cert (1689902580857 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1689902580859 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8244540023966133053394855956027156639348323285848592242426641959134408464934578135842111335296595324719502544142572343846623096215101598225377179453982639791694423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1118699630715245929685966481517420687820773402106655379033182390565176777648523891764631722966203007800968558978672234406065010226627680654380763411404597911093247 rfl
  have hInt17 : (8244540023966133053394855956027156639348323285848592242426641959134408464934578135842111335296595324719502544142572343846623096215101598225377179453982639791694423 : Int) * 1099511627776 ≤ (1689902580859 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4245495752317891203438730143850055822892636148992878674405031920894359583097338777543808997114935444381587750239305721538967264571709905238176036588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS000G029082P05AtanPositive.hi) = N3.frac (1689902580859) 1099511627776 := root129_rup_cert (1689902580859 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G029082P05AtanValue.lo = N3.frac (1689902580857) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G029082P05AtanValue.hi = N3.frac (1689902580859) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1689902580857 : Int) * 1099511627776 = (1689902580857 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G029082P05AtanPositive.lo) = q11EdgeS000G029082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1689902580859 : Int) * 1099511627776 = (1689902580859 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G029082P05AtanPositive.hi) = q11EdgeS000G029082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G029082P05 : EV := ⟨⟨((-878308039543 : Rat) / 1099511627776), ((-219577009885 : Rat) / 274877906944)⟩, ⟨((468282118099 : Rat) / 1099511627776), ((117070529525 : Rat) / 274877906944)⟩, ⟨((1689902580857 : Rat) / 1099511627776), ((1689902580859 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G029082P05AtU_exact : edge q11EdgeS000G029082P05U q11EdgeS000G029082Y = q11EdgeS000G029082P05 := by
  refine q11Edge082_exact q11EdgeS000G029082P05U q11EdgeS000G029082Y q11EdgeS000G029082P05LogArgument q11EdgeS000G029082P05AtanArgument q11EdgeS000G029082P05LogValue q11EdgeS000G029082P05AtanValue q11EdgeS000G029082P05
    q11EdgeS000G029082P05LogArgument_exact q11EdgeS000G029082P05AtanArgument_exact q11EdgeS000G029082P05LogValue_exact q11EdgeS000G029082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G029082P05U = N3.frac (3827187435221174984317) (2501280301188865602500) := rfl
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
  have hInt17 : 0 < (2501280301188865602500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2501280301188865602499 rfl
  have hInt18 : (0 : Int) * 2501280301188865602500 ≤ (3827187435221174984317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3827187435221174984317 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G029082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000512120475546241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000512120475546240 rfl
  have hInt22 : (0 : Int) * 1000512120475546241 ≤ (51822880910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51822880910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G029082P05LogValue.lo = N3.frac (468282118099) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G029082P05LogValue.hi = N3.frac (117070529525) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (468282118099 : Int) * (1099511627776 : Int) = (468282118099 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P05LogValue.lo) = N3.frac (468282118099) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (117070529525 : Int) * (274877906944 : Int) = (117070529525 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P05LogValue.hi) = N3.frac (117070529525) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G029082P05AtanValue.lo = N3.frac (1689902580857) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G029082P05AtanValue.hi = N3.frac (1689902580859) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((468282118099 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-631229509677 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P05LogValue.lo) - (1 : Rat)) = N3.frac (-631229509677) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2501280301188865602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2750186775484213166611669975040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3827187435221174984317 : Int) * (-631229509677 : Int) * (2750186775484213166611669975040000 : Int) = (-2415833648176637485398238074735609 : Int) * 2501280301188865602500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P05LogValue.lo) - (1 : Rat))) = N3.frac (-2415833648176637485398238074735609) (2750186775484213166611669975040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8594333673388166145661468672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51822880910000000 : Int) * (1689902580857 : Int) * (8594333673388166145661468672 : Int) = (684184532791046537030234375 : Int) * 1000512120475546241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G029082Y * q11EdgeS000G029082P05AtanValue.lo) = N3.frac (684184532791046537030234375) (8594333673388166145661468672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2750186775484213166611669975040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8594333673388166145661468672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2750186775484213166611669975040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2415833648176637485398238074735609 : Int) * 8594333673388166145661468672 + (684184532791046537030234375 : Int) * 2750186775484213166611669975040000) * (2750186775484213166611669975040000 : Int) = (-2196894597683502593548563074735609 : Int) * 2750186775484213166611669975040000 * 8594333673388166145661468672 := rfl
  have hBridge57 : ((q11EdgeS000G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P05AtanValue.lo)) = N3.frac (-2196894597683502593548563074735609) (2750186775484213166611669975040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((117070529525 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-157807377419 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P05LogValue.hi) - (1 : Rat)) = N3.frac (-157807377419) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2501280301188865602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687546693871053291652917493760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3827187435221174984317 : Int) * (-157807377419 : Int) * (687546693871053291652917493760000 : Int) = (-603958412043202574490754224937823 : Int) * 2501280301188865602500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P05LogValue.hi) - (1 : Rat))) = N3.frac (-603958412043202574490754224937823) (687546693871053291652917493760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000512120475546241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8594333673388166145661468672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51822880910000000 : Int) * (1689902580859 : Int) * (8594333673388166145661468672 : Int) = (684184532791856269544453125 : Int) * 1000512120475546241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G029082Y * q11EdgeS000G029082P05AtanValue.hi) = N3.frac (684184532791856269544453125) (8594333673388166145661468672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687546693871053291652917493760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8594333673388166145661468672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687546693871053291652917493760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-603958412043202574490754224937823 : Int) * 8594333673388166145661468672 + (684184532791856269544453125 : Int) * 687546693871053291652917493760000) * (687546693871053291652917493760000 : Int) = (-549223649419854072927197974937823 : Int) * 687546693871053291652917493760000 * 8594333673388166145661468672 := rfl
  have hBridge77 : ((q11EdgeS000G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P05AtanValue.hi)) = N3.frac (-549223649419854072927197974937823) (687546693871053291652917493760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2750186775484213166611669975040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-878308039543 : Int) * 2750186775484213166611669975040000 ≤ (-2196894597683502593548563074735609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1335385418905577354341150586044416 rfl
  have hInt80 : (-2196894597683502593548563074735609 : Int) * 1099511627776 < ((-878308039543 : Int)+1) * 2750186775484213166611669975040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1414801356578635812270519388995583 rfl
  have hBridge81 : (rdn ((q11EdgeS000G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P05AtanValue.lo))) = N3.frac (-878308039543) 1099511627776 := root129_rdn_cert (-878308039543 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687546693871053291652917493760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-878308039540 : Int)-1) * 687546693871053291652917493760000 < (-549223649419854072927197974937823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81987063842004790872081644388351 rfl
  have hInt84 : (-549223649419854072927197974937823 : Int) * 1099511627776 ≤ (-878308039540 : Int) * 687546693871053291652917493760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 605559630029048500780835849371648 rfl
  have hBridge85 : (rup ((q11EdgeS000G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P05AtanValue.hi))) = N3.frac (-878308039540) 1099511627776 := root129_rup_cert (-878308039540 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G029082P05.g.lo = N3.frac (-878308039543) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-878308039543 : Int) * 1099511627776 = (-878308039543 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P05AtanValue.lo))) = q11EdgeS000G029082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G029082P05.g.hi = N3.frac (-219577009885) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-878308039540 : Int) * 274877906944 = (-219577009885 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G029082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G029082Y * q11EdgeS000G029082P05AtanValue.hi))) = q11EdgeS000G029082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G029082P05.l.lo = N3.frac (468282118099) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (468282118099 : Int) * 1099511627776 = (468282118099 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P05LogValue.lo) = q11EdgeS000G029082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G029082P05.l.hi = N3.frac (117070529525) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (117070529525 : Int) * 274877906944 = (117070529525 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G029082P05LogValue.hi) = q11EdgeS000G029082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G029082P05.a.lo = N3.frac (1689902580857) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1689902580857 : Int) * 1099511627776 = (1689902580857 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G029082P05AtanValue.lo = q11EdgeS000G029082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G029082P05.a.hi = N3.frac (1689902580859) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1689902580859 : Int) * 1099511627776 = (1689902580859 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G029082P05AtanValue.hi = q11EdgeS000G029082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G029082P05_exact : edge (q11EdgeS000G029082X - pinnedEdge 5) q11EdgeS000G029082Y = q11EdgeS000G029082P05 := by
  rw [q11EdgeS000G029082P05U_exact]
  exact q11EdgeS000G029082P05AtU_exact

end Li2Lean.P0.Q11Data
end
