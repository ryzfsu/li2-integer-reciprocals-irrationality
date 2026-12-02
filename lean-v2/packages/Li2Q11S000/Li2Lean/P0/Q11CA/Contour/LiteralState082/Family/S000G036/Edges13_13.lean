/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G036.Coordinates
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
def q11EdgeS000G036082F04U : Rat := ((1381962168734564472701 : Rat) / 200156827609215245000)
def q11EdgeS000G036082F04LogArgument : Rat := ((1909983919746637980259786516090498174235401 : Rat) / 40062755638585110169598444740410025000000)
def q11EdgeS000G036082F04AtanArgument : Rat := ((1381962168734564472701 : Rat) / 12825128970000000000)
theorem q11EdgeS000G036082F04U_exact : q11EdgeS000G036082X + frequencyEdge 4 = q11EdgeS000G036082F04U := by
  have hBridge1 : q11EdgeS000G036082X = N3.frac (481256444493095870201) (200156827609215245000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481256444493095870201 : Int) * 2 + (9 : Int) * 200156827609215245000) * (200156827609215245000 : Int) = (1381962168734564472701 : Int) * 200156827609215245000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G036082X + frequencyEdge 4) = N3.frac (1381962168734564472701) (200156827609215245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G036082F04U = N3.frac (1381962168734564472701) (200156827609215245000) := rfl
  have hInt9 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1381962168734564472701 : Int) * 200156827609215245000 = (1381962168734564472701 : Int) * 200156827609215245000 := rfl
  have hBridge12 : (q11EdgeS000G036082X + frequencyEdge 4) = q11EdgeS000G036082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G036082F04LogArgument_exact : q11EdgeS000G036082F04U ^ 2 + q11EdgeS000G036082Y ^ 2 = q11EdgeS000G036082F04LogArgument := by
  have hBridge1 : q11EdgeS000G036082F04U = N3.frac (1381962168734564472701) (200156827609215245000) := rfl
  have hInt2 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1381962168734564472701 : Int) * (1381962168734564472701 : Int) * (40062755638585110169598444740410025000000 : Int) = (1909819435813540846998886516090498174235401 : Int) * 200156827609215245000 * 200156827609215245000 := rfl
  have hBridge6 : (q11EdgeS000G036082F04U * q11EdgeS000G036082F04U) = N3.frac (1909819435813540846998886516090498174235401) (40062755638585110169598444740410025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F04U ^ 2) = (q11EdgeS000G036082F04U * q11EdgeS000G036082F04U) := pow_two q11EdgeS000G036082F04U
  have hBridge8 : (q11EdgeS000G036082F04U ^ 2) = N3.frac (1909819435813540846998886516090498174235401) (40062755638585110169598444740410025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
  have hInt10 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1602510225543404406783937789616401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2565025794000000 : Int) * (2565025794000000 : Int) * (1602510225543404406783937789616401 : Int) = (6579357323885330436000000000000 : Int) * 40031365521843049 * 40031365521843049 := rfl
  have hBridge14 : (q11EdgeS000G036082Y * q11EdgeS000G036082Y) = N3.frac (6579357323885330436000000000000) (1602510225543404406783937789616401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G036082Y ^ 2) = (q11EdgeS000G036082Y * q11EdgeS000G036082Y) := pow_two q11EdgeS000G036082Y
  have hBridge16 : (q11EdgeS000G036082Y ^ 2) = N3.frac (6579357323885330436000000000000) (1602510225543404406783937789616401) := hBridge15.trans hBridge14
  have hInt17 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1602510225543404406783937789616401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1909819435813540846998886516090498174235401 : Int) * 1602510225543404406783937789616401 + (6579357323885330436000000000000 : Int) * 40062755638585110169598444740410025000000) * (40062755638585110169598444740410025000000 : Int) = (1909983919746637980259786516090498174235401 : Int) * 40062755638585110169598444740410025000000 * 1602510225543404406783937789616401 := rfl
  have hBridge21 : ((q11EdgeS000G036082F04U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = N3.frac (1909983919746637980259786516090498174235401) (40062755638585110169598444740410025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G036082F04LogArgument = N3.frac (1909983919746637980259786516090498174235401) (40062755638585110169598444740410025000000) := rfl
  have hInt23 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1909983919746637980259786516090498174235401 : Int) * 40062755638585110169598444740410025000000 = (1909983919746637980259786516090498174235401 : Int) * 40062755638585110169598444740410025000000 := rfl
  have hBridge26 : ((q11EdgeS000G036082F04U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = q11EdgeS000G036082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G036082F04AtanArgument_exact : q11EdgeS000G036082F04U / q11EdgeS000G036082Y = q11EdgeS000G036082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G036082F04U = N3.frac (1381962168734564472701) (200156827609215245000) := rfl
  have hBridge2 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2565025794000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1381962168734564472701 : Int) * 40031365521843049 * (12825128970000000000 : Int) = (1381962168734564472701 : Int) * 200156827609215245000 * (2565025794000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G036082F04U / q11EdgeS000G036082Y) = N3.frac (1381962168734564472701) (12825128970000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G036082F04AtanArgument = N3.frac (1381962168734564472701) (12825128970000000000) := rfl
  have hInt10 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1381962168734564472701 : Int) * 12825128970000000000 = (1381962168734564472701 : Int) * 12825128970000000000 := rfl
  have hBridge13 : (q11EdgeS000G036082F04U / q11EdgeS000G036082Y) = q11EdgeS000G036082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G036082F04LogK : Int := 6
def q11EdgeS000G036082F04LogDown : Rat := ((409523425957 : Rat) / 549755813888)
def q11EdgeS000G036082F04LogUp : Rat := ((819046851915 : Rat) / 1099511627776)
def q11EdgeS000G036082F04LogY : Rat := ((-140232387931 : Rat) / 959279239845)
theorem q11EdgeS000G036082F04LogK_exact : logRed q11EdgeS000G036082F04LogArgument = q11EdgeS000G036082F04LogK := by
  have hBridge1 : q11EdgeS000G036082F04LogArgument = N3.frac (1909983919746637980259786516090498174235401) (40062755638585110169598444740410025000000) := rfl
  have hInt2 : (40062755638585110169598444740410025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (13004375326339187505197544353933224924601 : Int) * 1909983919746637980259786516090498174235401 + (-619981011384442815893656054668194618913562 : Int) * 40062755638585110169598444740410025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G036082F04LogArgument.num = (1909983919746637980259786516090498174235401 : Int) ∧ q11EdgeS000G036082F04LogArgument.den = (40062755638585110169598444740410025000000 : Nat) := N3.canonical hInt2 (13004375326339187505197544353933224924601) (-619981011384442815893656054668194618913562) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1909983919746637980259786516090498174235401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1909983919746637980259786516090498174235401 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1909983919746637980259786516090498174235401 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40062755638585110169598444740410025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40062755638585110169598444740410025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40062755638585110169598444740410025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2564016360869447050854300463386241600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1909983919746637980259786516090498174235401 : Int) * 1 * (2564016360869447050854300463386241600000000 : Int) = (1909983919746637980259786516090498174235401 : Int) * 40062755638585110169598444740410025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS000G036082F04LogArgument / pow2z (6 : Int)) = N3.frac (1909983919746637980259786516090498174235401) (2564016360869447050854300463386241600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2564016360869447050854300463386241600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2564016360869447050854300463386241599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1909983919746637980259786516090498174235401 : Int) * 3 ≤ (4 : Int) * 2564016360869447050854300463386241600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4526113684237874262637842305273471877293797 rfl
  have hBridge42 : (q11EdgeS000G036082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2564016360869447050854300463386241600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2564016360869447050854300463386241599999999 rfl
  have hInt45 : (2 : Int) * 2564016360869447050854300463386241600000000 ≤ (1909983919746637980259786516090498174235401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 601919037501019839070758621499011322706203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G036082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 134 = 6 := rfl
  have he : (Nat.log2 q11EdgeS000G036082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G036082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1909983919746637980259786516090498174235401 : Int) - (Nat.log2 40062755638585110169598444740410025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G036082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS000G036082F04LogDown_exact : rdn (q11EdgeS000G036082F04LogArgument / pow2z q11EdgeS000G036082F04LogK) = q11EdgeS000G036082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G036082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G036082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F04LogArgument = N3.frac (1909983919746637980259786516090498174235401) (40062755638585110169598444740410025000000) := rfl
  have hInt10 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2564016360869447050854300463386241600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1909983919746637980259786516090498174235401 : Int) * 1 * (2564016360869447050854300463386241600000000 : Int) = (1909983919746637980259786516090498174235401 : Int) * 40062755638585110169598444740410025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F04LogArgument / pow2z q11EdgeS000G036082F04LogK) = N3.frac (1909983919746637980259786516090498174235401) (2564016360869447050854300463386241600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2564016360869447050854300463386241600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819046851914 : Int) * 2564016360869447050854300463386241600000000 ≤ (1909983919746637980259786516090498174235401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 499692230696568835747060540095395314098176 rfl
  have hInt18 : (1909983919746637980259786516090498174235401 : Int) * 1099511627776 < ((819046851914 : Int)+1) * 2564016360869447050854300463386241600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2064324130172878215107239923290846285901823 rfl
  have hBridge19 : (rdn (q11EdgeS000G036082F04LogArgument / pow2z q11EdgeS000G036082F04LogK)) = N3.frac (819046851914) 1099511627776 := root129_rdn_cert (819046851914 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082F04LogDown = N3.frac (409523425957) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819046851914 : Int) * 549755813888 = (409523425957 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G036082F04LogArgument / pow2z q11EdgeS000G036082F04LogK)) = q11EdgeS000G036082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082F04LogUp_exact : rup (q11EdgeS000G036082F04LogArgument / pow2z q11EdgeS000G036082F04LogK) = q11EdgeS000G036082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G036082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G036082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F04LogArgument = N3.frac (1909983919746637980259786516090498174235401) (40062755638585110169598444740410025000000) := rfl
  have hInt10 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2564016360869447050854300463386241600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1909983919746637980259786516090498174235401 : Int) * 1 * (2564016360869447050854300463386241600000000 : Int) = (1909983919746637980259786516090498174235401 : Int) * 40062755638585110169598444740410025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F04LogArgument / pow2z q11EdgeS000G036082F04LogK) = N3.frac (1909983919746637980259786516090498174235401) (2564016360869447050854300463386241600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2564016360869447050854300463386241600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819046851915 : Int)-1) * 2564016360869447050854300463386241600000000 < (1909983919746637980259786516090498174235401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499692230696568835747060540095395314098175 rfl
  have hInt18 : (1909983919746637980259786516090498174235401 : Int) * 1099511627776 ≤ (819046851915 : Int) * 2564016360869447050854300463386241600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2064324130172878215107239923290846285901824 rfl
  have hBridge19 : (rup (q11EdgeS000G036082F04LogArgument / pow2z q11EdgeS000G036082F04LogK)) = N3.frac (819046851915) 1099511627776 := root129_rup_cert (819046851915 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082F04LogUp = N3.frac (819046851915) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819046851915 : Int) * 1099511627776 = (819046851915 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G036082F04LogArgument / pow2z q11EdgeS000G036082F04LogK)) = q11EdgeS000G036082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082F04LogY_exact : logCoordinate q11EdgeS000G036082F04LogDown = q11EdgeS000G036082F04LogY := by
  have hBridge1 : q11EdgeS000G036082F04LogDown = N3.frac (409523425957) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((409523425957 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-140232387931 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G036082F04LogDown - (1 : Rat)) = N3.frac (-140232387931) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((409523425957 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (959279239845 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G036082F04LogDown + (1 : Rat)) = N3.frac (959279239845) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-140232387931 : Int) * 549755813888 * (959279239845 : Int) = (-140232387931 : Int) * 549755813888 * (959279239845 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G036082F04LogDown - (1 : Rat)) / (q11EdgeS000G036082F04LogDown + (1 : Rat))) = N3.frac (-140232387931) (959279239845) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G036082F04LogDown = ((q11EdgeS000G036082F04LogDown - (1 : Rat)) / (q11EdgeS000G036082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G036082F04LogDown = N3.frac (-140232387931) (959279239845) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G036082F04LogY = N3.frac (-140232387931) (959279239845) := rfl
  have hInt23 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-140232387931 : Int) * 959279239845 = (-140232387931 : Int) * 959279239845 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G036082F04LogDown = q11EdgeS000G036082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G036082F04LogH0 : Rat := ((51175707050573861738780102788948927267274872440343810119099832659969472968188335503264894813039914976571320665017187999932 : Rat) / 50809062712047594498231959087611877657992342545769755902735501811778472992663099451730409027788051519794113978141376953125)
def q11EdgeS000G036082F04LogH1 : Rat := ((18644396250207869826402660432696490119747065453573644996156526559089898620584624592200743319864687 : Rat) / 55214239125142606623683319590023231066506271598170120452180717811326008043796201990523060530078125)
def q11EdgeS000G036082F04LogH2 : Rat := ((12186543645435326420083244640044260071419065483285059648809926529812967392 : Rat) / 60001346992877251013505609436880461376504724012872009073329423212616203125)
def q11EdgeS000G036082F04LogH3 : Rat := ((9472315551425757599811568419373126315260149711047 : Rat) / 65203500002959815884230563530816944178329104448125)
def q11EdgeS000G036082F04LogH4 : Rat := ((1144374373733009518001236 : Rat) / 10122383259973611391864275)
def q11EdgeS000G036082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082F04LogP1 : Rat := ((19665122624830474460761 : Rat) / 920216659997601035624025)
def q11EdgeS000G036082F04LogP2 : Rat := ((386717047849619409590620370543704273728699121 : Rat) / 846798701337140466028968357543077197121157200625)
def q11EdgeS000G036082F04LogP3 : Rat := ((7604838167075199833110029740773111738058474737574306045322489691081 : Rat) / 779238272634769493681891031647798199694866545621714403549732768995015625)
def q11EdgeS000G036082F04LogP4 : Rat := ((149550075097524828023389518342528544033522895982717059981744424198241721169090474946172641 : Rat) / 717068040586267618489393760909392611253328202573637927950398932614623481088262363513286500390625)
def q11EdgeS000G036082F04LogP5 : Rat := ((2940920565345432019937850404360654724380382227311218340186161346850670825173134061519117715420674088535286239801 : Rat) / 659857957299319409067947520618336073480420033061944881853707815737382766138481811061433883477766902854469012703134765625)
def q11EdgeS000G036082F04LogP6 : Rat := ((57833563547403685010980023981172728791160039455260055480671962051659473794569299689291383008242742780992303024574001370143518810948561 : Rat) / 607212285538819351152915680496219461815492483176692704692518277341733780926094418913654620686432963014617979002283465852020962459056093994140625)
theorem q11EdgeS000G036082F04LogH6_exact : hsum (q11EdgeS000G036082F04LogY ^ 2) 6 0 = q11EdgeS000G036082F04LogH6 := by
  have hBridge1 : q11EdgeS000G036082F04LogY = N3.frac (-140232387931) (959279239845) := rfl
  have hInt2 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140232387931 : Int) * (-140232387931 : Int) * (920216659997601035624025 : Int) = (19665122624830474460761 : Int) * 959279239845 * 959279239845 := rfl
  have hBridge6 : (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogY) = N3.frac (19665122624830474460761) (920216659997601035624025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F04LogY ^ 2) = (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogY) := pow_two q11EdgeS000G036082F04LogY
  have hBridge8 : (q11EdgeS000G036082F04LogY ^ 2) = N3.frac (19665122624830474460761) (920216659997601035624025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G036082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G036082F04LogH5_exact : hsum (q11EdgeS000G036082F04LogY ^ 2) 5 1 = q11EdgeS000G036082F04LogH5 := by
  have hBridge1 : q11EdgeS000G036082F04LogY = N3.frac (-140232387931) (959279239845) := rfl
  have hInt2 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140232387931 : Int) * (-140232387931 : Int) * (920216659997601035624025 : Int) = (19665122624830474460761 : Int) * 959279239845 * 959279239845 := rfl
  have hBridge6 : (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogY) = N3.frac (19665122624830474460761) (920216659997601035624025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F04LogY ^ 2) = (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogY) := pow_two q11EdgeS000G036082F04LogY
  have hBridge8 : (q11EdgeS000G036082F04LogY ^ 2) = N3.frac (19665122624830474460761) (920216659997601035624025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19665122624830474460761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 920216659997601035624025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G036082F04LogY ^ 2) * q11EdgeS000G036082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082F04LogY ^ 2) * q11EdgeS000G036082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082F04LogY ^ 2) * q11EdgeS000G036082F04LogH6)) = q11EdgeS000G036082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F04LogY ^ 2) 5 0 q11EdgeS000G036082F04LogH6 q11EdgeS000G036082F04LogH5 q11EdgeS000G036082F04LogH6_exact hBridge32
theorem q11EdgeS000G036082F04LogH4_exact : hsum (q11EdgeS000G036082F04LogY ^ 2) 4 2 = q11EdgeS000G036082F04LogH4 := by
  have hBridge1 : q11EdgeS000G036082F04LogY = N3.frac (-140232387931) (959279239845) := rfl
  have hInt2 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140232387931 : Int) * (-140232387931 : Int) * (920216659997601035624025 : Int) = (19665122624830474460761 : Int) * 959279239845 * 959279239845 := rfl
  have hBridge6 : (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogY) = N3.frac (19665122624830474460761) (920216659997601035624025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F04LogY ^ 2) = (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogY) := pow_two q11EdgeS000G036082F04LogY
  have hBridge8 : (q11EdgeS000G036082F04LogY ^ 2) = N3.frac (19665122624830474460761) (920216659997601035624025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F04LogH4 = N3.frac (1144374373733009518001236) (10122383259973611391864275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10122383259973611391864275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19665122624830474460761 : Int) * (1 : Int) * (10122383259973611391864275 : Int) = (19665122624830474460761 : Int) * 920216659997601035624025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G036082F04LogY ^ 2) * q11EdgeS000G036082F04LogH5) = N3.frac (19665122624830474460761) (10122383259973611391864275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10122383259973611391864275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10122383259973611391864275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10122383259973611391864275 + (19665122624830474460761 : Int) * 9) * (10122383259973611391864275 : Int) = (1144374373733009518001236 : Int) * 9 * 10122383259973611391864275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082F04LogY ^ 2) * q11EdgeS000G036082F04LogH5)) = N3.frac (1144374373733009518001236) (10122383259973611391864275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10122383259973611391864275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10122383259973611391864275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1144374373733009518001236 : Int) * 10122383259973611391864275 = (1144374373733009518001236 : Int) * 10122383259973611391864275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082F04LogY ^ 2) * q11EdgeS000G036082F04LogH5)) = q11EdgeS000G036082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F04LogY ^ 2) 4 1 q11EdgeS000G036082F04LogH5 q11EdgeS000G036082F04LogH4 q11EdgeS000G036082F04LogH5_exact hBridge32
theorem q11EdgeS000G036082F04LogH3_exact : hsum (q11EdgeS000G036082F04LogY ^ 2) 3 3 = q11EdgeS000G036082F04LogH3 := by
  have hBridge1 : q11EdgeS000G036082F04LogY = N3.frac (-140232387931) (959279239845) := rfl
  have hInt2 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140232387931 : Int) * (-140232387931 : Int) * (920216659997601035624025 : Int) = (19665122624830474460761 : Int) * 959279239845 * 959279239845 := rfl
  have hBridge6 : (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogY) = N3.frac (19665122624830474460761) (920216659997601035624025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F04LogY ^ 2) = (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogY) := pow_two q11EdgeS000G036082F04LogY
  have hBridge8 : (q11EdgeS000G036082F04LogY ^ 2) = N3.frac (19665122624830474460761) (920216659997601035624025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F04LogH3 = N3.frac (9472315551425757599811568419373126315260149711047) (65203500002959815884230563530816944178329104448125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F04LogH4 = N3.frac (1144374373733009518001236) (10122383259973611391864275) := rfl
  have hInt19 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10122383259973611391864275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9314785714708545126318651932973849168332729206875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19665122624830474460761 : Int) * (1144374373733009518001236 : Int) * (9314785714708545126318651932973849168332729206875 : Int) = (22504262388173210498988069485611020989631500596 : Int) * 920216659997601035624025 * 10122383259973611391864275 := rfl
  have hBridge23 : ((q11EdgeS000G036082F04LogY ^ 2) * q11EdgeS000G036082F04LogH4) = N3.frac (22504262388173210498988069485611020989631500596) (9314785714708545126318651932973849168332729206875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9314785714708545126318651932973849168332729206875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65203500002959815884230563530816944178329104448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9314785714708545126318651932973849168332729206875 + (22504262388173210498988069485611020989631500596 : Int) * 7) * (65203500002959815884230563530816944178329104448125 : Int) = (9472315551425757599811568419373126315260149711047 : Int) * 7 * 9314785714708545126318651932973849168332729206875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082F04LogY ^ 2) * q11EdgeS000G036082F04LogH4)) = N3.frac (9472315551425757599811568419373126315260149711047) (65203500002959815884230563530816944178329104448125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65203500002959815884230563530816944178329104448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65203500002959815884230563530816944178329104448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9472315551425757599811568419373126315260149711047 : Int) * 65203500002959815884230563530816944178329104448125 = (9472315551425757599811568419373126315260149711047 : Int) * 65203500002959815884230563530816944178329104448125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082F04LogY ^ 2) * q11EdgeS000G036082F04LogH4)) = q11EdgeS000G036082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F04LogY ^ 2) 3 2 q11EdgeS000G036082F04LogH4 q11EdgeS000G036082F04LogH3 q11EdgeS000G036082F04LogH4_exact hBridge32
theorem q11EdgeS000G036082F04LogH2_exact : hsum (q11EdgeS000G036082F04LogY ^ 2) 2 4 = q11EdgeS000G036082F04LogH2 := by
  have hBridge1 : q11EdgeS000G036082F04LogY = N3.frac (-140232387931) (959279239845) := rfl
  have hInt2 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140232387931 : Int) * (-140232387931 : Int) * (920216659997601035624025 : Int) = (19665122624830474460761 : Int) * 959279239845 * 959279239845 := rfl
  have hBridge6 : (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogY) = N3.frac (19665122624830474460761) (920216659997601035624025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F04LogY ^ 2) = (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogY) := pow_two q11EdgeS000G036082F04LogY
  have hBridge8 : (q11EdgeS000G036082F04LogY ^ 2) = N3.frac (19665122624830474460761) (920216659997601035624025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F04LogH2 = N3.frac (12186543645435326420083244640044260071419065483285059648809926529812967392) (60001346992877251013505609436880461376504724012872009073329423212616203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F04LogH3 = N3.frac (9472315551425757599811568419373126315260149711047) (65203500002959815884230563530816944178329104448125) := rfl
  have hInt19 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65203500002959815884230563530816944178329104448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60001346992877251013505609436880461376504724012872009073329423212616203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19665122624830474460761 : Int) * (9472315551425757599811568419373126315260149711047 : Int) * (60001346992877251013505609436880461376504724012872009073329423212616203125 : Int) = (186274246859876217382122752668167796118120680710657834144041887289726767 : Int) * 920216659997601035624025 * 65203500002959815884230563530816944178329104448125 := rfl
  have hBridge23 : ((q11EdgeS000G036082F04LogY ^ 2) * q11EdgeS000G036082F04LogH3) = N3.frac (186274246859876217382122752668167796118120680710657834144041887289726767) (60001346992877251013505609436880461376504724012872009073329423212616203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60001346992877251013505609436880461376504724012872009073329423212616203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (60001346992877251013505609436880461376504724012872009073329423212616203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60001346992877251013505609436880461376504724012872009073329423212616203125 + (186274246859876217382122752668167796118120680710657834144041887289726767 : Int) * 5) * (60001346992877251013505609436880461376504724012872009073329423212616203125 : Int) = (12186543645435326420083244640044260071419065483285059648809926529812967392 : Int) * 5 * 60001346992877251013505609436880461376504724012872009073329423212616203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082F04LogY ^ 2) * q11EdgeS000G036082F04LogH3)) = N3.frac (12186543645435326420083244640044260071419065483285059648809926529812967392) (60001346992877251013505609436880461376504724012872009073329423212616203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (60001346992877251013505609436880461376504724012872009073329423212616203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60001346992877251013505609436880461376504724012872009073329423212616203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12186543645435326420083244640044260071419065483285059648809926529812967392 : Int) * 60001346992877251013505609436880461376504724012872009073329423212616203125 = (12186543645435326420083244640044260071419065483285059648809926529812967392 : Int) * 60001346992877251013505609436880461376504724012872009073329423212616203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082F04LogY ^ 2) * q11EdgeS000G036082F04LogH3)) = q11EdgeS000G036082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F04LogY ^ 2) 2 3 q11EdgeS000G036082F04LogH3 q11EdgeS000G036082F04LogH2 q11EdgeS000G036082F04LogH3_exact hBridge32
theorem q11EdgeS000G036082F04LogH1_exact : hsum (q11EdgeS000G036082F04LogY ^ 2) 1 5 = q11EdgeS000G036082F04LogH1 := by
  have hBridge1 : q11EdgeS000G036082F04LogY = N3.frac (-140232387931) (959279239845) := rfl
  have hInt2 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140232387931 : Int) * (-140232387931 : Int) * (920216659997601035624025 : Int) = (19665122624830474460761 : Int) * 959279239845 * 959279239845 := rfl
  have hBridge6 : (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogY) = N3.frac (19665122624830474460761) (920216659997601035624025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F04LogY ^ 2) = (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogY) := pow_two q11EdgeS000G036082F04LogY
  have hBridge8 : (q11EdgeS000G036082F04LogY ^ 2) = N3.frac (19665122624830474460761) (920216659997601035624025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F04LogH1 = N3.frac (18644396250207869826402660432696490119747065453573644996156526559089898620584624592200743319864687) (55214239125142606623683319590023231066506271598170120452180717811326008043796201990523060530078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F04LogH2 = N3.frac (12186543645435326420083244640044260071419065483285059648809926529812967392) (60001346992877251013505609436880461376504724012872009073329423212616203125) := rfl
  have hInt19 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60001346992877251013505609436880461376504724012872009073329423212616203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55214239125142606623683319590023231066506271598170120452180717811326008043796201990523060530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19665122624830474460761 : Int) * (12186543645435326420083244640044260071419065483285059648809926529812967392 : Int) * (55214239125142606623683319590023231066506271598170120452180717811326008043796201990523060530078125 : Int) = (239649875160334285174887236022079764244974920850271512096287288647895939319223928693056476505312 : Int) * 920216659997601035624025 * 60001346992877251013505609436880461376504724012872009073329423212616203125 := rfl
  have hBridge23 : ((q11EdgeS000G036082F04LogY ^ 2) * q11EdgeS000G036082F04LogH2) = N3.frac (239649875160334285174887236022079764244974920850271512096287288647895939319223928693056476505312) (55214239125142606623683319590023231066506271598170120452180717811326008043796201990523060530078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55214239125142606623683319590023231066506271598170120452180717811326008043796201990523060530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55214239125142606623683319590023231066506271598170120452180717811326008043796201990523060530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55214239125142606623683319590023231066506271598170120452180717811326008043796201990523060530078125 + (239649875160334285174887236022079764244974920850271512096287288647895939319223928693056476505312 : Int) * 3) * (55214239125142606623683319590023231066506271598170120452180717811326008043796201990523060530078125 : Int) = (18644396250207869826402660432696490119747065453573644996156526559089898620584624592200743319864687 : Int) * 3 * 55214239125142606623683319590023231066506271598170120452180717811326008043796201990523060530078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082F04LogY ^ 2) * q11EdgeS000G036082F04LogH2)) = N3.frac (18644396250207869826402660432696490119747065453573644996156526559089898620584624592200743319864687) (55214239125142606623683319590023231066506271598170120452180717811326008043796201990523060530078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55214239125142606623683319590023231066506271598170120452180717811326008043796201990523060530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55214239125142606623683319590023231066506271598170120452180717811326008043796201990523060530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18644396250207869826402660432696490119747065453573644996156526559089898620584624592200743319864687 : Int) * 55214239125142606623683319590023231066506271598170120452180717811326008043796201990523060530078125 = (18644396250207869826402660432696490119747065453573644996156526559089898620584624592200743319864687 : Int) * 55214239125142606623683319590023231066506271598170120452180717811326008043796201990523060530078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082F04LogY ^ 2) * q11EdgeS000G036082F04LogH2)) = q11EdgeS000G036082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F04LogY ^ 2) 1 4 q11EdgeS000G036082F04LogH2 q11EdgeS000G036082F04LogH1 q11EdgeS000G036082F04LogH2_exact hBridge32
theorem q11EdgeS000G036082F04LogH0_exact : hsum (q11EdgeS000G036082F04LogY ^ 2) 0 6 = q11EdgeS000G036082F04LogH0 := by
  have hBridge1 : q11EdgeS000G036082F04LogY = N3.frac (-140232387931) (959279239845) := rfl
  have hInt2 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140232387931 : Int) * (-140232387931 : Int) * (920216659997601035624025 : Int) = (19665122624830474460761 : Int) * 959279239845 * 959279239845 := rfl
  have hBridge6 : (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogY) = N3.frac (19665122624830474460761) (920216659997601035624025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F04LogY ^ 2) = (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogY) := pow_two q11EdgeS000G036082F04LogY
  have hBridge8 : (q11EdgeS000G036082F04LogY ^ 2) = N3.frac (19665122624830474460761) (920216659997601035624025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F04LogH0 = N3.frac (51175707050573861738780102788948927267274872440343810119099832659969472968188335503264894813039914976571320665017187999932) (50809062712047594498231959087611877657992342545769755902735501811778472992663099451730409027788051519794113978141376953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F04LogH1 = N3.frac (18644396250207869826402660432696490119747065453573644996156526559089898620584624592200743319864687) (55214239125142606623683319590023231066506271598170120452180717811326008043796201990523060530078125) := rfl
  have hInt19 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55214239125142606623683319590023231066506271598170120452180717811326008043796201990523060530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50809062712047594498231959087611877657992342545769755902735501811778472992663099451730409027788051519794113978141376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19665122624830474460761 : Int) * (18644396250207869826402660432696490119747065453573644996156526559089898620584624592200743319864687 : Int) * (50809062712047594498231959087611877657992342545769755902735501811778472992663099451730409027788051519794113978141376953125 : Int) = (366644338526267240548143701337049609282529894574054216364330848190999975525236051534485785251863456777206686875811046807 : Int) * 920216659997601035624025 * 55214239125142606623683319590023231066506271598170120452180717811326008043796201990523060530078125 := rfl
  have hBridge23 : ((q11EdgeS000G036082F04LogY ^ 2) * q11EdgeS000G036082F04LogH1) = N3.frac (366644338526267240548143701337049609282529894574054216364330848190999975525236051534485785251863456777206686875811046807) (50809062712047594498231959087611877657992342545769755902735501811778472992663099451730409027788051519794113978141376953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50809062712047594498231959087611877657992342545769755902735501811778472992663099451730409027788051519794113978141376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50809062712047594498231959087611877657992342545769755902735501811778472992663099451730409027788051519794113978141376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50809062712047594498231959087611877657992342545769755902735501811778472992663099451730409027788051519794113978141376953125 + (366644338526267240548143701337049609282529894574054216364330848190999975525236051534485785251863456777206686875811046807 : Int) * 1) * (50809062712047594498231959087611877657992342545769755902735501811778472992663099451730409027788051519794113978141376953125 : Int) = (51175707050573861738780102788948927267274872440343810119099832659969472968188335503264894813039914976571320665017187999932 : Int) * 1 * 50809062712047594498231959087611877657992342545769755902735501811778472992663099451730409027788051519794113978141376953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082F04LogY ^ 2) * q11EdgeS000G036082F04LogH1)) = N3.frac (51175707050573861738780102788948927267274872440343810119099832659969472968188335503264894813039914976571320665017187999932) (50809062712047594498231959087611877657992342545769755902735501811778472992663099451730409027788051519794113978141376953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50809062712047594498231959087611877657992342545769755902735501811778472992663099451730409027788051519794113978141376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50809062712047594498231959087611877657992342545769755902735501811778472992663099451730409027788051519794113978141376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51175707050573861738780102788948927267274872440343810119099832659969472968188335503264894813039914976571320665017187999932 : Int) * 50809062712047594498231959087611877657992342545769755902735501811778472992663099451730409027788051519794113978141376953125 = (51175707050573861738780102788948927267274872440343810119099832659969472968188335503264894813039914976571320665017187999932 : Int) * 50809062712047594498231959087611877657992342545769755902735501811778472992663099451730409027788051519794113978141376953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082F04LogY ^ 2) * q11EdgeS000G036082F04LogH1)) = q11EdgeS000G036082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F04LogY ^ 2) 0 5 q11EdgeS000G036082F04LogH1 q11EdgeS000G036082F04LogH0 q11EdgeS000G036082F04LogH1_exact hBridge32
theorem q11EdgeS000G036082F04LogP0_exact : (q11EdgeS000G036082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G036082F04LogP0 := by
  have hBridge1 : q11EdgeS000G036082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G036082F04LogP1_exact : (q11EdgeS000G036082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G036082F04LogP1 := by
  have hBridge1 : q11EdgeS000G036082F04LogP1 = N3.frac (19665122624830474460761) (920216659997601035624025) := rfl
  have hBridge2 : q11EdgeS000G036082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082F04LogY = N3.frac (-140232387931) (959279239845) := rfl
  have hInt4 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140232387931 : Int) * (-140232387931 : Int) * (920216659997601035624025 : Int) = (19665122624830474460761 : Int) * 959279239845 * 959279239845 := rfl
  have hBridge8 : (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogY) = N3.frac (19665122624830474460761) (920216659997601035624025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F04LogY ^ 2) = (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogY) := pow_two q11EdgeS000G036082F04LogY
  have hBridge10 : (q11EdgeS000G036082F04LogY ^ 2) = N3.frac (19665122624830474460761) (920216659997601035624025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19665122624830474460761 : Int) * (920216659997601035624025 : Int) = (19665122624830474460761 : Int) * 1 * 920216659997601035624025 := rfl
  have hBridge15 : (q11EdgeS000G036082F04LogP0 * (q11EdgeS000G036082F04LogY ^ 2)) = N3.frac (19665122624830474460761) (920216659997601035624025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19665122624830474460761 : Int) * 920216659997601035624025 = (19665122624830474460761 : Int) * 920216659997601035624025 := rfl
  have hBridge19 : (q11EdgeS000G036082F04LogP0 * (q11EdgeS000G036082F04LogY ^ 2)) = q11EdgeS000G036082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F04LogY ^ 2) 0 q11EdgeS000G036082F04LogP0 q11EdgeS000G036082F04LogP1 q11EdgeS000G036082F04LogP0_exact hBridge19
theorem q11EdgeS000G036082F04LogP2_exact : (q11EdgeS000G036082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G036082F04LogP2 := by
  have hBridge1 : q11EdgeS000G036082F04LogP2 = N3.frac (386717047849619409590620370543704273728699121) (846798701337140466028968357543077197121157200625) := rfl
  have hBridge2 : q11EdgeS000G036082F04LogP1 = N3.frac (19665122624830474460761) (920216659997601035624025) := rfl
  have hBridge3 : q11EdgeS000G036082F04LogY = N3.frac (-140232387931) (959279239845) := rfl
  have hInt4 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140232387931 : Int) * (-140232387931 : Int) * (920216659997601035624025 : Int) = (19665122624830474460761 : Int) * 959279239845 * 959279239845 := rfl
  have hBridge8 : (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogY) = N3.frac (19665122624830474460761) (920216659997601035624025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F04LogY ^ 2) = (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogY) := pow_two q11EdgeS000G036082F04LogY
  have hBridge10 : (q11EdgeS000G036082F04LogY ^ 2) = N3.frac (19665122624830474460761) (920216659997601035624025) := hBridge9.trans hBridge8
  have hInt11 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (846798701337140466028968357543077197121157200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19665122624830474460761 : Int) * (19665122624830474460761 : Int) * (846798701337140466028968357543077197121157200625 : Int) = (386717047849619409590620370543704273728699121 : Int) * 920216659997601035624025 * 920216659997601035624025 := rfl
  have hBridge15 : (q11EdgeS000G036082F04LogP1 * (q11EdgeS000G036082F04LogY ^ 2)) = N3.frac (386717047849619409590620370543704273728699121) (846798701337140466028968357543077197121157200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (846798701337140466028968357543077197121157200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (846798701337140466028968357543077197121157200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (386717047849619409590620370543704273728699121 : Int) * 846798701337140466028968357543077197121157200625 = (386717047849619409590620370543704273728699121 : Int) * 846798701337140466028968357543077197121157200625 := rfl
  have hBridge19 : (q11EdgeS000G036082F04LogP1 * (q11EdgeS000G036082F04LogY ^ 2)) = q11EdgeS000G036082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F04LogY ^ 2) 1 q11EdgeS000G036082F04LogP1 q11EdgeS000G036082F04LogP2 q11EdgeS000G036082F04LogP1_exact hBridge19
theorem q11EdgeS000G036082F04LogP3_exact : (q11EdgeS000G036082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G036082F04LogP3 := by
  have hBridge1 : q11EdgeS000G036082F04LogP3 = N3.frac (7604838167075199833110029740773111738058474737574306045322489691081) (779238272634769493681891031647798199694866545621714403549732768995015625) := rfl
  have hBridge2 : q11EdgeS000G036082F04LogP2 = N3.frac (386717047849619409590620370543704273728699121) (846798701337140466028968357543077197121157200625) := rfl
  have hBridge3 : q11EdgeS000G036082F04LogY = N3.frac (-140232387931) (959279239845) := rfl
  have hInt4 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140232387931 : Int) * (-140232387931 : Int) * (920216659997601035624025 : Int) = (19665122624830474460761 : Int) * 959279239845 * 959279239845 := rfl
  have hBridge8 : (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogY) = N3.frac (19665122624830474460761) (920216659997601035624025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F04LogY ^ 2) = (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogY) := pow_two q11EdgeS000G036082F04LogY
  have hBridge10 : (q11EdgeS000G036082F04LogY ^ 2) = N3.frac (19665122624830474460761) (920216659997601035624025) := hBridge9.trans hBridge8
  have hInt11 : (846798701337140466028968357543077197121157200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (779238272634769493681891031647798199694866545621714403549732768995015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (386717047849619409590620370543704273728699121 : Int) * (19665122624830474460761 : Int) * (779238272634769493681891031647798199694866545621714403549732768995015625 : Int) = (7604838167075199833110029740773111738058474737574306045322489691081 : Int) * 846798701337140466028968357543077197121157200625 * 920216659997601035624025 := rfl
  have hBridge15 : (q11EdgeS000G036082F04LogP2 * (q11EdgeS000G036082F04LogY ^ 2)) = N3.frac (7604838167075199833110029740773111738058474737574306045322489691081) (779238272634769493681891031647798199694866545621714403549732768995015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (779238272634769493681891031647798199694866545621714403549732768995015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (779238272634769493681891031647798199694866545621714403549732768995015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7604838167075199833110029740773111738058474737574306045322489691081 : Int) * 779238272634769493681891031647798199694866545621714403549732768995015625 = (7604838167075199833110029740773111738058474737574306045322489691081 : Int) * 779238272634769493681891031647798199694866545621714403549732768995015625 := rfl
  have hBridge19 : (q11EdgeS000G036082F04LogP2 * (q11EdgeS000G036082F04LogY ^ 2)) = q11EdgeS000G036082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F04LogY ^ 2) 2 q11EdgeS000G036082F04LogP2 q11EdgeS000G036082F04LogP3 q11EdgeS000G036082F04LogP2_exact hBridge19
theorem q11EdgeS000G036082F04LogP4_exact : (q11EdgeS000G036082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G036082F04LogP4 := by
  have hBridge1 : q11EdgeS000G036082F04LogP4 = N3.frac (149550075097524828023389518342528544033522895982717059981744424198241721169090474946172641) (717068040586267618489393760909392611253328202573637927950398932614623481088262363513286500390625) := rfl
  have hBridge2 : q11EdgeS000G036082F04LogP3 = N3.frac (7604838167075199833110029740773111738058474737574306045322489691081) (779238272634769493681891031647798199694866545621714403549732768995015625) := rfl
  have hBridge3 : q11EdgeS000G036082F04LogY = N3.frac (-140232387931) (959279239845) := rfl
  have hInt4 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140232387931 : Int) * (-140232387931 : Int) * (920216659997601035624025 : Int) = (19665122624830474460761 : Int) * 959279239845 * 959279239845 := rfl
  have hBridge8 : (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogY) = N3.frac (19665122624830474460761) (920216659997601035624025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F04LogY ^ 2) = (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogY) := pow_two q11EdgeS000G036082F04LogY
  have hBridge10 : (q11EdgeS000G036082F04LogY ^ 2) = N3.frac (19665122624830474460761) (920216659997601035624025) := hBridge9.trans hBridge8
  have hInt11 : (779238272634769493681891031647798199694866545621714403549732768995015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (717068040586267618489393760909392611253328202573637927950398932614623481088262363513286500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7604838167075199833110029740773111738058474737574306045322489691081 : Int) * (19665122624830474460761 : Int) * (717068040586267618489393760909392611253328202573637927950398932614623481088262363513286500390625 : Int) = (149550075097524828023389518342528544033522895982717059981744424198241721169090474946172641 : Int) * 779238272634769493681891031647798199694866545621714403549732768995015625 * 920216659997601035624025 := rfl
  have hBridge15 : (q11EdgeS000G036082F04LogP3 * (q11EdgeS000G036082F04LogY ^ 2)) = N3.frac (149550075097524828023389518342528544033522895982717059981744424198241721169090474946172641) (717068040586267618489393760909392611253328202573637927950398932614623481088262363513286500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (717068040586267618489393760909392611253328202573637927950398932614623481088262363513286500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (717068040586267618489393760909392611253328202573637927950398932614623481088262363513286500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (149550075097524828023389518342528544033522895982717059981744424198241721169090474946172641 : Int) * 717068040586267618489393760909392611253328202573637927950398932614623481088262363513286500390625 = (149550075097524828023389518342528544033522895982717059981744424198241721169090474946172641 : Int) * 717068040586267618489393760909392611253328202573637927950398932614623481088262363513286500390625 := rfl
  have hBridge19 : (q11EdgeS000G036082F04LogP3 * (q11EdgeS000G036082F04LogY ^ 2)) = q11EdgeS000G036082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F04LogY ^ 2) 3 q11EdgeS000G036082F04LogP3 q11EdgeS000G036082F04LogP4 q11EdgeS000G036082F04LogP3_exact hBridge19
theorem q11EdgeS000G036082F04LogP5_exact : (q11EdgeS000G036082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G036082F04LogP5 := by
  have hBridge1 : q11EdgeS000G036082F04LogP5 = N3.frac (2940920565345432019937850404360654724380382227311218340186161346850670825173134061519117715420674088535286239801) (659857957299319409067947520618336073480420033061944881853707815737382766138481811061433883477766902854469012703134765625) := rfl
  have hBridge2 : q11EdgeS000G036082F04LogP4 = N3.frac (149550075097524828023389518342528544033522895982717059981744424198241721169090474946172641) (717068040586267618489393760909392611253328202573637927950398932614623481088262363513286500390625) := rfl
  have hBridge3 : q11EdgeS000G036082F04LogY = N3.frac (-140232387931) (959279239845) := rfl
  have hInt4 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140232387931 : Int) * (-140232387931 : Int) * (920216659997601035624025 : Int) = (19665122624830474460761 : Int) * 959279239845 * 959279239845 := rfl
  have hBridge8 : (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogY) = N3.frac (19665122624830474460761) (920216659997601035624025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F04LogY ^ 2) = (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogY) := pow_two q11EdgeS000G036082F04LogY
  have hBridge10 : (q11EdgeS000G036082F04LogY ^ 2) = N3.frac (19665122624830474460761) (920216659997601035624025) := hBridge9.trans hBridge8
  have hInt11 : (717068040586267618489393760909392611253328202573637927950398932614623481088262363513286500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (659857957299319409067947520618336073480420033061944881853707815737382766138481811061433883477766902854469012703134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (149550075097524828023389518342528544033522895982717059981744424198241721169090474946172641 : Int) * (19665122624830474460761 : Int) * (659857957299319409067947520618336073480420033061944881853707815737382766138481811061433883477766902854469012703134765625 : Int) = (2940920565345432019937850404360654724380382227311218340186161346850670825173134061519117715420674088535286239801 : Int) * 717068040586267618489393760909392611253328202573637927950398932614623481088262363513286500390625 * 920216659997601035624025 := rfl
  have hBridge15 : (q11EdgeS000G036082F04LogP4 * (q11EdgeS000G036082F04LogY ^ 2)) = N3.frac (2940920565345432019937850404360654724380382227311218340186161346850670825173134061519117715420674088535286239801) (659857957299319409067947520618336073480420033061944881853707815737382766138481811061433883477766902854469012703134765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (659857957299319409067947520618336073480420033061944881853707815737382766138481811061433883477766902854469012703134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (659857957299319409067947520618336073480420033061944881853707815737382766138481811061433883477766902854469012703134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2940920565345432019937850404360654724380382227311218340186161346850670825173134061519117715420674088535286239801 : Int) * 659857957299319409067947520618336073480420033061944881853707815737382766138481811061433883477766902854469012703134765625 = (2940920565345432019937850404360654724380382227311218340186161346850670825173134061519117715420674088535286239801 : Int) * 659857957299319409067947520618336073480420033061944881853707815737382766138481811061433883477766902854469012703134765625 := rfl
  have hBridge19 : (q11EdgeS000G036082F04LogP4 * (q11EdgeS000G036082F04LogY ^ 2)) = q11EdgeS000G036082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F04LogY ^ 2) 4 q11EdgeS000G036082F04LogP4 q11EdgeS000G036082F04LogP5 q11EdgeS000G036082F04LogP4_exact hBridge19
theorem q11EdgeS000G036082F04LogP6_exact : (q11EdgeS000G036082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G036082F04LogP6 := by
  have hBridge1 : q11EdgeS000G036082F04LogP6 = N3.frac (57833563547403685010980023981172728791160039455260055480671962051659473794569299689291383008242742780992303024574001370143518810948561) (607212285538819351152915680496219461815492483176692704692518277341733780926094418913654620686432963014617979002283465852020962459056093994140625) := rfl
  have hBridge2 : q11EdgeS000G036082F04LogP5 = N3.frac (2940920565345432019937850404360654724380382227311218340186161346850670825173134061519117715420674088535286239801) (659857957299319409067947520618336073480420033061944881853707815737382766138481811061433883477766902854469012703134765625) := rfl
  have hBridge3 : q11EdgeS000G036082F04LogY = N3.frac (-140232387931) (959279239845) := rfl
  have hInt4 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140232387931 : Int) * (-140232387931 : Int) * (920216659997601035624025 : Int) = (19665122624830474460761 : Int) * 959279239845 * 959279239845 := rfl
  have hBridge8 : (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogY) = N3.frac (19665122624830474460761) (920216659997601035624025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F04LogY ^ 2) = (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogY) := pow_two q11EdgeS000G036082F04LogY
  have hBridge10 : (q11EdgeS000G036082F04LogY ^ 2) = N3.frac (19665122624830474460761) (920216659997601035624025) := hBridge9.trans hBridge8
  have hInt11 : (659857957299319409067947520618336073480420033061944881853707815737382766138481811061433883477766902854469012703134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (607212285538819351152915680496219461815492483176692704692518277341733780926094418913654620686432963014617979002283465852020962459056093994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2940920565345432019937850404360654724380382227311218340186161346850670825173134061519117715420674088535286239801 : Int) * (19665122624830474460761 : Int) * (607212285538819351152915680496219461815492483176692704692518277341733780926094418913654620686432963014617979002283465852020962459056093994140625 : Int) = (57833563547403685010980023981172728791160039455260055480671962051659473794569299689291383008242742780992303024574001370143518810948561 : Int) * 659857957299319409067947520618336073480420033061944881853707815737382766138481811061433883477766902854469012703134765625 * 920216659997601035624025 := rfl
  have hBridge15 : (q11EdgeS000G036082F04LogP5 * (q11EdgeS000G036082F04LogY ^ 2)) = N3.frac (57833563547403685010980023981172728791160039455260055480671962051659473794569299689291383008242742780992303024574001370143518810948561) (607212285538819351152915680496219461815492483176692704692518277341733780926094418913654620686432963014617979002283465852020962459056093994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (607212285538819351152915680496219461815492483176692704692518277341733780926094418913654620686432963014617979002283465852020962459056093994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (607212285538819351152915680496219461815492483176692704692518277341733780926094418913654620686432963014617979002283465852020962459056093994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57833563547403685010980023981172728791160039455260055480671962051659473794569299689291383008242742780992303024574001370143518810948561 : Int) * 607212285538819351152915680496219461815492483176692704692518277341733780926094418913654620686432963014617979002283465852020962459056093994140625 = (57833563547403685010980023981172728791160039455260055480671962051659473794569299689291383008242742780992303024574001370143518810948561 : Int) * 607212285538819351152915680496219461815492483176692704692518277341733780926094418913654620686432963014617979002283465852020962459056093994140625 := rfl
  have hBridge19 : (q11EdgeS000G036082F04LogP5 * (q11EdgeS000G036082F04LogY ^ 2)) = q11EdgeS000G036082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F04LogY ^ 2) 5 q11EdgeS000G036082F04LogP5 q11EdgeS000G036082F04LogP6 q11EdgeS000G036082F04LogP5_exact hBridge19
def q11EdgeS000G036082F04LogPositive : QI := ⟨((531119502237 : Rat) / 137438953472), ((4248956017961 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G036082F04LogPositive_exact : logPos q11EdgeS000G036082F04LogArgument q11EdgeS000G036082F04LogK = q11EdgeS000G036082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G036082F04LogArgument q11EdgeS000G036082F04LogK q11EdgeS000G036082F04LogDown q11EdgeS000G036082F04LogUp q11EdgeS000G036082F04LogY q11EdgeS000G036082F04LogH0 q11EdgeS000G036082F04LogP6 q11EdgeS000G036082F04LogPositive
    q11EdgeS000G036082F04LogDown_exact q11EdgeS000G036082F04LogUp_exact q11EdgeS000G036082F04LogY_exact q11EdgeS000G036082F04LogH0_exact q11EdgeS000G036082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F04LogDown = N3.frac (409523425957) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G036082F04LogUp = N3.frac (819046851915) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G036082F04LogY = N3.frac (-140232387931) (959279239845) := rfl
  have hBridge7 : q11EdgeS000G036082F04LogH0 = N3.frac (51175707050573861738780102788948927267274872440343810119099832659969472968188335503264894813039914976571320665017187999932) (50809062712047594498231959087611877657992342545769755902735501811778472992663099451730409027788051519794113978141376953125) := rfl
  have hBridge8 : q11EdgeS000G036082F04LogP6 = N3.frac (57833563547403685010980023981172728791160039455260055480671962051659473794569299689291383008242742780992303024574001370143518810948561) (607212285538819351152915680496219461815492483176692704692518277341733780926094418913654620686432963014617979002283465852020962459056093994140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (409523425957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409523425956 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G036082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (959279239845 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 959279239844 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-140232387931 : Int) * 1 < (0 : Int) * 959279239845 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140232387930 rfl
  have hBridge16 : q11EdgeS000G036082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G036082F04LogY) = N3.frac (140232387931) (959279239845) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140232387931) (959279239845))
  have hInt18 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50809062712047594498231959087611877657992342545769755902735501811778472992663099451730409027788051519794113978141376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48740079055649950573724757910049461756152033246136863562767313934097473839936720304237583042047447543681794627856749029535352197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-140232387931 : Int) * (51175707050573861738780102788948927267274872440343810119099832659969472968188335503264894813039914976571320665017187999932 : Int) * (48740079055649950573724757910049461756152033246136863562767313934097473839936720304237583042047447543681794627856749029535352197265625 : Int) = (-7176491603759285615521369561003940988290793633262833835636211046090022747892604686563022846476123074381806215785687208389222225620692 : Int) * 959279239845 * 50809062712047594498231959087611877657992342545769755902735501811778472992663099451730409027788051519794113978141376953125 := rfl
  have hBridge22 : (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogH0) = N3.frac (-7176491603759285615521369561003940988290793633262833835636211046090022747892604686563022846476123074381806215785687208389222225620692) (48740079055649950573724757910049461756152033246136863562767313934097473839936720304237583042047447543681794627856749029535352197265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48740079055649950573724757910049461756152033246136863562767313934097473839936720304237583042047447543681794627856749029535352197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48740079055649950573724757910049461756152033246136863562767313934097473839936720304237583042047447543681794627856749029535352197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7176491603759285615521369561003940988290793633262833835636211046090022747892604686563022846476123074381806215785687208389222225620692 : Int) * (48740079055649950573724757910049461756152033246136863562767313934097473839936720304237583042047447543681794627856749029535352197265625 : Int) = (-14352983207518571231042739122007881976581587266525667671272422092180045495785209373126045692952246148763612431571374416778444451241384 : Int) * 1 * 48740079055649950573724757910049461756152033246136863562767313934097473839936720304237583042047447543681794627856749029535352197265625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogH0)) = N3.frac (-14352983207518571231042739122007881976581587266525667671272422092180045495785209373126045692952246148763612431571374416778444451241384) (48740079055649950573724757910049461756152033246136863562767313934097473839936720304237583042047447543681794627856749029535352197265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (607212285538819351152915680496219461815492483176692704692518277341733780926094418913654620686432963014617979002283465852020962459056093994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (582486139696223713412745078341794297726660632906049228578595997547147268661141614300187595222953224865213734520380654641738684124728611782914088634033203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140232387931 : Int) * (57833563547403685010980023981172728791160039455260055480671962051659473794569299689291383008242742780992303024574001370143518810948561 : Int) * (582486139696223713412745078341794297726660632906049228578595997547147268661141614300187595222953224865213734520380654641738684124728611782914088634033203125 : Int) = (8110138718811654064318680717419497144159807336395294018654173254983221991471370635091706988507398076279562410867165986154891451042334456238217291 : Int) * 959279239845 * 607212285538819351152915680496219461815492483176692704692518277341733780926094418913654620686432963014617979002283465852020962459056093994140625 := rfl
  have hBridge32 : ((-q11EdgeS000G036082F04LogY) * q11EdgeS000G036082F04LogP6) = N3.frac (8110138718811654064318680717419497144159807336395294018654173254983221991471370635091706988507398076279562410867165986154891451042334456238217291) (582486139696223713412745078341794297726660632906049228578595997547147268661141614300187595222953224865213734520380654641738684124728611782914088634033203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (959279239845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-140232387931 : Int) * (-140232387931 : Int) * (920216659997601035624025 : Int) = (19665122624830474460761 : Int) * 959279239845 * 959279239845 := rfl
  have hBridge37 : (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogY) = N3.frac (19665122624830474460761) (920216659997601035624025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G036082F04LogY ^ 2) = (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogY) := pow_two q11EdgeS000G036082F04LogY
  have hBridge39 : (q11EdgeS000G036082F04LogY ^ 2) = N3.frac (19665122624830474460761) (920216659997601035624025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 920216659997601035624025 - (19665122624830474460761 : Int) * 1) * (920216659997601035624025 : Int) = (900551537372770561163264 : Int) * 1 * 920216659997601035624025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G036082F04LogY ^ 2)) = N3.frac (900551537372770561163264) (920216659997601035624025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (582486139696223713412745078341794297726660632906049228578595997547147268661141614300187595222953224865213734520380654641738684124728611782914088634033203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (920216659997601035624025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (570038352275791404465692793672457583463796844383101373408037607866019688243643903205880369129806853558554196860881914533193907773797258084168499200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (900551537372770561163264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8110138718811654064318680717419497144159807336395294018654173254983221991471370635091706988507398076279562410867165986154891451042334456238217291 : Int) * 920216659997601035624025 * (570038352275791404465692793672457583463796844383101373408037607866019688243643903205880369129806853558554196860881914533193907773797258084168499200000000000 : Int) = (8110138718811654064318680717419497144159807336395294018654173254983221991471370635091706988507398076279562410867165986154891451042334456238217291 : Int) * 582486139696223713412745078341794297726660632906049228578595997547147268661141614300187595222953224865213734520380654641738684124728611782914088634033203125 * (900551537372770561163264 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G036082F04LogY) * q11EdgeS000G036082F04LogP6) / ((1 : Rat) - (q11EdgeS000G036082F04LogY ^ 2))) = N3.frac (8110138718811654064318680717419497144159807336395294018654173254983221991471370635091706988507398076279562410867165986154891451042334456238217291) (570038352275791404465692793672457583463796844383101373408037607866019688243643903205880369129806853558554196860881914533193907773797258084168499200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (570038352275791404465692793672457583463796844383101373408037607866019688243643903205880369129806853558554196860881914533193907773797258084168499200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (285019176137895702232846396836228791731898422191550686704018803933009844121821951602940184564903426779277098430440957266596953886898629042084249600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8110138718811654064318680717419497144159807336395294018654173254983221991471370635091706988507398076279562410867165986154891451042334456238217291 : Int) * (285019176137895702232846396836228791731898422191550686704018803933009844121821951602940184564903426779277098430440957266596953886898629042084249600000000000 : Int) = (8110138718811654064318680717419497144159807336395294018654173254983221991471370635091706988507398076279562410867165986154891451042334456238217291 : Int) * 1 * 570038352275791404465692793672457583463796844383101373408037607866019688243643903205880369129806853558554196860881914533193907773797258084168499200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G036082F04LogY) * q11EdgeS000G036082F04LogP6) / ((1 : Rat) - (q11EdgeS000G036082F04LogY ^ 2)))) = N3.frac (8110138718811654064318680717419497144159807336395294018654173254983221991471370635091706988507398076279562410867165986154891451042334456238217291) (285019176137895702232846396836228791731898422191550686704018803933009844121821951602940184564903426779277098430440957266596953886898629042084249600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G036082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G036082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G036082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G036082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((819046851915 : Int) * 549755813888 - (409523425957 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G036082F04LogUp - q11EdgeS000G036082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819046851914 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (409523425957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (819046851914 : Int) = (1 : Int) * 1099511627776 * (409523425957 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G036082F04LogUp - q11EdgeS000G036082F04LogDown) / q11EdgeS000G036082F04LogDown) = N3.frac (1) (819046851914) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (48740079055649950573724757910049461756152033246136863562767313934097473839936720304237583042047447543681794627856749029535352197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (285019176137895702232846396836228791731898422191550686704018803933009844121821951602940184564903426779277098430440957266596953886898629042084249600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4389295312523593814385834511277923392671235701749880575241889580568351599476058054685278842299512772400867315828790741905593089858238887248097443840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14352983207518571231042739122007881976581587266525667671272422092180045495785209373126045692952246148763612431571374416778444451241384 : Int) * 285019176137895702232846396836228791731898422191550686704018803933009844121821951602940184564903426779277098430440957266596953886898629042084249600000000000 - (8110138718811654064318680717419497144159807336395294018654173254983221991471370635091706988507398076279562410867165986154891451042334456238217291 : Int) * 48740079055649950573724757910049461756152033246136863562767313934097473839936720304237583042047447543681794627856749029535352197265625) * (4389295312523593814385834511277923392671235701749880575241889580568351599476058054685278842299512772400867315828790741905593089858238887248097443840000000000 : Int) = (-1292560109466537024549011822102587996156023634981753099175831166190006930704008350244911660267102901286903439576981794524102807381402062624523132124458278019 : Int) * 48740079055649950573724757910049461756152033246136863562767313934097473839936720304237583042047447543681794627856749029535352197265625 * 285019176137895702232846396836228791731898422191550686704018803933009844121821951602940184564903426779277098430440957266596953886898629042084249600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082F04LogY) * q11EdgeS000G036082F04LogP6) / ((1 : Rat) - (q11EdgeS000G036082F04LogY ^ 2))))) = N3.frac (-1292560109466537024549011822102587996156023634981753099175831166190006930704008350244911660267102901286903439576981794524102807381402062624523132124458278019) (4389295312523593814385834511277923392671235701749880575241889580568351599476058054685278842299512772400867315828790741905593089858238887248097443840000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G036082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4389295312523593814385834511277923392671235701749880575241889580568351599476058054685278842299512772400867315828790741905593089858238887248097443840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (214321060181816104218058325745992353157775180749505887462982889676189042943166897201429630971655897089886099405702672944609037590734320666411008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1292560109466537024549011822102587996156023634981753099175831166190006930704008350244911660267102901286903439576981794524102807381402062624523132124458278019 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 4389295312523593814385834511277923392671235701749880575241889580568351599476058054685278842299512772400867315828790741905593089858238887248097443840000000000) * (214321060181816104218058325745992353157775180749505887462982889676189042943166897201429630971655897089886099405702672944609037590734320666411008000000000000000000000 : Int) = (828222945002819400500711164042278174150205921331096504309119841794126669175511244189502848493142112672504881852073978592441514357157280740772902322948932724332689641 : Int) * 4389295312523593814385834511277923392671235701749880575241889580568351599476058054685278842299512772400867315828790741905593089858238887248097443840000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082F04LogY) * q11EdgeS000G036082F04LogP6) / ((1 : Rat) - (q11EdgeS000G036082F04LogY ^ 2))))) + ((q11EdgeS000G036082F04LogK : Rat) * L2.lo)) = N3.frac (828222945002819400500711164042278174150205921331096504309119841794126669175511244189502848493142112672504881852073978592441514357157280740772902322948932724332689641) (214321060181816104218058325745992353157775180749505887462982889676189042943166897201429630971655897089886099405702672944609037590734320666411008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (48740079055649950573724757910049461756152033246136863562767313934097473839936720304237583042047447543681794627856749029535352197265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (285019176137895702232846396836228791731898422191550686704018803933009844121821951602940184564903426779277098430440957266596953886898629042084249600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7315492187539323023976390852129872321118726169583134292069815967613919332460096757808798070499187954001445526381317903175988483097064812080162406400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14352983207518571231042739122007881976581587266525667671272422092180045495785209373126045692952246148763612431571374416778444451241384 : Int) * 285019176137895702232846396836228791731898422191550686704018803933009844121821951602940184564903426779277098430440957266596953886898629042084249600000000000 + (8110138718811654064318680717419497144159807336395294018654173254983221991471370635091706988507398076279562410867165986154891451042334456238217291 : Int) * 48740079055649950573724757910049461756152033246136863562767313934097473839936720304237583042047447543681794627856749029535352197265625) * (7315492187539323023976390852129872321118726169583134292069815967613919332460096757808798070499187954001445526381317903175988483097064812080162406400000000000 : Int) = (-2154266848694574586682688128202621050099171871569385055358093517359097324084208521512655741177130543401459298045952120448990158346385676554032051453868642427 : Int) * 48740079055649950573724757910049461756152033246136863562767313934097473839936720304237583042047447543681794627856749029535352197265625 * 285019176137895702232846396836228791731898422191550686704018803933009844121821951602940184564903426779277098430440957266596953886898629042084249600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082F04LogY) * q11EdgeS000G036082F04LogP6) / ((1 : Rat) - (q11EdgeS000G036082F04LogY ^ 2))))) = N3.frac (-2154266848694574586682688128202621050099171871569385055358093517359097324084208521512655741177130543401459298045952120448990158346385676554032051453868642427) (7315492187539323023976390852129872321118726169583134292069815967613919332460096757808798070499187954001445526381317903175988483097064812080162406400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7315492187539323023976390852129872321118726169583134292069815967613919332460096757808798070499187954001445526381317903175988483097064812080162406400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819046851914 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7315492187539323023976390852129872321118726169583134292069815967613919332460096757808798070499187954001445526381317903175988483097064812080162406400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2154266848694574586682688128202621050099171871569385055358093517359097324084208521512655741177130543401459298045952120448990158346385676554032051453868642427 : Int) * 819046851914 + (1 : Int) * 7315492187539323023976390852129872321118726169583134292069815967613919332460096757808798070499187954001445526381317903175988483097064812080162406400000000000) * (7315492187539323023976390852129872321118726169583134292069815967613919332460096757808798070499187954001445526381317903175988483097064812080162406400000000000 : Int) = (-2154266848685642872739286694528459374488326868988688491748661515339167738735740734870789341074039360921259704229188863303081540633117022654806553853868642427 : Int) * 7315492187539323023976390852129872321118726169583134292069815967613919332460096757808798070499187954001445526381317903175988483097064812080162406400000000000 * 819046851914 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082F04LogY) * q11EdgeS000G036082F04LogP6) / ((1 : Rat) - (q11EdgeS000G036082F04LogY ^ 2))))) + ((q11EdgeS000G036082F04LogUp - q11EdgeS000G036082F04LogDown) / q11EdgeS000G036082F04LogDown)) = N3.frac (-2154266848685642872739286694528459374488326868988688491748661515339167738735740734870789341074039360921259704229188863303081540633117022654806553853868642427) (7315492187539323023976390852129872321118726169583134292069815967613919332460096757808798070499187954001445526381317903175988483097064812080162406400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G036082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7315492187539323023976390852129872321118726169583134292069815967613919332460096757808798070499187954001445526381317903175988483097064812080162406400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (71440353393938701406019441915330784385925060249835295820994296558729680981055632400476543657218632363295366468567557648203012530244773555470336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2154266848685642872739286694528459374488326868988688491748661515339167738735740734870789341074039360921259704229188863303081540633117022654806553853868642427 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 7315492187539323023976390852129872321118726169583134292069815967613919332460096757808798070499187954001445526381317903175988483097064812080162406400000000000) * (71440353393938701406019441915330784385925060249835295820994296558729680981055632400476543657218632363295366468567557648203012530244773555470336000000000000000000000 : Int) = (276074315005092653372173506133569514012785803865837629439020768736014318939265714970814884478500750335207670417053070227048523778175223031479521450606781707041374813 : Int) * 7315492187539323023976390852129872321118726169583134292069815967613919332460096757808798070499187954001445526381317903175988483097064812080162406400000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082F04LogY) * q11EdgeS000G036082F04LogP6) / ((1 : Rat) - (q11EdgeS000G036082F04LogY ^ 2))))) + ((q11EdgeS000G036082F04LogUp - q11EdgeS000G036082F04LogDown) / q11EdgeS000G036082F04LogDown)) + ((q11EdgeS000G036082F04LogK : Rat) * L2.hi)) = N3.frac (276074315005092653372173506133569514012785803865837629439020768736014318939265714970814884478500750335207670417053070227048523778175223031479521450606781707041374813) (71440353393938701406019441915330784385925060249835295820994296558729680981055632400476543657218632363295366468567557648203012530244773555470336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (214321060181816104218058325745992353157775180749505887462982889676189042943166897201429630971655897089886099405702672944609037590734320666411008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4248956017896 : Int) * 214321060181816104218058325745992353157775180749505887462982889676189042943166897201429630971655897089886099405702672944609037590734320666411008000000000000000000000 ≤ (828222945002819400500711164042278174150205921331096504309119841794126669175511244189502848493142112672504881852073978592441514357157280740772902322948932724332689641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104164026164168806980552889163165080105545835540466508396525508793652559478867347295563333233424537421980455258673798817003058084575371718033492252949870544123068416 rfl
  have hInt115 : (828222945002819400500711164042278174150205921331096504309119841794126669175511244189502848493142112672504881852073978592441514357157280740772902322948932724332689641 : Int) * 1099511627776 < ((4248956017896 : Int)+1) * 214321060181816104218058325745992353157775180749505887462982889676189042943166897201429630971655897089886099405702672944609037590734320666411008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110157034017647297237505436582827273052229345209039379066457380882536483464299549905866297738231359667905644147028874127605979506158948948377515747050129455876931583 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082F04LogY) * q11EdgeS000G036082F04LogP6) / ((1 : Rat) - (q11EdgeS000G036082F04LogY ^ 2))))) + ((q11EdgeS000G036082F04LogK : Rat) * L2.lo))) = N3.frac (4248956017896) 1099511627776 := root129_rdn_cert (4248956017896 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (71440353393938701406019441915330784385925060249835295820994296558729680981055632400476543657218632363295366468567557648203012530244773555470336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4248956017961 : Int)-1) * 71440353393938701406019441915330784385925060249835295820994296558729680981055632400476543657218632363295366468567557648203012530244773555470336000000000000000000000 < (276074315005092653372173506133569514012785803865837629439020768736014318939265714970814884478500750335207670417053070227048523778175223031479521450606781707041374813 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28649112483606177116731328823873014838544184780267890354557274028785908190755021965981501636898969651224784169149613294463907940743894302936777613761981622557605887 rfl
  have hInt119 : (276074315005092653372173506133569514012785803865837629439020768736014318939265714970814884478500750335207670417053070227048523778175223031479521450606781707041374813 : Int) * 1099511627776 ≤ (4248956017961 : Int) * 71440353393938701406019441915330784385925060249835295820994296558729680981055632400476543657218632363295366468567557648203012530244773555470336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42791240910332524289288113091457769547380875469567405466437022529943772790300610434495042020319662712070582299417944353739104589500879252533558386238018377442394112 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082F04LogY) * q11EdgeS000G036082F04LogP6) / ((1 : Rat) - (q11EdgeS000G036082F04LogY ^ 2))))) + ((q11EdgeS000G036082F04LogUp - q11EdgeS000G036082F04LogDown) / q11EdgeS000G036082F04LogDown)) + ((q11EdgeS000G036082F04LogK : Rat) * L2.hi))) = N3.frac (4248956017961) 1099511627776 := root129_rup_cert (4248956017961 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G036082F04LogPositive.lo = N3.frac (531119502237) (137438953472) := rfl
  have hBridge122 : q11EdgeS000G036082F04LogPositive.hi = N3.frac (4248956017961) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4248956017896 : Int) * 137438953472 = (531119502237 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082F04LogY) * q11EdgeS000G036082F04LogP6) / ((1 : Rat) - (q11EdgeS000G036082F04LogY ^ 2))))) + ((q11EdgeS000G036082F04LogK : Rat) * L2.lo))) = q11EdgeS000G036082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4248956017961 : Int) * 1099511627776 = (4248956017961 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G036082F04LogY * q11EdgeS000G036082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082F04LogY) * q11EdgeS000G036082F04LogP6) / ((1 : Rat) - (q11EdgeS000G036082F04LogY ^ 2))))) + ((q11EdgeS000G036082F04LogUp - q11EdgeS000G036082F04LogDown) / q11EdgeS000G036082F04LogDown)) + ((q11EdgeS000G036082F04LogK : Rat) * L2.hi))) = q11EdgeS000G036082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G036082F04LogValue : QI := ⟨((531119502237 : Rat) / 137438953472), ((4248956017961 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G036082F04LogValue_exact : logI q11EdgeS000G036082F04LogArgument = q11EdgeS000G036082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G036082F04LogArgument q11EdgeS000G036082F04LogK q11EdgeS000G036082F04LogPositive q11EdgeS000G036082F04LogValue q11EdgeS000G036082F04LogK_exact q11EdgeS000G036082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F04LogArgument = N3.frac (1909983919746637980259786516090498174235401) (40062755638585110169598444740410025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40062755638585110169598444740410025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40062755638585110169598444740410024999999 rfl
  have hInt7 : (0 : Int) * 40062755638585110169598444740410025000000 < (1909983919746637980259786516090498174235401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1909983919746637980259786516090498174235400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G036082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082F04LogPositive.lo = N3.frac (531119502237) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G036082F04LogPositive.hi = N3.frac (4248956017961) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G036082F04LogValue.lo = N3.frac (531119502237) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G036082F04LogValue.hi = N3.frac (4248956017961) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (531119502237 : Int) * 137438953472 = (531119502237 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G036082F04LogPositive.lo = q11EdgeS000G036082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4248956017961 : Int) * 1099511627776 = (4248956017961 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G036082F04LogPositive.hi = q11EdgeS000G036082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G036082F04AtanMagnitude : Rat := ((1381962168734564472701 : Rat) / 12825128970000000000)
def q11EdgeS000G036082F04AtanReduced : Rat := ((12825128970000000000 : Rat) / 1381962168734564472701)
def q11EdgeS000G036082F04AtanRatio : Rat := ((12825128970000000000 : Rat) / 1381962168734564472701)
def q11EdgeS000G036082F04AtanDown : Rat := ((10203881661 : Rat) / 1099511627776)
def q11EdgeS000G036082F04AtanUp : Rat := ((5101940831 : Rat) / 549755813888)
def q11EdgeS000G036082F04AtanIndex : Nat := 0
theorem q11EdgeS000G036082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G036082F04AtanArgument = q11EdgeS000G036082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G036082F04AtanArgument = N3.frac (1381962168734564472701) (12825128970000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt5 : (0 : Int) * 12825128970000000000 ≤ (1381962168734564472701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1381962168734564472701 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G036082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G036082F04AtanMagnitude = N3.frac (1381962168734564472701) (12825128970000000000) := rfl
  have hInt8 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1381962168734564472701 : Int) * 12825128970000000000 = (1381962168734564472701 : Int) * 12825128970000000000 := rfl
  have hBridge11 : q11EdgeS000G036082F04AtanArgument = q11EdgeS000G036082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G036082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G036082F04AtanMagnitude = q11EdgeS000G036082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G036082F04AtanMagnitude = N3.frac (1381962168734564472701) (12825128970000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt5 : (1 : Int) * 12825128970000000000 < (1381962168734564472701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1369137039764564472700 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G036082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12825128970000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1381962168734564472701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1381962168734564472701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12825128970000000000 * (1381962168734564472701 : Int) = (12825128970000000000 : Int) * 1 * (1381962168734564472701 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G036082F04AtanMagnitude) = N3.frac (12825128970000000000) (1381962168734564472701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G036082F04AtanReduced = N3.frac (12825128970000000000) (1381962168734564472701) := rfl
  have hInt14 : (1381962168734564472701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1381962168734564472701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12825128970000000000 : Int) * 1381962168734564472701 = (12825128970000000000 : Int) * 1381962168734564472701 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G036082F04AtanMagnitude) = q11EdgeS000G036082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G036082F04AtanIndex_exact : atIdx q11EdgeS000G036082F04AtanReduced = q11EdgeS000G036082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G036082F04AtanReduced = N3.frac (12825128970000000000) (1381962168734564472701) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1381962168734564472701 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1381962168734564472700 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12825128970000000000 : Int) * 8 < (1 : Int) * 1381962168734564472701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1279361136974564472700 rfl
  have hBridge13 : q11EdgeS000G036082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G036082F04AtanIndex]
theorem q11EdgeS000G036082F04AtanRatio_exact : (q11EdgeS000G036082F04AtanReduced - (q11EdgeS000G036082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G036082F04AtanReduced * ((q11EdgeS000G036082F04AtanIndex : Rat) / 4)) = q11EdgeS000G036082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G036082F04AtanReduced = N3.frac (12825128970000000000) (1381962168734564472701) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G036082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G036082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G036082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G036082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1381962168734564472701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1381962168734564472701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12825128970000000000 : Int) * 1 - (0 : Int) * 1381962168734564472701) * (1381962168734564472701 : Int) = (12825128970000000000 : Int) * 1381962168734564472701 * 1 := rfl
  have hBridge16 : (q11EdgeS000G036082F04AtanReduced - ((q11EdgeS000G036082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (12825128970000000000) (1381962168734564472701) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1381962168734564472701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12825128970000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1381962168734564472701 * 1 := rfl
  have hBridge22 : (q11EdgeS000G036082F04AtanReduced * ((q11EdgeS000G036082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G036082F04AtanReduced * ((q11EdgeS000G036082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1381962168734564472701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1381962168734564472701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12825128970000000000 : Int) * 1 * (1381962168734564472701 : Int) = (12825128970000000000 : Int) * 1381962168734564472701 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082F04AtanReduced - ((q11EdgeS000G036082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082F04AtanReduced * ((q11EdgeS000G036082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12825128970000000000) (1381962168734564472701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G036082F04AtanRatio = N3.frac (12825128970000000000) (1381962168734564472701) := rfl
  have hInt35 : (1381962168734564472701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1381962168734564472701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12825128970000000000 : Int) * 1381962168734564472701 = (12825128970000000000 : Int) * 1381962168734564472701 := rfl
  have hBridge38 : ((q11EdgeS000G036082F04AtanReduced - ((q11EdgeS000G036082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082F04AtanReduced * ((q11EdgeS000G036082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G036082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G036082F04AtanDown_exact : rdn q11EdgeS000G036082F04AtanRatio = q11EdgeS000G036082F04AtanDown := by
  have hBridge1 : q11EdgeS000G036082F04AtanRatio = N3.frac (12825128970000000000) (1381962168734564472701) := rfl
  have hInt2 : 0 < (1381962168734564472701 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (10203881661 : Int) * 1381962168734564472701 ≤ (12825128970000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 495424270904130963639 rfl
  have hInt4 : (12825128970000000000 : Int) * 1099511627776 < ((10203881661 : Int)+1) * 1381962168734564472701 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 886537897830433509061 rfl
  have hBridge5 : (rdn q11EdgeS000G036082F04AtanRatio) = N3.frac (10203881661) 1099511627776 := root129_rdn_cert (10203881661 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082F04AtanDown = N3.frac (10203881661) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10203881661 : Int) * 1099511627776 = (10203881661 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G036082F04AtanRatio) = q11EdgeS000G036082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G036082F04AtanUp_exact : rup q11EdgeS000G036082F04AtanRatio = q11EdgeS000G036082F04AtanUp := by
  have hBridge1 : q11EdgeS000G036082F04AtanRatio = N3.frac (12825128970000000000) (1381962168734564472701) := rfl
  have hInt2 : 0 < (1381962168734564472701 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((10203881662 : Int)-1) * 1381962168734564472701 < (12825128970000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495424270904130963638 rfl
  have hInt4 : (12825128970000000000 : Int) * 1099511627776 ≤ (10203881662 : Int) * 1381962168734564472701 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 886537897830433509062 rfl
  have hBridge5 : (rup q11EdgeS000G036082F04AtanRatio) = N3.frac (10203881662) 1099511627776 := root129_rup_cert (10203881662 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082F04AtanUp = N3.frac (5101940831) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10203881662 : Int) * 549755813888 = (5101940831 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G036082F04AtanRatio) = q11EdgeS000G036082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G036082F04AtanH0 : Rat := ((994137663556091599296406378684164464579782954812073923353359763278434610827322756414834348735229259151956955711023017232997 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G036082F04AtanH1 : Rat := ((822312516058851994100991140736988569515446797984185336793338736019296943532009272090642676152480009 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G036082F04AtanH2 : Rat := ((136038855177483442291390803748442150881229024205387427487443605501756837077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G036082F04AtanH3 : Rat := ((16075441178297054021326916194000248760348575066935 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G036082F04AtanH4 : Rat := ((13297246942952355692697647 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G036082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082F04AtanP1 : Rat := ((104119200951692118921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G036082F04AtanP2 : Rat := ((10840808006818845042436655616342806204241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G036082F04AtanP3 : Rat := ((1128736267340684233567639888479616856178650000429382386543961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G036082F04AtanP4 : Rat := ((117523118240707579820111919110551004216082798099594880410924467428578122206386081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G036082F04AtanP5 : Rat := ((12236413164573706065508419285603334427863206922139581942263210539045912825218114997634053104691138601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G036082F04AtanP6 : Rat := ((1274045561210180589161853626447128281042713225723760178228185076314612726840393341398136888109758499174187540437785569521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G036082F04AtanH6_exact : hsum (-q11EdgeS000G036082F04AtanDown ^ 2) 6 0 = q11EdgeS000G036082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G036082F04AtanDown = N3.frac (10203881661) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10203881661 : Int) * (10203881661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (104119200951692118921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanDown) = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F04AtanDown ^ 2) = (q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanDown) := pow_two q11EdgeS000G036082F04AtanDown
  have hBridge8 : (q11EdgeS000G036082F04AtanDown ^ 2) = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F04AtanDown ^ 2)) = N3.frac (-104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G036082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G036082F04AtanH5_exact : hsum (-q11EdgeS000G036082F04AtanDown ^ 2) 5 1 = q11EdgeS000G036082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G036082F04AtanDown = N3.frac (10203881661) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10203881661 : Int) * (10203881661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (104119200951692118921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanDown) = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F04AtanDown ^ 2) = (q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanDown) := pow_two q11EdgeS000G036082F04AtanDown
  have hBridge8 : (q11EdgeS000G036082F04AtanDown ^ 2) = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F04AtanDown ^ 2)) = N3.frac (-104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-104119200951692118921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F04AtanDown ^ 2)) * q11EdgeS000G036082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082F04AtanDown ^ 2)) * q11EdgeS000G036082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082F04AtanDown ^ 2)) * q11EdgeS000G036082F04AtanH6)) = q11EdgeS000G036082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F04AtanDown ^ 2) 5 0 q11EdgeS000G036082F04AtanH6 q11EdgeS000G036082F04AtanH5 q11EdgeS000G036082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0bd818a1ac25681c : q11EdgeS000G036082F04AtanH4 = N3.frac (13297246942952355692697647) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G036082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F04AtanH4_exact : hsum (-q11EdgeS000G036082F04AtanDown ^ 2) 4 2 = q11EdgeS000G036082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G036082F04AtanDown = N3.frac (10203881661) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10203881661 : Int) * (10203881661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (104119200951692118921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanDown) = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F04AtanDown ^ 2) = (q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanDown) := pow_two q11EdgeS000G036082F04AtanDown
  have hBridge8 : (q11EdgeS000G036082F04AtanDown ^ 2) = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F04AtanDown ^ 2)) = N3.frac (-104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F04AtanH4 = N3.frac (13297246942952355692697647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0bd818a1ac25681c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-104119200951692118921 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-104119200951692118921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F04AtanDown ^ 2)) * q11EdgeS000G036082F04AtanH5) = N3.frac (-104119200951692118921) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-104119200951692118921 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297246942952355692697647 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082F04AtanDown ^ 2)) * q11EdgeS000G036082F04AtanH5)) = N3.frac (13297246942952355692697647) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297246942952355692697647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297246942952355692697647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082F04AtanDown ^ 2)) * q11EdgeS000G036082F04AtanH5)) = q11EdgeS000G036082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F04AtanDown ^ 2) 4 1 q11EdgeS000G036082F04AtanH5 q11EdgeS000G036082F04AtanH4 q11EdgeS000G036082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b329a654446e821f : q11EdgeS000G036082F04AtanH3 = N3.frac (16075441178297054021326916194000248760348575066935) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G036082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F04AtanH3_exact : hsum (-q11EdgeS000G036082F04AtanDown ^ 2) 3 3 = q11EdgeS000G036082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G036082F04AtanDown = N3.frac (10203881661) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10203881661 : Int) * (10203881661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (104119200951692118921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanDown) = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F04AtanDown ^ 2) = (q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanDown) := pow_two q11EdgeS000G036082F04AtanDown
  have hBridge8 : (q11EdgeS000G036082F04AtanDown ^ 2) = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F04AtanDown ^ 2)) = N3.frac (-104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F04AtanH3 = N3.frac (16075441178297054021326916194000248760348575066935) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b329a654446e821f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F04AtanH4 = N3.frac (13297246942952355692697647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0bd818a1ac25681c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-104119200951692118921 : Int) * (13297246942952355692697647 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-153833191839725559088137982694922266668986543 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F04AtanDown ^ 2)) * q11EdgeS000G036082F04AtanH4) = N3.frac (-153833191839725559088137982694922266668986543) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-153833191839725559088137982694922266668986543 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16075441178297054021326916194000248760348575066935 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082F04AtanDown ^ 2)) * q11EdgeS000G036082F04AtanH4)) = N3.frac (16075441178297054021326916194000248760348575066935) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16075441178297054021326916194000248760348575066935 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16075441178297054021326916194000248760348575066935 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082F04AtanDown ^ 2)) * q11EdgeS000G036082F04AtanH4)) = q11EdgeS000G036082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F04AtanDown ^ 2) 3 2 q11EdgeS000G036082F04AtanH4 q11EdgeS000G036082F04AtanH3 q11EdgeS000G036082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f5a126c01046216c : q11EdgeS000G036082F04AtanH2 = N3.frac (136038855177483442291390803748442150881229024205387427487443605501756837077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G036082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F04AtanH2_exact : hsum (-q11EdgeS000G036082F04AtanDown ^ 2) 2 4 = q11EdgeS000G036082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G036082F04AtanDown = N3.frac (10203881661) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10203881661 : Int) * (10203881661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (104119200951692118921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanDown) = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F04AtanDown ^ 2) = (q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanDown) := pow_two q11EdgeS000G036082F04AtanDown
  have hBridge8 : (q11EdgeS000G036082F04AtanDown ^ 2) = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F04AtanDown ^ 2)) = N3.frac (-104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F04AtanH2 = N3.frac (136038855177483442291390803748442150881229024205387427487443605501756837077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f5a126c01046216c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F04AtanH3 = N3.frac (16075441178297054021326916194000248760348575066935) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b329a654446e821f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-104119200951692118921 : Int) * (16075441178297054021326916194000248760348575066935 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-1673762090430217304620761752514967497447170807046457584014399554977135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F04AtanDown ^ 2)) * q11EdgeS000G036082F04AtanH3) = N3.frac (-1673762090430217304620761752514967497447170807046457584014399554977135) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-1673762090430217304620761752514967497447170807046457584014399554977135 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136038855177483442291390803748442150881229024205387427487443605501756837077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082F04AtanDown ^ 2)) * q11EdgeS000G036082F04AtanH3)) = N3.frac (136038855177483442291390803748442150881229024205387427487443605501756837077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136038855177483442291390803748442150881229024205387427487443605501756837077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136038855177483442291390803748442150881229024205387427487443605501756837077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082F04AtanDown ^ 2)) * q11EdgeS000G036082F04AtanH3)) = q11EdgeS000G036082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F04AtanDown ^ 2) 2 3 q11EdgeS000G036082F04AtanH3 q11EdgeS000G036082F04AtanH2 q11EdgeS000G036082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fae5854ba9753fbb : q11EdgeS000G036082F04AtanH1 = N3.frac (822312516058851994100991140736988569515446797984185336793338736019296943532009272090642676152480009) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G036082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F04AtanH1_exact : hsum (-q11EdgeS000G036082F04AtanDown ^ 2) 1 5 = q11EdgeS000G036082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G036082F04AtanDown = N3.frac (10203881661) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10203881661 : Int) * (10203881661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (104119200951692118921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanDown) = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F04AtanDown ^ 2) = (q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanDown) := pow_two q11EdgeS000G036082F04AtanDown
  have hBridge8 : (q11EdgeS000G036082F04AtanDown ^ 2) = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F04AtanDown ^ 2)) = N3.frac (-104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F04AtanH1 = N3.frac (822312516058851994100991140736988569515446797984185336793338736019296943532009272090642676152480009) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fae5854ba9753fbb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F04AtanH2 = N3.frac (136038855177483442291390803748442150881229024205387427487443605501756837077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f5a126c01046216c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-104119200951692118921 : Int) * (136038855177483442291390803748442150881229024205387427487443605501756837077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-14164256899462540364072046096331535531481041041993212090760997419216964512446556065909106033917 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F04AtanDown ^ 2)) * q11EdgeS000G036082F04AtanH2) = N3.frac (-14164256899462540364072046096331535531481041041993212090760997419216964512446556065909106033917) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-14164256899462540364072046096331535531481041041993212090760997419216964512446556065909106033917 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822312516058851994100991140736988569515446797984185336793338736019296943532009272090642676152480009 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082F04AtanDown ^ 2)) * q11EdgeS000G036082F04AtanH2)) = N3.frac (822312516058851994100991140736988569515446797984185336793338736019296943532009272090642676152480009) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822312516058851994100991140736988569515446797984185336793338736019296943532009272090642676152480009 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822312516058851994100991140736988569515446797984185336793338736019296943532009272090642676152480009 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082F04AtanDown ^ 2)) * q11EdgeS000G036082F04AtanH2)) = q11EdgeS000G036082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F04AtanDown ^ 2) 1 4 q11EdgeS000G036082F04AtanH2 q11EdgeS000G036082F04AtanH1 q11EdgeS000G036082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_58988de3cca502f6 : q11EdgeS000G036082F04AtanH0 = N3.frac (994137663556091599296406378684164464579782954812073923353359763278434610827322756414834348735229259151956955711023017232997) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G036082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F04AtanH0_exact : hsum (-q11EdgeS000G036082F04AtanDown ^ 2) 0 6 = q11EdgeS000G036082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G036082F04AtanDown = N3.frac (10203881661) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10203881661 : Int) * (10203881661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (104119200951692118921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanDown) = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F04AtanDown ^ 2) = (q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanDown) := pow_two q11EdgeS000G036082F04AtanDown
  have hBridge8 : (q11EdgeS000G036082F04AtanDown ^ 2) = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F04AtanDown ^ 2)) = N3.frac (-104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F04AtanH0 = N3.frac (994137663556091599296406378684164464579782954812073923353359763278434610827322756414834348735229259151956955711023017232997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_58988de3cca502f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F04AtanH1 = N3.frac (822312516058851994100991140736988569515446797984185336793338736019296943532009272090642676152480009) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fae5854ba9753fbb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-104119200951692118921 : Int) * (822312516058851994100991140736988569515446797984185336793338736019296943532009272090642676152480009 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-28539507368207721122502536995107037153775427177129086444088989714723649161103517579112277623805950865765498484767716763 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F04AtanDown ^ 2)) * q11EdgeS000G036082F04AtanH1) = N3.frac (-28539507368207721122502536995107037153775427177129086444088989714723649161103517579112277623805950865765498484767716763) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-28539507368207721122502536995107037153775427177129086444088989714723649161103517579112277623805950865765498484767716763 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994137663556091599296406378684164464579782954812073923353359763278434610827322756414834348735229259151956955711023017232997 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082F04AtanDown ^ 2)) * q11EdgeS000G036082F04AtanH1)) = N3.frac (994137663556091599296406378684164464579782954812073923353359763278434610827322756414834348735229259151956955711023017232997) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994137663556091599296406378684164464579782954812073923353359763278434610827322756414834348735229259151956955711023017232997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994137663556091599296406378684164464579782954812073923353359763278434610827322756414834348735229259151956955711023017232997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082F04AtanDown ^ 2)) * q11EdgeS000G036082F04AtanH1)) = q11EdgeS000G036082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F04AtanDown ^ 2) 0 5 q11EdgeS000G036082F04AtanH1 q11EdgeS000G036082F04AtanH0 q11EdgeS000G036082F04AtanH1_exact hBridge33
theorem q11EdgeS000G036082F04AtanP0_exact : (q11EdgeS000G036082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G036082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G036082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dcb2e2ba94e807e3 : q11EdgeS000G036082F04AtanP1 = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G036082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F04AtanP1_exact : (q11EdgeS000G036082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G036082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G036082F04AtanP1 = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dcb2e2ba94e807e3
  have hBridge2 : q11EdgeS000G036082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082F04AtanDown = N3.frac (10203881661) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10203881661 : Int) * (10203881661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (104119200951692118921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanDown) = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F04AtanDown ^ 2) = (q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanDown) := pow_two q11EdgeS000G036082F04AtanDown
  have hBridge10 : (q11EdgeS000G036082F04AtanDown ^ 2) = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (104119200951692118921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (104119200951692118921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F04AtanP0 * (q11EdgeS000G036082F04AtanDown ^ 2)) = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104119200951692118921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (104119200951692118921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F04AtanP0 * (q11EdgeS000G036082F04AtanDown ^ 2)) = q11EdgeS000G036082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F04AtanDown ^ 2) 0 q11EdgeS000G036082F04AtanP0 q11EdgeS000G036082F04AtanP1 q11EdgeS000G036082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_39e2a502c7789d36 : q11EdgeS000G036082F04AtanP2 = N3.frac (10840808006818845042436655616342806204241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G036082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F04AtanP2_exact : (q11EdgeS000G036082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G036082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G036082F04AtanP2 = N3.frac (10840808006818845042436655616342806204241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_39e2a502c7789d36
  have hBridge2 : q11EdgeS000G036082F04AtanP1 = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dcb2e2ba94e807e3
  have hBridge3 : q11EdgeS000G036082F04AtanDown = N3.frac (10203881661) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10203881661 : Int) * (10203881661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (104119200951692118921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanDown) = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F04AtanDown ^ 2) = (q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanDown) := pow_two q11EdgeS000G036082F04AtanDown
  have hBridge10 : (q11EdgeS000G036082F04AtanDown ^ 2) = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (104119200951692118921 : Int) * (104119200951692118921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (10840808006818845042436655616342806204241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F04AtanP1 * (q11EdgeS000G036082F04AtanDown ^ 2)) = N3.frac (10840808006818845042436655616342806204241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10840808006818845042436655616342806204241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (10840808006818845042436655616342806204241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F04AtanP1 * (q11EdgeS000G036082F04AtanDown ^ 2)) = q11EdgeS000G036082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F04AtanDown ^ 2) 1 q11EdgeS000G036082F04AtanP1 q11EdgeS000G036082F04AtanP2 q11EdgeS000G036082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cb2834f60ea66f5a : q11EdgeS000G036082F04AtanP3 = N3.frac (1128736267340684233567639888479616856178650000429382386543961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G036082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F04AtanP3_exact : (q11EdgeS000G036082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G036082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G036082F04AtanP3 = N3.frac (1128736267340684233567639888479616856178650000429382386543961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cb2834f60ea66f5a
  have hBridge2 : q11EdgeS000G036082F04AtanP2 = N3.frac (10840808006818845042436655616342806204241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_39e2a502c7789d36
  have hBridge3 : q11EdgeS000G036082F04AtanDown = N3.frac (10203881661) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10203881661 : Int) * (10203881661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (104119200951692118921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanDown) = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F04AtanDown ^ 2) = (q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanDown) := pow_two q11EdgeS000G036082F04AtanDown
  have hBridge10 : (q11EdgeS000G036082F04AtanDown ^ 2) = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10840808006818845042436655616342806204241 : Int) * (104119200951692118921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1128736267340684233567639888479616856178650000429382386543961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F04AtanP2 * (q11EdgeS000G036082F04AtanDown ^ 2)) = N3.frac (1128736267340684233567639888479616856178650000429382386543961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1128736267340684233567639888479616856178650000429382386543961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1128736267340684233567639888479616856178650000429382386543961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F04AtanP2 * (q11EdgeS000G036082F04AtanDown ^ 2)) = q11EdgeS000G036082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F04AtanDown ^ 2) 2 q11EdgeS000G036082F04AtanP2 q11EdgeS000G036082F04AtanP3 q11EdgeS000G036082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_079a6f8f23b69295 : q11EdgeS000G036082F04AtanP4 = N3.frac (117523118240707579820111919110551004216082798099594880410924467428578122206386081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G036082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F04AtanP4_exact : (q11EdgeS000G036082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G036082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G036082F04AtanP4 = N3.frac (117523118240707579820111919110551004216082798099594880410924467428578122206386081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_079a6f8f23b69295
  have hBridge2 : q11EdgeS000G036082F04AtanP3 = N3.frac (1128736267340684233567639888479616856178650000429382386543961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cb2834f60ea66f5a
  have hBridge3 : q11EdgeS000G036082F04AtanDown = N3.frac (10203881661) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10203881661 : Int) * (10203881661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (104119200951692118921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanDown) = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F04AtanDown ^ 2) = (q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanDown) := pow_two q11EdgeS000G036082F04AtanDown
  have hBridge10 : (q11EdgeS000G036082F04AtanDown ^ 2) = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1128736267340684233567639888479616856178650000429382386543961 : Int) * (104119200951692118921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (117523118240707579820111919110551004216082798099594880410924467428578122206386081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F04AtanP3 * (q11EdgeS000G036082F04AtanDown ^ 2)) = N3.frac (117523118240707579820111919110551004216082798099594880410924467428578122206386081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (117523118240707579820111919110551004216082798099594880410924467428578122206386081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (117523118240707579820111919110551004216082798099594880410924467428578122206386081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F04AtanP3 * (q11EdgeS000G036082F04AtanDown ^ 2)) = q11EdgeS000G036082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F04AtanDown ^ 2) 3 q11EdgeS000G036082F04AtanP3 q11EdgeS000G036082F04AtanP4 q11EdgeS000G036082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0645d2fa78b9b956 : q11EdgeS000G036082F04AtanP5 = N3.frac (12236413164573706065508419285603334427863206922139581942263210539045912825218114997634053104691138601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G036082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F04AtanP5_exact : (q11EdgeS000G036082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G036082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G036082F04AtanP5 = N3.frac (12236413164573706065508419285603334427863206922139581942263210539045912825218114997634053104691138601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0645d2fa78b9b956
  have hBridge2 : q11EdgeS000G036082F04AtanP4 = N3.frac (117523118240707579820111919110551004216082798099594880410924467428578122206386081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_079a6f8f23b69295
  have hBridge3 : q11EdgeS000G036082F04AtanDown = N3.frac (10203881661) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10203881661 : Int) * (10203881661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (104119200951692118921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanDown) = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F04AtanDown ^ 2) = (q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanDown) := pow_two q11EdgeS000G036082F04AtanDown
  have hBridge10 : (q11EdgeS000G036082F04AtanDown ^ 2) = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (117523118240707579820111919110551004216082798099594880410924467428578122206386081 : Int) * (104119200951692118921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (12236413164573706065508419285603334427863206922139581942263210539045912825218114997634053104691138601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F04AtanP4 * (q11EdgeS000G036082F04AtanDown ^ 2)) = N3.frac (12236413164573706065508419285603334427863206922139581942263210539045912825218114997634053104691138601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12236413164573706065508419285603334427863206922139581942263210539045912825218114997634053104691138601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (12236413164573706065508419285603334427863206922139581942263210539045912825218114997634053104691138601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F04AtanP4 * (q11EdgeS000G036082F04AtanDown ^ 2)) = q11EdgeS000G036082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F04AtanDown ^ 2) 4 q11EdgeS000G036082F04AtanP4 q11EdgeS000G036082F04AtanP5 q11EdgeS000G036082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9274590fe5606410 : q11EdgeS000G036082F04AtanP6 = N3.frac (1274045561210180589161853626447128281042713225723760178228185076314612726840393341398136888109758499174187540437785569521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G036082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F04AtanP6_exact : (q11EdgeS000G036082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G036082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G036082F04AtanP6 = N3.frac (1274045561210180589161853626447128281042713225723760178228185076314612726840393341398136888109758499174187540437785569521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9274590fe5606410
  have hBridge2 : q11EdgeS000G036082F04AtanP5 = N3.frac (12236413164573706065508419285603334427863206922139581942263210539045912825218114997634053104691138601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0645d2fa78b9b956
  have hBridge3 : q11EdgeS000G036082F04AtanDown = N3.frac (10203881661) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10203881661 : Int) * (10203881661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (104119200951692118921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanDown) = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F04AtanDown ^ 2) = (q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanDown) := pow_two q11EdgeS000G036082F04AtanDown
  have hBridge10 : (q11EdgeS000G036082F04AtanDown ^ 2) = N3.frac (104119200951692118921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12236413164573706065508419285603334427863206922139581942263210539045912825218114997634053104691138601 : Int) * (104119200951692118921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1274045561210180589161853626447128281042713225723760178228185076314612726840393341398136888109758499174187540437785569521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F04AtanP5 * (q11EdgeS000G036082F04AtanDown ^ 2)) = N3.frac (1274045561210180589161853626447128281042713225723760178228185076314612726840393341398136888109758499174187540437785569521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1274045561210180589161853626447128281042713225723760178228185076314612726840393341398136888109758499174187540437785569521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1274045561210180589161853626447128281042713225723760178228185076314612726840393341398136888109758499174187540437785569521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F04AtanP5 * (q11EdgeS000G036082F04AtanDown ^ 2)) = q11EdgeS000G036082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F04AtanDown ^ 2) 5 q11EdgeS000G036082F04AtanP5 q11EdgeS000G036082F04AtanP6 q11EdgeS000G036082F04AtanP5_exact hBridge19
def q11EdgeS000G036082F04AtanSeries : QI := ⟨((159424456952257420351281139886796667706582032776015887184286447620303562103130474673993269337449250261141187987001798405932219126692729206397099843714537112211 : Rat) / (5005 * 2 ^ 520)), ((159424456967881771845612691015023367571178133926334077234376205075924132752574509856981459876984329994370874848256773152290612018313880429490322611717309316461 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G036082F04AtanShifted : QI := ⟨((159424456952257420351281139886796667706582032776015887184286447620303562103130474673993269337449250261141187987001798405932219126692729206397099843714537112211 : Rat) / (5005 * 2 ^ 520)), ((159424456967881771845612691015023367571178133926334077234376205075924132752574509856981459876984329994370874848256773152290612018313880429490322611717309316461 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G036082F04AtanPositive : QI := ⟨((511656397098776508631860608631114260812530022128799929149475111567279698808226281509705401024841121726090322115878925545739893574469281287448839705905968672124734310426812423 : Rat) / (95462799072265625 * 2 ^ 520)), ((511656397099074519488111892884246336197114585096077916108573423309083128976082350296632572724780816151394987001686562280998221306324808315709694649045030155697786383504826361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G036082F04AtanValue : QI := ⟨((1716905237439 : Rat) / 1099511627776), ((1716905237441 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_dee3923c03f07796 : q11EdgeS000G036082F04AtanSeries.lo = N3.frac (159424456952257420351281139886796667706582032776015887184286447620303562103130474673993269337449250261141187987001798405932219126692729206397099843714537112211) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bee1fcd6ae355d23 : q11EdgeS000G036082F04AtanSeries.hi = N3.frac (159424456967881771845612691015023367571178133926334077234376205075924132752574509856981459876984329994370874848256773152290612018313880429490322611717309316461) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F04AtanSeries_exact : atser q11EdgeS000G036082F04AtanRatio = q11EdgeS000G036082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G036082F04AtanRatio q11EdgeS000G036082F04AtanDown q11EdgeS000G036082F04AtanUp q11EdgeS000G036082F04AtanH0 q11EdgeS000G036082F04AtanP6 q11EdgeS000G036082F04AtanSeries
    q11EdgeS000G036082F04AtanDown_exact q11EdgeS000G036082F04AtanUp_exact q11EdgeS000G036082F04AtanH0_exact q11EdgeS000G036082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F04AtanDown = N3.frac (10203881661) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G036082F04AtanUp = N3.frac (5101940831) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G036082F04AtanH0 = N3.frac (994137663556091599296406378684164464579782954812073923353359763278434610827322756414834348735229259151956955711023017232997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_58988de3cca502f6
  have hBridge7 : q11EdgeS000G036082F04AtanP6 = N3.frac (1274045561210180589161853626447128281042713225723760178228185076314612726840393341398136888109758499174187540437785569521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9274590fe5606410
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (10203881661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10203881661 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G036082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (10203881661 : Int) * (994137663556091599296406378684164464579782954812073923353359763278434610827322756414834348735229259151956955711023017232997 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (10144063073669391114896761550658767091233531363967312807881667311252120162208590711909298319412284382091269992641096981092665052368017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanH0) = N3.frac (10144063073669391114896761550658767091233531363967312807881667311252120162208590711909298319412284382091269992641096981092665052368017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10203881661 : Int) * (1274045561210180589161853626447128281042713225723760178228185076314612726840393341398136888109758499174187540437785569521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (13000210137311014680246813579670196853046195441644829934584669173520562269723892090318961092150773704862375888447816084285772454381 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanP6) = N3.frac (13000210137311014680246813579670196853046195441644829934584669173520562269723892090318961092150773704862375888447816084285772454381) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (13000210137311014680246813579670196853046195441644829934584669173520562269723892090318961092150773704862375888447816084285772454381 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (13000210137311014680246813579670196853046195441644829934584669173520562269723892090318961092150773704862375888447816084285772454381 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanP6) / (13 : Rat)) = N3.frac (13000210137311014680246813579670196853046195441644829934584669173520562269723892090318961092150773704862375888447816084285772454381) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((10144063073669391114896761550658767091233531363967312807881667311252120162208590711909298319412284382091269992641096981092665052368017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (13000210137311014680246813579670196853046195441644829934584669173520562269723892090318961092150773704862375888447816084285772454381 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (159424456952257420351281139886796667706582032776015887184286447620303562103130474673993269337449250261141187987001798405932219126692729206397099843714537112211 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanH0) - ((q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanP6) / (13 : Rat))) = N3.frac (159424456952257420351281139886796667706582032776015887184286447620303562103130474673993269337449250261141187987001798405932219126692729206397099843714537112211) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((10144063073669391114896761550658767091233531363967312807881667311252120162208590711909298319412284382091269992641096981092665052368017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (13000210137311014680246813579670196853046195441644829934584669173520562269723892090318961092150773704862375888447816084285772454381 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (159424456952257420351281149896958473436063336566062343530338024465874052169649524304188532948282197948538097532601839362027971870722163311215484743759326985581 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanH0) + ((q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanP6) / (13 : Rat))) = N3.frac (159424456952257420351281149896958473436063336566062343530338024465874052169649524304188532948282197948538097532601839362027971870722163311215484743759326985581) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5101940831 : Int) * 1099511627776 - (10203881661 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G036082F04AtanUp - q11EdgeS000G036082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((159424456952257420351281149896958473436063336566062343530338024465874052169649524304188532948282197948538097532601839362027971870722163311215484743759326985581 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (159424456967881771845612691015023367571178133926334077234376205075924132752574509856981459876984329994370874848256773152290612018313880429490322611717309316461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanH0) + ((q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G036082F04AtanUp - q11EdgeS000G036082F04AtanDown)) = N3.frac (159424456967881771845612691015023367571178133926334077234376205075924132752574509856981459876984329994370874848256773152290612018313880429490322611717309316461) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G036082F04AtanSeries.lo = N3.frac (159424456952257420351281139886796667706582032776015887184286447620303562103130474673993269337449250261141187987001798405932219126692729206397099843714537112211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dee3923c03f07796
  have hBridge52 : q11EdgeS000G036082F04AtanSeries.hi = N3.frac (159424456967881771845612691015023367571178133926334077234376205075924132752574509856981459876984329994370874848256773152290612018313880429490322611717309316461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bee1fcd6ae355d23
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (159424456952257420351281139886796667706582032776015887184286447620303562103130474673993269337449250261141187987001798405932219126692729206397099843714537112211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (159424456952257420351281139886796667706582032776015887184286447620303562103130474673993269337449250261141187987001798405932219126692729206397099843714537112211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanH0) - ((q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanP6) / (13 : Rat))) = q11EdgeS000G036082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (159424456967881771845612691015023367571178133926334077234376205075924132752574509856981459876984329994370874848256773152290612018313880429490322611717309316461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (159424456967881771845612691015023367571178133926334077234376205075924132752574509856981459876984329994370874848256773152290612018313880429490322611717309316461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanH0) + ((q11EdgeS000G036082F04AtanDown * q11EdgeS000G036082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G036082F04AtanUp - q11EdgeS000G036082F04AtanDown)) = q11EdgeS000G036082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8f1b7358bb9facc9 : q11EdgeS000G036082F04AtanShifted.lo = N3.frac (159424456952257420351281139886796667706582032776015887184286447620303562103130474673993269337449250261141187987001798405932219126692729206397099843714537112211) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c3423786d8d104cb : q11EdgeS000G036082F04AtanShifted.hi = N3.frac (159424456967881771845612691015023367571178133926334077234376205075924132752574509856981459876984329994370874848256773152290612018313880429490322611717309316461) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F04AtanShifted_exact : atanS q11EdgeS000G036082F04AtanReduced = q11EdgeS000G036082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G036082F04AtanReduced q11EdgeS000G036082F04AtanRatio q11EdgeS000G036082F04AtanIndex q11EdgeS000G036082F04AtanSeries q11EdgeS000G036082F04AtanShifted
    q11EdgeS000G036082F04AtanIndex_exact q11EdgeS000G036082F04AtanRatio_exact q11EdgeS000G036082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F04AtanSeries.lo = N3.frac (159424456952257420351281139886796667706582032776015887184286447620303562103130474673993269337449250261141187987001798405932219126692729206397099843714537112211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dee3923c03f07796
  have hBridge5 : q11EdgeS000G036082F04AtanSeries.hi = N3.frac (159424456967881771845612691015023367571178133926334077234376205075924132752574509856981459876984329994370874848256773152290612018313880429490322611717309316461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bee1fcd6ae355d23
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (159424456952257420351281139886796667706582032776015887184286447620303562103130474673993269337449250261141187987001798405932219126692729206397099843714537112211 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (159424456952257420351281139886796667706582032776015887184286447620303562103130474673993269337449250261141187987001798405932219126692729206397099843714537112211 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G036082F04AtanSeries.lo) = N3.frac (159424456952257420351281139886796667706582032776015887184286447620303562103130474673993269337449250261141187987001798405932219126692729206397099843714537112211) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (159424456967881771845612691015023367571178133926334077234376205075924132752574509856981459876984329994370874848256773152290612018313880429490322611717309316461 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (159424456967881771845612691015023367571178133926334077234376205075924132752574509856981459876984329994370874848256773152290612018313880429490322611717309316461 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G036082F04AtanSeries.hi) = N3.frac (159424456967881771845612691015023367571178133926334077234376205075924132752574509856981459876984329994370874848256773152290612018313880429490322611717309316461) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G036082F04AtanShifted.lo = N3.frac (159424456952257420351281139886796667706582032776015887184286447620303562103130474673993269337449250261141187987001798405932219126692729206397099843714537112211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f1b7358bb9facc9
  have hBridge17 : q11EdgeS000G036082F04AtanShifted.hi = N3.frac (159424456967881771845612691015023367571178133926334077234376205075924132752574509856981459876984329994370874848256773152290612018313880429490322611717309316461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c3423786d8d104cb
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (159424456952257420351281139886796667706582032776015887184286447620303562103130474673993269337449250261141187987001798405932219126692729206397099843714537112211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (159424456952257420351281139886796667706582032776015887184286447620303562103130474673993269337449250261141187987001798405932219126692729206397099843714537112211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G036082F04AtanSeries.lo) = q11EdgeS000G036082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (159424456967881771845612691015023367571178133926334077234376205075924132752574509856981459876984329994370874848256773152290612018313880429490322611717309316461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (159424456967881771845612691015023367571178133926334077234376205075924132752574509856981459876984329994370874848256773152290612018313880429490322611717309316461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G036082F04AtanSeries.hi) = q11EdgeS000G036082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G036082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8e017dc6de869bac : q11EdgeS000G036082F04AtanPositive.lo = N3.frac (511656397098776508631860608631114260812530022128799929149475111567279698808226281509705401024841121726090322115878925545739893574469281287448839705905968672124734310426812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0123a16001b6163c : q11EdgeS000G036082F04AtanPositive.hi = N3.frac (511656397099074519488111892884246336197114585096077916108573423309083128976082350296632572724780816151394987001686562280998221306324808315709694649045030155697786383504826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F04AtanPositive_exact : atanP q11EdgeS000G036082F04AtanMagnitude = q11EdgeS000G036082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G036082F04AtanMagnitude q11EdgeS000G036082F04AtanReduced q11EdgeS000G036082F04AtanShifted q11EdgeS000G036082F04AtanPositive
    q11EdgeS000G036082F04AtanReduced_exact q11EdgeS000G036082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F04AtanMagnitude = N3.frac (1381962168734564472701) (12825128970000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt7 : (1 : Int) * 12825128970000000000 < (1381962168734564472701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1369137039764564472700 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G036082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G036082F04AtanShifted.lo = N3.frac (159424456952257420351281139886796667706582032776015887184286447620303562103130474673993269337449250261141187987001798405932219126692729206397099843714537112211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f1b7358bb9facc9
  have hBridge24 : q11EdgeS000G036082F04AtanShifted.hi = N3.frac (159424456967881771845612691015023367571178133926334077234376205075924132752574509856981459876984329994370874848256773152290612018313880429490322611717309316461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c3423786d8d104cb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (159424456967881771845612691015023367571178133926334077234376205075924132752574509856981459876984329994370874848256773152290612018313880429490322611717309316461 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (511656397098776508631860608631114260812530022128799929149475111567279698808226281509705401024841121726090322115878925545739893574469281287448839705905968672124734310426812423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082F04AtanShifted.hi) = N3.frac (511656397098776508631860608631114260812530022128799929149475111567279698808226281509705401024841121726090322115878925545739893574469281287448839705905968672124734310426812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (159424456952257420351281139886796667706582032776015887184286447620303562103130474673993269337449250261141187987001798405932219126692729206397099843714537112211 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (511656397099074519488111892884246336197114585096077916108573423309083128976082350296632572724780816151394987001686562280998221306324808315709694649045030155697786383504826361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082F04AtanShifted.lo) = N3.frac (511656397099074519488111892884246336197114585096077916108573423309083128976082350296632572724780816151394987001686562280998221306324808315709694649045030155697786383504826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G036082F04AtanPositive.lo = N3.frac (511656397098776508631860608631114260812530022128799929149475111567279698808226281509705401024841121726090322115878925545739893574469281287448839705905968672124734310426812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e017dc6de869bac
  have hBridge46 : q11EdgeS000G036082F04AtanPositive.hi = N3.frac (511656397099074519488111892884246336197114585096077916108573423309083128976082350296632572724780816151394987001686562280998221306324808315709694649045030155697786383504826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0123a16001b6163c
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (511656397098776508631860608631114260812530022128799929149475111567279698808226281509705401024841121726090322115878925545739893574469281287448839705905968672124734310426812423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (511656397098776508631860608631114260812530022128799929149475111567279698808226281509705401024841121726090322115878925545739893574469281287448839705905968672124734310426812423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082F04AtanShifted.hi) = q11EdgeS000G036082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (511656397099074519488111892884246336197114585096077916108573423309083128976082350296632572724780816151394987001686562280998221306324808315709694649045030155697786383504826361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (511656397099074519488111892884246336197114585096077916108573423309083128976082350296632572724780816151394987001686562280998221306324808315709694649045030155697786383504826361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082F04AtanShifted.lo) = q11EdgeS000G036082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G036082F04AtanValue_exact : atanI q11EdgeS000G036082F04AtanArgument = q11EdgeS000G036082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G036082F04AtanArgument q11EdgeS000G036082F04AtanMagnitude q11EdgeS000G036082F04AtanPositive q11EdgeS000G036082F04AtanValue
    q11EdgeS000G036082F04AtanMagnitude_exact q11EdgeS000G036082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F04AtanArgument = N3.frac (1381962168734564472701) (12825128970000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12825128970000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12825128969999999999 rfl
  have hInt7 : (0 : Int) * 12825128970000000000 ≤ (1381962168734564472701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1381962168734564472701 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G036082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082F04AtanPositive.lo = N3.frac (511656397098776508631860608631114260812530022128799929149475111567279698808226281509705401024841121726090322115878925545739893574469281287448839705905968672124734310426812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e017dc6de869bac
  have hBridge10 : q11EdgeS000G036082F04AtanPositive.hi = N3.frac (511656397099074519488111892884246336197114585096077916108573423309083128976082350296632572724780816151394987001686562280998221306324808315709694649045030155697786383504826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0123a16001b6163c
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1716905237439 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (511656397098776508631860608631114260812530022128799929149475111567279698808226281509705401024841121726090322115878925545739893574469281287448839705905968672124734310426812423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 139350504585976989127407523400518593299334655585052397261302492994452898823410496205170097614951634672877104120812520200023814025134332667175391739736651768901416527748661248 rfl
  have hInt13 : (511656397098776508631860608631114260812530022128799929149475111567279698808226281509705401024841121726090322115878925545739893574469281287448839705905968672124734310426812423 : Int) * 1099511627776 < ((1716905237439 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 188315895264426812060912765251924081837551213223858388165974972951970094196697426738645238626871371457926652960356242907998833355108795177462793871959885831098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G036082F04AtanPositive.lo) = N3.frac (1716905237439) 1099511627776 := root129_rdn_cert (1716905237439 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1716905237441 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (511656397099074519488111892884246336197114585096077916108573423309083128976082350296632572724780816151394987001686562280998221306324808315709694649045030155697786383504826361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 139350506387342282390811867169789963835836852066826688277808356727801009797822838225889219975893561862617174235222053404153738350347777694782621060392083647319828135344603135 rfl
  have hInt17 : (511656397099074519488111892884246336197114585096077916108573423309083128976082350296632572724780816151394987001686562280998221306324808315709694649045030155697786383504826361 : Int) * 1099511627776 ≤ (1716905237441 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 188315893463061518797508421482652711301049016742084097149469109218621983222285084717926116265929444268186582845946709703868909029895350149855564551304453952680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G036082F04AtanPositive.hi) = N3.frac (1716905237441) 1099511627776 := root129_rup_cert (1716905237441 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G036082F04AtanValue.lo = N3.frac (1716905237439) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G036082F04AtanValue.hi = N3.frac (1716905237441) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1716905237439 : Int) * 1099511627776 = (1716905237439 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G036082F04AtanPositive.lo) = q11EdgeS000G036082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1716905237441 : Int) * 1099511627776 = (1716905237441 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G036082F04AtanPositive.hi) = q11EdgeS000G036082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G036082F04 : EV := ⟨⟨((7186786038157 : Rat) / 1099511627776), ((7186786038383 : Rat) / 1099511627776)⟩, ⟨((531119502237 : Rat) / 274877906944), ((4248956017961 : Rat) / 2199023255552)⟩, ⟨((1716905237439 : Rat) / 1099511627776), ((1716905237441 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G036082F04AtU_exact : edge q11EdgeS000G036082F04U q11EdgeS000G036082Y = q11EdgeS000G036082F04 := by
  refine q11Edge082_exact q11EdgeS000G036082F04U q11EdgeS000G036082Y q11EdgeS000G036082F04LogArgument q11EdgeS000G036082F04AtanArgument q11EdgeS000G036082F04LogValue q11EdgeS000G036082F04AtanValue q11EdgeS000G036082F04
    q11EdgeS000G036082F04LogArgument_exact q11EdgeS000G036082F04AtanArgument_exact q11EdgeS000G036082F04LogValue_exact q11EdgeS000G036082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F04U = N3.frac (1381962168734564472701) (200156827609215245000) := rfl
  have hBridge5 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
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
  have hInt17 : 0 < (200156827609215245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200156827609215244999 rfl
  have hInt18 : (0 : Int) * 200156827609215245000 ≤ (1381962168734564472701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1381962168734564472701 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G036082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40031365521843049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40031365521843048 rfl
  have hInt22 : (0 : Int) * 40031365521843049 ≤ (2565025794000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2565025794000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G036082F04LogValue.lo = N3.frac (531119502237) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G036082F04LogValue.hi = N3.frac (4248956017961) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (531119502237 : Int) * (274877906944 : Int) = (531119502237 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F04LogValue.lo) = N3.frac (531119502237) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4248956017961 : Int) * (2199023255552 : Int) = (4248956017961 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F04LogValue.hi) = N3.frac (4248956017961) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G036082F04AtanValue.lo = N3.frac (1716905237439) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G036082F04AtanValue.hi = N3.frac (1716905237441) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((531119502237 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (256241595293 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F04LogValue.lo) - (1 : Rat)) = N3.frac (256241595293) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (55018689833772118111976161280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1381962168734564472701 : Int) * (256241595293 : Int) * (55018689833772118111976161280000 : Int) = (354116190751118847554465588596393 : Int) * 200156827609215245000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F04LogValue.lo) - (1 : Rat))) = N3.frac (354116190751118847554465588596393) (55018689833772118111976161280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2565025794000000 : Int) * (1716905237439 : Int) * (343866811461075738199851008 : Int) = (34405517342849449230984375 : Int) * 40031365521843049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G036082Y * q11EdgeS000G036082F04AtanValue.lo) = N3.frac (34405517342849449230984375) (343866811461075738199851008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (55018689833772118111976161280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (55018689833772118111976161280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((354116190751118847554465588596393 : Int) * 343866811461075738199851008 + (34405517342849449230984375 : Int) * 55018689833772118111976161280000) * (55018689833772118111976161280000 : Int) = (359621073525974759431423088596393 : Int) * 55018689833772118111976161280000 * 343866811461075738199851008 := rfl
  have hBridge57 : ((q11EdgeS000G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F04AtanValue.lo)) = N3.frac (359621073525974759431423088596393) (55018689833772118111976161280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4248956017961 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2049932762409 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F04LogValue.hi) - (1 : Rat)) = N3.frac (2049932762409) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1381962168734564472701 : Int) * (2049932762409 : Int) * (440149518670176944895809290240000 : Int) = (2832929526098778321403471399496709 : Int) * 200156827609215245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F04LogValue.hi) - (1 : Rat))) = N3.frac (2832929526098778321403471399496709) (440149518670176944895809290240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2565025794000000 : Int) * (1716905237441 : Int) * (343866811461075738199851008 : Int) = (34405517342889527759015625 : Int) * 40031365521843049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G036082Y * q11EdgeS000G036082F04AtanValue.hi) = N3.frac (34405517342889527759015625) (343866811461075738199851008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2832929526098778321403471399496709 : Int) * 343866811461075738199851008 + (34405517342889527759015625 : Int) * 440149518670176944895809290240000) * (440149518670176944895809290240000 : Int) = (2876968588297676916935011399496709 : Int) * 440149518670176944895809290240000 * 343866811461075738199851008 := rfl
  have hBridge77 : ((q11EdgeS000G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F04AtanValue.hi)) = N3.frac (2876968588297676916935011399496709) (440149518670176944895809290240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (55018689833772118111976161280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7186786038157 : Int) * 55018689833772118111976161280000 ≤ (359621073525974759431423088596393 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53153934794589367249064551251968 rfl
  have hInt80 : (359621073525974759431423088596393 : Int) * 1099511627776 < ((7186786038157 : Int)+1) * 55018689833772118111976161280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1864755039182750862911610028031 rfl
  have hBridge81 : (rdn ((q11EdgeS000G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F04AtanValue.lo))) = N3.frac (7186786038157) 1099511627776 := root129_rdn_cert (7186786038157 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (440149518670176944895809290240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7186786038383 : Int)-1) * 440149518670176944895809290240000 < (2876968588297676916935011399496709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214421079850359908021521753309183 rfl
  have hInt84 : (2876968588297676916935011399496709 : Int) * 1099511627776 ≤ (7186786038383 : Int) * 440149518670176944895809290240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 225728438819817036874287536930816 rfl
  have hBridge85 : (rup ((q11EdgeS000G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F04AtanValue.hi))) = N3.frac (7186786038383) 1099511627776 := root129_rup_cert (7186786038383 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G036082F04.g.lo = N3.frac (7186786038157) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7186786038157 : Int) * 1099511627776 = (7186786038157 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F04AtanValue.lo))) = q11EdgeS000G036082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G036082F04.g.hi = N3.frac (7186786038383) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7186786038383 : Int) * 1099511627776 = (7186786038383 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G036082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F04AtanValue.hi))) = q11EdgeS000G036082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G036082F04.l.lo = N3.frac (531119502237) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (531119502237 : Int) * 274877906944 = (531119502237 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F04LogValue.lo) = q11EdgeS000G036082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G036082F04.l.hi = N3.frac (4248956017961) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4248956017961 : Int) * 2199023255552 = (4248956017961 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F04LogValue.hi) = q11EdgeS000G036082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G036082F04.a.lo = N3.frac (1716905237439) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1716905237439 : Int) * 1099511627776 = (1716905237439 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G036082F04AtanValue.lo = q11EdgeS000G036082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G036082F04.a.hi = N3.frac (1716905237441) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1716905237441 : Int) * 1099511627776 = (1716905237441 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G036082F04AtanValue.hi = q11EdgeS000G036082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G036082F04_exact : edge (q11EdgeS000G036082X + frequencyEdge 4) q11EdgeS000G036082Y = q11EdgeS000G036082F04 := by
  rw [q11EdgeS000G036082F04U_exact]
  exact q11EdgeS000G036082F04AtU_exact

end Li2Lean.P0.Q11Data
end
