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
def q11EdgeS000G036082F03U : Rat := ((1181805341125349227701 : Rat) / 200156827609215245000)
def q11EdgeS000G036082F03LogArgument : Rat := ((1396828348245500187851146330967237145745401 : Rat) / 40062755638585110169598444740410025000000)
def q11EdgeS000G036082F03AtanArgument : Rat := ((393935113708449742567 : Rat) / 4275042990000000000)
theorem q11EdgeS000G036082F03U_exact : q11EdgeS000G036082X + frequencyEdge 3 = q11EdgeS000G036082F03U := by
  have hBridge1 : q11EdgeS000G036082X = N3.frac (481256444493095870201) (200156827609215245000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481256444493095870201 : Int) * 2 + (7 : Int) * 200156827609215245000) * (200156827609215245000 : Int) = (1181805341125349227701 : Int) * 200156827609215245000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G036082X + frequencyEdge 3) = N3.frac (1181805341125349227701) (200156827609215245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G036082F03U = N3.frac (1181805341125349227701) (200156827609215245000) := rfl
  have hInt9 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1181805341125349227701 : Int) * 200156827609215245000 = (1181805341125349227701 : Int) * 200156827609215245000 := rfl
  have hBridge12 : (q11EdgeS000G036082X + frequencyEdge 3) = q11EdgeS000G036082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G036082F03LogArgument_exact : q11EdgeS000G036082F03U ^ 2 + q11EdgeS000G036082Y ^ 2 = q11EdgeS000G036082F03LogArgument := by
  have hBridge1 : q11EdgeS000G036082F03U = N3.frac (1181805341125349227701) (200156827609215245000) := rfl
  have hInt2 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1181805341125349227701 : Int) * (1181805341125349227701 : Int) * (40062755638585110169598444740410025000000 : Int) = (1396663864312403054590246330967237145745401 : Int) * 200156827609215245000 * 200156827609215245000 := rfl
  have hBridge6 : (q11EdgeS000G036082F03U * q11EdgeS000G036082F03U) = N3.frac (1396663864312403054590246330967237145745401) (40062755638585110169598444740410025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F03U ^ 2) = (q11EdgeS000G036082F03U * q11EdgeS000G036082F03U) := pow_two q11EdgeS000G036082F03U
  have hBridge8 : (q11EdgeS000G036082F03U ^ 2) = N3.frac (1396663864312403054590246330967237145745401) (40062755638585110169598444740410025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1396663864312403054590246330967237145745401 : Int) * 1602510225543404406783937789616401 + (6579357323885330436000000000000 : Int) * 40062755638585110169598444740410025000000) * (40062755638585110169598444740410025000000 : Int) = (1396828348245500187851146330967237145745401 : Int) * 40062755638585110169598444740410025000000 * 1602510225543404406783937789616401 := rfl
  have hBridge21 : ((q11EdgeS000G036082F03U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = N3.frac (1396828348245500187851146330967237145745401) (40062755638585110169598444740410025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G036082F03LogArgument = N3.frac (1396828348245500187851146330967237145745401) (40062755638585110169598444740410025000000) := rfl
  have hInt23 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1396828348245500187851146330967237145745401 : Int) * 40062755638585110169598444740410025000000 = (1396828348245500187851146330967237145745401 : Int) * 40062755638585110169598444740410025000000 := rfl
  have hBridge26 : ((q11EdgeS000G036082F03U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = q11EdgeS000G036082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G036082F03AtanArgument_exact : q11EdgeS000G036082F03U / q11EdgeS000G036082Y = q11EdgeS000G036082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G036082F03U = N3.frac (1181805341125349227701) (200156827609215245000) := rfl
  have hBridge2 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4275042990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2565025794000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1181805341125349227701 : Int) * 40031365521843049 * (4275042990000000000 : Int) = (393935113708449742567 : Int) * 200156827609215245000 * (2565025794000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G036082F03U / q11EdgeS000G036082Y) = N3.frac (393935113708449742567) (4275042990000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G036082F03AtanArgument = N3.frac (393935113708449742567) (4275042990000000000) := rfl
  have hInt10 : (4275042990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4275042990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (393935113708449742567 : Int) * 4275042990000000000 = (393935113708449742567 : Int) * 4275042990000000000 := rfl
  have hBridge13 : (q11EdgeS000G036082F03U / q11EdgeS000G036082Y) = q11EdgeS000G036082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G036082F03LogK : Int := 5
def q11EdgeS000G036082F03LogDown : Rat := ((598993451969 : Rat) / 549755813888)
def q11EdgeS000G036082F03LogUp : Rat := ((1197986903939 : Rat) / 1099511627776)
def q11EdgeS000G036082F03LogY : Rat := ((49237638081 : Rat) / 1148749265857)
theorem q11EdgeS000G036082F03LogK_exact : logRed q11EdgeS000G036082F03LogArgument = q11EdgeS000G036082F03LogK := by
  have hBridge1 : q11EdgeS000G036082F03LogArgument = N3.frac (1396828348245500187851146330967237145745401) (40062755638585110169598444740410025000000) := rfl
  have hInt2 : (40062755638585110169598444740410025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (18269466551537620988155767837472861414601 : Int) * 1396828348245500187851146330967237145745401 + (-636983362221160749301372316775534927021818 : Int) * 40062755638585110169598444740410025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G036082F03LogArgument.num = (1396828348245500187851146330967237145745401 : Int) ∧ q11EdgeS000G036082F03LogArgument.den = (40062755638585110169598444740410025000000 : Nat) := N3.canonical hInt2 (18269466551537620988155767837472861414601) (-636983362221160749301372316775534927021818) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1396828348245500187851146330967237145745401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1396828348245500187851146330967237145745401 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1396828348245500187851146330967237145745401 = 140 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1396828348245500187851146330967237145745401 : Int) * 1 * (2564016360869447050854300463386241600000000 : Int) = (1396828348245500187851146330967237145745401 : Int) * 40062755638585110169598444740410025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS000G036082F03LogArgument / pow2z (6 : Int)) = N3.frac (1396828348245500187851146330967237145745401) (2564016360869447050854300463386241600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (1396828348245500187851146330967237145745401 : Int) * 3 ≤ (4 : Int) * 2564016360869447050854300463386241600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6065580398741287639863762860643254962763797 rfl
  have hBridge42 : (q11EdgeS000G036082F03LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2564016360869447050854300463386241600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2564016360869447050854300463386241599999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (1396828348245500187851146330967237145745401 : Int) * 3 < (2 : Int) * 2564016360869447050854300463386241600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937547677002393538155161933870771762763796 rfl
  have hBridge46 : (q11EdgeS000G036082F03LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 134 = 6 := rfl
  have he : (Nat.log2 q11EdgeS000G036082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G036082F03LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1396828348245500187851146330967237145745401 : Int) - (Nat.log2 40062755638585110169598444740410025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS000G036082F03LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS000G036082F03LogDown_exact : rdn (q11EdgeS000G036082F03LogArgument / pow2z q11EdgeS000G036082F03LogK) = q11EdgeS000G036082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G036082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G036082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F03LogArgument = N3.frac (1396828348245500187851146330967237145745401) (40062755638585110169598444740410025000000) := rfl
  have hInt10 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1282008180434723525427150231693120800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1396828348245500187851146330967237145745401 : Int) * 1 * (1282008180434723525427150231693120800000000 : Int) = (1396828348245500187851146330967237145745401 : Int) * 40062755638585110169598444740410025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F03LogArgument / pow2z q11EdgeS000G036082F03LogK) = N3.frac (1396828348245500187851146330967237145745401) (1282008180434723525427150231693120800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1282008180434723525427150231693120800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1197986903938 : Int) * 1282008180434723525427150231693120800000000 ≤ (1396828348245500187851146330967237145745401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 888002076043556916915799718908295975858176 rfl
  have hInt18 : (1396828348245500187851146330967237145745401 : Int) * 1099511627776 < ((1197986903938 : Int)+1) * 1282008180434723525427150231693120800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394006104391166608511350512784824824141823 rfl
  have hBridge19 : (rdn (q11EdgeS000G036082F03LogArgument / pow2z q11EdgeS000G036082F03LogK)) = N3.frac (1197986903938) 1099511627776 := root129_rdn_cert (1197986903938 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082F03LogDown = N3.frac (598993451969) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197986903938 : Int) * 549755813888 = (598993451969 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G036082F03LogArgument / pow2z q11EdgeS000G036082F03LogK)) = q11EdgeS000G036082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082F03LogUp_exact : rup (q11EdgeS000G036082F03LogArgument / pow2z q11EdgeS000G036082F03LogK) = q11EdgeS000G036082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G036082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G036082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F03LogArgument = N3.frac (1396828348245500187851146330967237145745401) (40062755638585110169598444740410025000000) := rfl
  have hInt10 : (40062755638585110169598444740410025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1282008180434723525427150231693120800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1396828348245500187851146330967237145745401 : Int) * 1 * (1282008180434723525427150231693120800000000 : Int) = (1396828348245500187851146330967237145745401 : Int) * 40062755638585110169598444740410025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F03LogArgument / pow2z q11EdgeS000G036082F03LogK) = N3.frac (1396828348245500187851146330967237145745401) (1282008180434723525427150231693120800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1282008180434723525427150231693120800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1197986903939 : Int)-1) * 1282008180434723525427150231693120800000000 < (1396828348245500187851146330967237145745401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 888002076043556916915799718908295975858175 rfl
  have hInt18 : (1396828348245500187851146330967237145745401 : Int) * 1099511627776 ≤ (1197986903939 : Int) * 1282008180434723525427150231693120800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 394006104391166608511350512784824824141824 rfl
  have hBridge19 : (rup (q11EdgeS000G036082F03LogArgument / pow2z q11EdgeS000G036082F03LogK)) = N3.frac (1197986903939) 1099511627776 := root129_rup_cert (1197986903939 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082F03LogUp = N3.frac (1197986903939) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197986903939 : Int) * 1099511627776 = (1197986903939 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G036082F03LogArgument / pow2z q11EdgeS000G036082F03LogK)) = q11EdgeS000G036082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082F03LogY_exact : logCoordinate q11EdgeS000G036082F03LogDown = q11EdgeS000G036082F03LogY := by
  have hBridge1 : q11EdgeS000G036082F03LogDown = N3.frac (598993451969) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((598993451969 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (49237638081 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G036082F03LogDown - (1 : Rat)) = N3.frac (49237638081) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((598993451969 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1148749265857 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G036082F03LogDown + (1 : Rat)) = N3.frac (1148749265857) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49237638081 : Int) * 549755813888 * (1148749265857 : Int) = (49237638081 : Int) * 549755813888 * (1148749265857 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G036082F03LogDown - (1 : Rat)) / (q11EdgeS000G036082F03LogDown + (1 : Rat))) = N3.frac (49237638081) (1148749265857) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G036082F03LogDown = ((q11EdgeS000G036082F03LogDown - (1 : Rat)) / (q11EdgeS000G036082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G036082F03LogDown = N3.frac (49237638081) (1148749265857) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G036082F03LogY = N3.frac (49237638081) (1148749265857) := rfl
  have hInt23 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49237638081 : Int) * 1148749265857 = (49237638081 : Int) * 1148749265857 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G036082F03LogDown = q11EdgeS000G036082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G036082F03LogH0 : Rat := ((1541627199758863361499212550701872027937874058028274468024710550842594569188106637557944334709579282613364350958639218086668 : Rat) / 1540682671500843595293990972641814734102380143536718640842061348513683853175257839887684501595188857815228904993956215940865)
def q11EdgeS000G036082F03LogH1 : Rat := ((1168804262439155191542176732729108723155834267595360982031029030930598191803197538319004983623748769 : Rat) / 3502546897409756555147995983857675252405976190652023634622879566451657764925512734308423835569217155)
def q11EdgeS000G036082F03LogH2 : Rat := ((177179123600926951341385419171809715226685655797243044720359103079163057248 : Rat) / 884732967583641884267644547360143156782444578443977233857133346995447076865)
def q11EdgeS000G036082F03LogH3 : Rat := ((19182920239035834565349768539190310108736034488375 : Rat) / 134088555589344575191743065155212678067091651347277)
def q11EdgeS000G036082F03LogH4 : Rat := ((14537692738911120997651988 : Rat) / 130642862704892650128500451)
def q11EdgeS000G036082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082F03LogP1 : Rat := ((2424345003795541362561 : Rat) / 1319624875806996465944449)
def q11EdgeS000G036082F03LogP2 : Rat := ((5877448697428403463642029324911412452478721 : Rat) / 1741409812848630846646013833184580234637553913601)
def q11EdgeS000G036082F03LogP3 : Rat := ((14248963384675162432483012682837078029525906263245147366198564481 : Rat) / 2298007708009459439656219603532839368266089814140200607421125576611550849)
def q11EdgeS000G036082F03LogP4 : Rat := ((34544403190902836567529793787933229060192670503125692038752509394562484865096957795841 : Rat) / 3032508136285503510950645873469848703381797567664089726946216074849920142792651718015951372787201)
def q11EdgeS000G036082F03LogP5 : Rat := ((83747551284964048474363926426088914009748241478112465952308454958373356892369131116882196608802260398908801 : Rat) / 4001773172729463883880496032835882426239948424770697768420938567568010008247422960747232471675815215104490662321964197249)
def q11EdgeS000G036082F03LogP6 : Rat := ((203032957537813461013861484149742638820026572224951168765557886915082209491295748732980041480313432253488582081036041945114799361 : Rat) / 5280839426070888994486796519116947458853720300891556888467424589134961053829189226589527215993259424785720067429579787758741869450822488912620801)
theorem q11EdgeS000G036082F03LogH6_exact : hsum (q11EdgeS000G036082F03LogY ^ 2) 6 0 = q11EdgeS000G036082F03LogH6 := by
  have hBridge1 : q11EdgeS000G036082F03LogY = N3.frac (49237638081) (1148749265857) := rfl
  have hInt2 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49237638081 : Int) * (49237638081 : Int) * (1319624875806996465944449 : Int) = (2424345003795541362561 : Int) * 1148749265857 * 1148749265857 := rfl
  have hBridge6 : (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogY) = N3.frac (2424345003795541362561) (1319624875806996465944449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F03LogY ^ 2) = (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogY) := pow_two q11EdgeS000G036082F03LogY
  have hBridge8 : (q11EdgeS000G036082F03LogY ^ 2) = N3.frac (2424345003795541362561) (1319624875806996465944449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G036082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G036082F03LogH5_exact : hsum (q11EdgeS000G036082F03LogY ^ 2) 5 1 = q11EdgeS000G036082F03LogH5 := by
  have hBridge1 : q11EdgeS000G036082F03LogY = N3.frac (49237638081) (1148749265857) := rfl
  have hInt2 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49237638081 : Int) * (49237638081 : Int) * (1319624875806996465944449 : Int) = (2424345003795541362561 : Int) * 1148749265857 * 1148749265857 := rfl
  have hBridge6 : (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogY) = N3.frac (2424345003795541362561) (1319624875806996465944449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F03LogY ^ 2) = (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogY) := pow_two q11EdgeS000G036082F03LogY
  have hBridge8 : (q11EdgeS000G036082F03LogY ^ 2) = N3.frac (2424345003795541362561) (1319624875806996465944449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2424345003795541362561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1319624875806996465944449 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G036082F03LogY ^ 2) * q11EdgeS000G036082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082F03LogY ^ 2) * q11EdgeS000G036082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082F03LogY ^ 2) * q11EdgeS000G036082F03LogH6)) = q11EdgeS000G036082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F03LogY ^ 2) 5 0 q11EdgeS000G036082F03LogH6 q11EdgeS000G036082F03LogH5 q11EdgeS000G036082F03LogH6_exact hBridge32
theorem q11EdgeS000G036082F03LogH4_exact : hsum (q11EdgeS000G036082F03LogY ^ 2) 4 2 = q11EdgeS000G036082F03LogH4 := by
  have hBridge1 : q11EdgeS000G036082F03LogY = N3.frac (49237638081) (1148749265857) := rfl
  have hInt2 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49237638081 : Int) * (49237638081 : Int) * (1319624875806996465944449 : Int) = (2424345003795541362561 : Int) * 1148749265857 * 1148749265857 := rfl
  have hBridge6 : (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogY) = N3.frac (2424345003795541362561) (1319624875806996465944449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F03LogY ^ 2) = (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogY) := pow_two q11EdgeS000G036082F03LogY
  have hBridge8 : (q11EdgeS000G036082F03LogY ^ 2) = N3.frac (2424345003795541362561) (1319624875806996465944449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F03LogH4 = N3.frac (14537692738911120997651988) (130642862704892650128500451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14515873633876961125388939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2424345003795541362561 : Int) * (1 : Int) * (14515873633876961125388939 : Int) = (2424345003795541362561 : Int) * 1319624875806996465944449 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G036082F03LogY ^ 2) * q11EdgeS000G036082F03LogH5) = N3.frac (2424345003795541362561) (14515873633876961125388939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14515873633876961125388939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130642862704892650128500451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14515873633876961125388939 + (2424345003795541362561 : Int) * 9) * (130642862704892650128500451 : Int) = (14537692738911120997651988 : Int) * 9 * 14515873633876961125388939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082F03LogY ^ 2) * q11EdgeS000G036082F03LogH5)) = N3.frac (14537692738911120997651988) (130642862704892650128500451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130642862704892650128500451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130642862704892650128500451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14537692738911120997651988 : Int) * 130642862704892650128500451 = (14537692738911120997651988 : Int) * 130642862704892650128500451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082F03LogY ^ 2) * q11EdgeS000G036082F03LogH5)) = q11EdgeS000G036082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F03LogY ^ 2) 4 1 q11EdgeS000G036082F03LogH5 q11EdgeS000G036082F03LogH4 q11EdgeS000G036082F03LogH5_exact hBridge32
theorem q11EdgeS000G036082F03LogH3_exact : hsum (q11EdgeS000G036082F03LogY ^ 2) 3 3 = q11EdgeS000G036082F03LogH3 := by
  have hBridge1 : q11EdgeS000G036082F03LogY = N3.frac (49237638081) (1148749265857) := rfl
  have hInt2 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49237638081 : Int) * (49237638081 : Int) * (1319624875806996465944449 : Int) = (2424345003795541362561 : Int) * 1148749265857 * 1148749265857 := rfl
  have hBridge6 : (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogY) = N3.frac (2424345003795541362561) (1319624875806996465944449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F03LogY ^ 2) = (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogY) := pow_two q11EdgeS000G036082F03LogY
  have hBridge8 : (q11EdgeS000G036082F03LogY ^ 2) = N3.frac (2424345003795541362561) (1319624875806996465944449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F03LogH3 = N3.frac (19182920239035834565349768539190310108736034488375) (134088555589344575191743065155212678067091651347277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F03LogH4 = N3.frac (14537692738911120997651988) (130642862704892650128500451) := rfl
  have hInt19 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130642862704892650128500451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19155507941334939313106152165030382581013093049611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2424345003795541362561 : Int) * (14537692738911120997651988 : Int) * (19155507941334939313106152165030382581013093049611 : Int) = (3916042528699321749088053451418218246134491252 : Int) * 1319624875806996465944449 * 130642862704892650128500451 := rfl
  have hBridge23 : ((q11EdgeS000G036082F03LogY ^ 2) * q11EdgeS000G036082F03LogH4) = N3.frac (3916042528699321749088053451418218246134491252) (19155507941334939313106152165030382581013093049611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19155507941334939313106152165030382581013093049611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (134088555589344575191743065155212678067091651347277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19155507941334939313106152165030382581013093049611 + (3916042528699321749088053451418218246134491252 : Int) * 7) * (134088555589344575191743065155212678067091651347277 : Int) = (19182920239035834565349768539190310108736034488375 : Int) * 7 * 19155507941334939313106152165030382581013093049611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082F03LogY ^ 2) * q11EdgeS000G036082F03LogH4)) = N3.frac (19182920239035834565349768539190310108736034488375) (134088555589344575191743065155212678067091651347277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (134088555589344575191743065155212678067091651347277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (134088555589344575191743065155212678067091651347277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19182920239035834565349768539190310108736034488375 : Int) * 134088555589344575191743065155212678067091651347277 = (19182920239035834565349768539190310108736034488375 : Int) * 134088555589344575191743065155212678067091651347277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082F03LogY ^ 2) * q11EdgeS000G036082F03LogH4)) = q11EdgeS000G036082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F03LogY ^ 2) 3 2 q11EdgeS000G036082F03LogH4 q11EdgeS000G036082F03LogH3 q11EdgeS000G036082F03LogH4_exact hBridge32
theorem q11EdgeS000G036082F03LogH2_exact : hsum (q11EdgeS000G036082F03LogY ^ 2) 2 4 = q11EdgeS000G036082F03LogH2 := by
  have hBridge1 : q11EdgeS000G036082F03LogY = N3.frac (49237638081) (1148749265857) := rfl
  have hInt2 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49237638081 : Int) * (49237638081 : Int) * (1319624875806996465944449 : Int) = (2424345003795541362561 : Int) * 1148749265857 * 1148749265857 := rfl
  have hBridge6 : (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogY) = N3.frac (2424345003795541362561) (1319624875806996465944449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F03LogY ^ 2) = (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogY) := pow_two q11EdgeS000G036082F03LogY
  have hBridge8 : (q11EdgeS000G036082F03LogY ^ 2) = N3.frac (2424345003795541362561) (1319624875806996465944449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F03LogH2 = N3.frac (177179123600926951341385419171809715226685655797243044720359103079163057248) (884732967583641884267644547360143156782444578443977233857133346995447076865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F03LogH3 = N3.frac (19182920239035834565349768539190310108736034488375) (134088555589344575191743065155212678067091651347277) := rfl
  have hInt19 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (134088555589344575191743065155212678067091651347277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176946593516728376853528909472028631356488915688795446771426669399089415373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2424345003795541362561 : Int) * (19182920239035834565349768539190310108736034488375 : Int) * (176946593516728376853528909472028631356488915688795446771426669399089415373 : Int) = (46506016839714897571301939956216774039348021689519589786486736014728375 : Int) * 1319624875806996465944449 * 134088555589344575191743065155212678067091651347277 := rfl
  have hBridge23 : ((q11EdgeS000G036082F03LogY ^ 2) * q11EdgeS000G036082F03LogH3) = N3.frac (46506016839714897571301939956216774039348021689519589786486736014728375) (176946593516728376853528909472028631356488915688795446771426669399089415373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176946593516728376853528909472028631356488915688795446771426669399089415373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (884732967583641884267644547360143156782444578443977233857133346995447076865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176946593516728376853528909472028631356488915688795446771426669399089415373 + (46506016839714897571301939956216774039348021689519589786486736014728375 : Int) * 5) * (884732967583641884267644547360143156782444578443977233857133346995447076865 : Int) = (177179123600926951341385419171809715226685655797243044720359103079163057248 : Int) * 5 * 176946593516728376853528909472028631356488915688795446771426669399089415373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082F03LogY ^ 2) * q11EdgeS000G036082F03LogH3)) = N3.frac (177179123600926951341385419171809715226685655797243044720359103079163057248) (884732967583641884267644547360143156782444578443977233857133346995447076865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (884732967583641884267644547360143156782444578443977233857133346995447076865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (884732967583641884267644547360143156782444578443977233857133346995447076865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177179123600926951341385419171809715226685655797243044720359103079163057248 : Int) * 884732967583641884267644547360143156782444578443977233857133346995447076865 = (177179123600926951341385419171809715226685655797243044720359103079163057248 : Int) * 884732967583641884267644547360143156782444578443977233857133346995447076865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082F03LogY ^ 2) * q11EdgeS000G036082F03LogH3)) = q11EdgeS000G036082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F03LogY ^ 2) 2 3 q11EdgeS000G036082F03LogH3 q11EdgeS000G036082F03LogH2 q11EdgeS000G036082F03LogH3_exact hBridge32
theorem q11EdgeS000G036082F03LogH1_exact : hsum (q11EdgeS000G036082F03LogY ^ 2) 1 5 = q11EdgeS000G036082F03LogH1 := by
  have hBridge1 : q11EdgeS000G036082F03LogY = N3.frac (49237638081) (1148749265857) := rfl
  have hInt2 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49237638081 : Int) * (49237638081 : Int) * (1319624875806996465944449 : Int) = (2424345003795541362561 : Int) * 1148749265857 * 1148749265857 := rfl
  have hBridge6 : (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogY) = N3.frac (2424345003795541362561) (1319624875806996465944449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F03LogY ^ 2) = (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogY) := pow_two q11EdgeS000G036082F03LogY
  have hBridge8 : (q11EdgeS000G036082F03LogY ^ 2) = N3.frac (2424345003795541362561) (1319624875806996465944449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F03LogH1 = N3.frac (1168804262439155191542176732729108723155834267595360982031029030930598191803197538319004983623748769) (3502546897409756555147995983857675252405976190652023634622879566451657764925512734308423835569217155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F03LogH2 = N3.frac (177179123600926951341385419171809715226685655797243044720359103079163057248) (884732967583641884267644547360143156782444578443977233857133346995447076865) := rfl
  have hInt19 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (884732967583641884267644547360143156782444578443977233857133346995447076865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1167515632469918851715998661285891750801992063550674544874293188817219254975170911436141278523072385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2424345003795541362561 : Int) * (177179123600926951341385419171809715226685655797243044720359103079163057248 : Int) * (1167515632469918851715998661285891750801992063550674544874293188817219254975170911436141278523072385 : Int) = (429543323078779942059357147738990784614068014895479052245280704459645609342208960954568366892128 : Int) * 1319624875806996465944449 * 884732967583641884267644547360143156782444578443977233857133346995447076865 := rfl
  have hBridge23 : ((q11EdgeS000G036082F03LogY ^ 2) * q11EdgeS000G036082F03LogH2) = N3.frac (429543323078779942059357147738990784614068014895479052245280704459645609342208960954568366892128) (1167515632469918851715998661285891750801992063550674544874293188817219254975170911436141278523072385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1167515632469918851715998661285891750801992063550674544874293188817219254975170911436141278523072385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3502546897409756555147995983857675252405976190652023634622879566451657764925512734308423835569217155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1167515632469918851715998661285891750801992063550674544874293188817219254975170911436141278523072385 + (429543323078779942059357147738990784614068014895479052245280704459645609342208960954568366892128 : Int) * 3) * (3502546897409756555147995983857675252405976190652023634622879566451657764925512734308423835569217155 : Int) = (1168804262439155191542176732729108723155834267595360982031029030930598191803197538319004983623748769 : Int) * 3 * 1167515632469918851715998661285891750801992063550674544874293188817219254975170911436141278523072385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082F03LogY ^ 2) * q11EdgeS000G036082F03LogH2)) = N3.frac (1168804262439155191542176732729108723155834267595360982031029030930598191803197538319004983623748769) (3502546897409756555147995983857675252405976190652023634622879566451657764925512734308423835569217155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3502546897409756555147995983857675252405976190652023634622879566451657764925512734308423835569217155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3502546897409756555147995983857675252405976190652023634622879566451657764925512734308423835569217155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1168804262439155191542176732729108723155834267595360982031029030930598191803197538319004983623748769 : Int) * 3502546897409756555147995983857675252405976190652023634622879566451657764925512734308423835569217155 = (1168804262439155191542176732729108723155834267595360982031029030930598191803197538319004983623748769 : Int) * 3502546897409756555147995983857675252405976190652023634622879566451657764925512734308423835569217155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082F03LogY ^ 2) * q11EdgeS000G036082F03LogH2)) = q11EdgeS000G036082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F03LogY ^ 2) 1 4 q11EdgeS000G036082F03LogH2 q11EdgeS000G036082F03LogH1 q11EdgeS000G036082F03LogH2_exact hBridge32
theorem q11EdgeS000G036082F03LogH0_exact : hsum (q11EdgeS000G036082F03LogY ^ 2) 0 6 = q11EdgeS000G036082F03LogH0 := by
  have hBridge1 : q11EdgeS000G036082F03LogY = N3.frac (49237638081) (1148749265857) := rfl
  have hInt2 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49237638081 : Int) * (49237638081 : Int) * (1319624875806996465944449 : Int) = (2424345003795541362561 : Int) * 1148749265857 * 1148749265857 := rfl
  have hBridge6 : (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogY) = N3.frac (2424345003795541362561) (1319624875806996465944449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F03LogY ^ 2) = (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogY) := pow_two q11EdgeS000G036082F03LogY
  have hBridge8 : (q11EdgeS000G036082F03LogY ^ 2) = N3.frac (2424345003795541362561) (1319624875806996465944449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082F03LogH0 = N3.frac (1541627199758863361499212550701872027937874058028274468024710550842594569188106637557944334709579282613364350958639218086668) (1540682671500843595293990972641814734102380143536718640842061348513683853175257839887684501595188857815228904993956215940865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082F03LogH1 = N3.frac (1168804262439155191542176732729108723155834267595360982031029030930598191803197538319004983623748769) (3502546897409756555147995983857675252405976190652023634622879566451657764925512734308423835569217155) := rfl
  have hInt19 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3502546897409756555147995983857675252405976190652023634622879566451657764925512734308423835569217155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1540682671500843595293990972641814734102380143536718640842061348513683853175257839887684501595188857815228904993956215940865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2424345003795541362561 : Int) * (1168804262439155191542176732729108723155834267595360982031029030930598191803197538319004983623748769 : Int) * (1540682671500843595293990972641814734102380143536718640842061348513683853175257839887684501595188857815228904993956215940865 : Int) = (944528258019766205221578060057293835493914491555827182649202328910716012848797670259833114390424798135445964683002145803 : Int) * 1319624875806996465944449 * 3502546897409756555147995983857675252405976190652023634622879566451657764925512734308423835569217155 := rfl
  have hBridge23 : ((q11EdgeS000G036082F03LogY ^ 2) * q11EdgeS000G036082F03LogH1) = N3.frac (944528258019766205221578060057293835493914491555827182649202328910716012848797670259833114390424798135445964683002145803) (1540682671500843595293990972641814734102380143536718640842061348513683853175257839887684501595188857815228904993956215940865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1540682671500843595293990972641814734102380143536718640842061348513683853175257839887684501595188857815228904993956215940865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1540682671500843595293990972641814734102380143536718640842061348513683853175257839887684501595188857815228904993956215940865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1540682671500843595293990972641814734102380143536718640842061348513683853175257839887684501595188857815228904993956215940865 + (944528258019766205221578060057293835493914491555827182649202328910716012848797670259833114390424798135445964683002145803 : Int) * 1) * (1540682671500843595293990972641814734102380143536718640842061348513683853175257839887684501595188857815228904993956215940865 : Int) = (1541627199758863361499212550701872027937874058028274468024710550842594569188106637557944334709579282613364350958639218086668 : Int) * 1 * 1540682671500843595293990972641814734102380143536718640842061348513683853175257839887684501595188857815228904993956215940865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082F03LogY ^ 2) * q11EdgeS000G036082F03LogH1)) = N3.frac (1541627199758863361499212550701872027937874058028274468024710550842594569188106637557944334709579282613364350958639218086668) (1540682671500843595293990972641814734102380143536718640842061348513683853175257839887684501595188857815228904993956215940865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1540682671500843595293990972641814734102380143536718640842061348513683853175257839887684501595188857815228904993956215940865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1540682671500843595293990972641814734102380143536718640842061348513683853175257839887684501595188857815228904993956215940865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1541627199758863361499212550701872027937874058028274468024710550842594569188106637557944334709579282613364350958639218086668 : Int) * 1540682671500843595293990972641814734102380143536718640842061348513683853175257839887684501595188857815228904993956215940865 = (1541627199758863361499212550701872027937874058028274468024710550842594569188106637557944334709579282613364350958639218086668 : Int) * 1540682671500843595293990972641814734102380143536718640842061348513683853175257839887684501595188857815228904993956215940865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082F03LogY ^ 2) * q11EdgeS000G036082F03LogH1)) = q11EdgeS000G036082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082F03LogY ^ 2) 0 5 q11EdgeS000G036082F03LogH1 q11EdgeS000G036082F03LogH0 q11EdgeS000G036082F03LogH1_exact hBridge32
theorem q11EdgeS000G036082F03LogP0_exact : (q11EdgeS000G036082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G036082F03LogP0 := by
  have hBridge1 : q11EdgeS000G036082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G036082F03LogP1_exact : (q11EdgeS000G036082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G036082F03LogP1 := by
  have hBridge1 : q11EdgeS000G036082F03LogP1 = N3.frac (2424345003795541362561) (1319624875806996465944449) := rfl
  have hBridge2 : q11EdgeS000G036082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082F03LogY = N3.frac (49237638081) (1148749265857) := rfl
  have hInt4 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49237638081 : Int) * (49237638081 : Int) * (1319624875806996465944449 : Int) = (2424345003795541362561 : Int) * 1148749265857 * 1148749265857 := rfl
  have hBridge8 : (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogY) = N3.frac (2424345003795541362561) (1319624875806996465944449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F03LogY ^ 2) = (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogY) := pow_two q11EdgeS000G036082F03LogY
  have hBridge10 : (q11EdgeS000G036082F03LogY ^ 2) = N3.frac (2424345003795541362561) (1319624875806996465944449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2424345003795541362561 : Int) * (1319624875806996465944449 : Int) = (2424345003795541362561 : Int) * 1 * 1319624875806996465944449 := rfl
  have hBridge15 : (q11EdgeS000G036082F03LogP0 * (q11EdgeS000G036082F03LogY ^ 2)) = N3.frac (2424345003795541362561) (1319624875806996465944449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2424345003795541362561 : Int) * 1319624875806996465944449 = (2424345003795541362561 : Int) * 1319624875806996465944449 := rfl
  have hBridge19 : (q11EdgeS000G036082F03LogP0 * (q11EdgeS000G036082F03LogY ^ 2)) = q11EdgeS000G036082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F03LogY ^ 2) 0 q11EdgeS000G036082F03LogP0 q11EdgeS000G036082F03LogP1 q11EdgeS000G036082F03LogP0_exact hBridge19
theorem q11EdgeS000G036082F03LogP2_exact : (q11EdgeS000G036082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G036082F03LogP2 := by
  have hBridge1 : q11EdgeS000G036082F03LogP2 = N3.frac (5877448697428403463642029324911412452478721) (1741409812848630846646013833184580234637553913601) := rfl
  have hBridge2 : q11EdgeS000G036082F03LogP1 = N3.frac (2424345003795541362561) (1319624875806996465944449) := rfl
  have hBridge3 : q11EdgeS000G036082F03LogY = N3.frac (49237638081) (1148749265857) := rfl
  have hInt4 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49237638081 : Int) * (49237638081 : Int) * (1319624875806996465944449 : Int) = (2424345003795541362561 : Int) * 1148749265857 * 1148749265857 := rfl
  have hBridge8 : (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogY) = N3.frac (2424345003795541362561) (1319624875806996465944449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F03LogY ^ 2) = (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogY) := pow_two q11EdgeS000G036082F03LogY
  have hBridge10 : (q11EdgeS000G036082F03LogY ^ 2) = N3.frac (2424345003795541362561) (1319624875806996465944449) := hBridge9.trans hBridge8
  have hInt11 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1741409812848630846646013833184580234637553913601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2424345003795541362561 : Int) * (2424345003795541362561 : Int) * (1741409812848630846646013833184580234637553913601 : Int) = (5877448697428403463642029324911412452478721 : Int) * 1319624875806996465944449 * 1319624875806996465944449 := rfl
  have hBridge15 : (q11EdgeS000G036082F03LogP1 * (q11EdgeS000G036082F03LogY ^ 2)) = N3.frac (5877448697428403463642029324911412452478721) (1741409812848630846646013833184580234637553913601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1741409812848630846646013833184580234637553913601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1741409812848630846646013833184580234637553913601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5877448697428403463642029324911412452478721 : Int) * 1741409812848630846646013833184580234637553913601 = (5877448697428403463642029324911412452478721 : Int) * 1741409812848630846646013833184580234637553913601 := rfl
  have hBridge19 : (q11EdgeS000G036082F03LogP1 * (q11EdgeS000G036082F03LogY ^ 2)) = q11EdgeS000G036082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F03LogY ^ 2) 1 q11EdgeS000G036082F03LogP1 q11EdgeS000G036082F03LogP2 q11EdgeS000G036082F03LogP1_exact hBridge19
theorem q11EdgeS000G036082F03LogP3_exact : (q11EdgeS000G036082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G036082F03LogP3 := by
  have hBridge1 : q11EdgeS000G036082F03LogP3 = N3.frac (14248963384675162432483012682837078029525906263245147366198564481) (2298007708009459439656219603532839368266089814140200607421125576611550849) := rfl
  have hBridge2 : q11EdgeS000G036082F03LogP2 = N3.frac (5877448697428403463642029324911412452478721) (1741409812848630846646013833184580234637553913601) := rfl
  have hBridge3 : q11EdgeS000G036082F03LogY = N3.frac (49237638081) (1148749265857) := rfl
  have hInt4 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49237638081 : Int) * (49237638081 : Int) * (1319624875806996465944449 : Int) = (2424345003795541362561 : Int) * 1148749265857 * 1148749265857 := rfl
  have hBridge8 : (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogY) = N3.frac (2424345003795541362561) (1319624875806996465944449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F03LogY ^ 2) = (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogY) := pow_two q11EdgeS000G036082F03LogY
  have hBridge10 : (q11EdgeS000G036082F03LogY ^ 2) = N3.frac (2424345003795541362561) (1319624875806996465944449) := hBridge9.trans hBridge8
  have hInt11 : (1741409812848630846646013833184580234637553913601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2298007708009459439656219603532839368266089814140200607421125576611550849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5877448697428403463642029324911412452478721 : Int) * (2424345003795541362561 : Int) * (2298007708009459439656219603532839368266089814140200607421125576611550849 : Int) = (14248963384675162432483012682837078029525906263245147366198564481 : Int) * 1741409812848630846646013833184580234637553913601 * 1319624875806996465944449 := rfl
  have hBridge15 : (q11EdgeS000G036082F03LogP2 * (q11EdgeS000G036082F03LogY ^ 2)) = N3.frac (14248963384675162432483012682837078029525906263245147366198564481) (2298007708009459439656219603532839368266089814140200607421125576611550849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2298007708009459439656219603532839368266089814140200607421125576611550849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2298007708009459439656219603532839368266089814140200607421125576611550849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14248963384675162432483012682837078029525906263245147366198564481 : Int) * 2298007708009459439656219603532839368266089814140200607421125576611550849 = (14248963384675162432483012682837078029525906263245147366198564481 : Int) * 2298007708009459439656219603532839368266089814140200607421125576611550849 := rfl
  have hBridge19 : (q11EdgeS000G036082F03LogP2 * (q11EdgeS000G036082F03LogY ^ 2)) = q11EdgeS000G036082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F03LogY ^ 2) 2 q11EdgeS000G036082F03LogP2 q11EdgeS000G036082F03LogP3 q11EdgeS000G036082F03LogP2_exact hBridge19
theorem q11EdgeS000G036082F03LogP4_exact : (q11EdgeS000G036082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G036082F03LogP4 := by
  have hBridge1 : q11EdgeS000G036082F03LogP4 = N3.frac (34544403190902836567529793787933229060192670503125692038752509394562484865096957795841) (3032508136285503510950645873469848703381797567664089726946216074849920142792651718015951372787201) := rfl
  have hBridge2 : q11EdgeS000G036082F03LogP3 = N3.frac (14248963384675162432483012682837078029525906263245147366198564481) (2298007708009459439656219603532839368266089814140200607421125576611550849) := rfl
  have hBridge3 : q11EdgeS000G036082F03LogY = N3.frac (49237638081) (1148749265857) := rfl
  have hInt4 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49237638081 : Int) * (49237638081 : Int) * (1319624875806996465944449 : Int) = (2424345003795541362561 : Int) * 1148749265857 * 1148749265857 := rfl
  have hBridge8 : (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogY) = N3.frac (2424345003795541362561) (1319624875806996465944449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F03LogY ^ 2) = (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogY) := pow_two q11EdgeS000G036082F03LogY
  have hBridge10 : (q11EdgeS000G036082F03LogY ^ 2) = N3.frac (2424345003795541362561) (1319624875806996465944449) := hBridge9.trans hBridge8
  have hInt11 : (2298007708009459439656219603532839368266089814140200607421125576611550849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3032508136285503510950645873469848703381797567664089726946216074849920142792651718015951372787201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14248963384675162432483012682837078029525906263245147366198564481 : Int) * (2424345003795541362561 : Int) * (3032508136285503510950645873469848703381797567664089726946216074849920142792651718015951372787201 : Int) = (34544403190902836567529793787933229060192670503125692038752509394562484865096957795841 : Int) * 2298007708009459439656219603532839368266089814140200607421125576611550849 * 1319624875806996465944449 := rfl
  have hBridge15 : (q11EdgeS000G036082F03LogP3 * (q11EdgeS000G036082F03LogY ^ 2)) = N3.frac (34544403190902836567529793787933229060192670503125692038752509394562484865096957795841) (3032508136285503510950645873469848703381797567664089726946216074849920142792651718015951372787201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3032508136285503510950645873469848703381797567664089726946216074849920142792651718015951372787201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3032508136285503510950645873469848703381797567664089726946216074849920142792651718015951372787201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34544403190902836567529793787933229060192670503125692038752509394562484865096957795841 : Int) * 3032508136285503510950645873469848703381797567664089726946216074849920142792651718015951372787201 = (34544403190902836567529793787933229060192670503125692038752509394562484865096957795841 : Int) * 3032508136285503510950645873469848703381797567664089726946216074849920142792651718015951372787201 := rfl
  have hBridge19 : (q11EdgeS000G036082F03LogP3 * (q11EdgeS000G036082F03LogY ^ 2)) = q11EdgeS000G036082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F03LogY ^ 2) 3 q11EdgeS000G036082F03LogP3 q11EdgeS000G036082F03LogP4 q11EdgeS000G036082F03LogP3_exact hBridge19
theorem q11EdgeS000G036082F03LogP5_exact : (q11EdgeS000G036082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G036082F03LogP5 := by
  have hBridge1 : q11EdgeS000G036082F03LogP5 = N3.frac (83747551284964048474363926426088914009748241478112465952308454958373356892369131116882196608802260398908801) (4001773172729463883880496032835882426239948424770697768420938567568010008247422960747232471675815215104490662321964197249) := rfl
  have hBridge2 : q11EdgeS000G036082F03LogP4 = N3.frac (34544403190902836567529793787933229060192670503125692038752509394562484865096957795841) (3032508136285503510950645873469848703381797567664089726946216074849920142792651718015951372787201) := rfl
  have hBridge3 : q11EdgeS000G036082F03LogY = N3.frac (49237638081) (1148749265857) := rfl
  have hInt4 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49237638081 : Int) * (49237638081 : Int) * (1319624875806996465944449 : Int) = (2424345003795541362561 : Int) * 1148749265857 * 1148749265857 := rfl
  have hBridge8 : (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogY) = N3.frac (2424345003795541362561) (1319624875806996465944449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F03LogY ^ 2) = (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogY) := pow_two q11EdgeS000G036082F03LogY
  have hBridge10 : (q11EdgeS000G036082F03LogY ^ 2) = N3.frac (2424345003795541362561) (1319624875806996465944449) := hBridge9.trans hBridge8
  have hInt11 : (3032508136285503510950645873469848703381797567664089726946216074849920142792651718015951372787201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4001773172729463883880496032835882426239948424770697768420938567568010008247422960747232471675815215104490662321964197249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34544403190902836567529793787933229060192670503125692038752509394562484865096957795841 : Int) * (2424345003795541362561 : Int) * (4001773172729463883880496032835882426239948424770697768420938567568010008247422960747232471675815215104490662321964197249 : Int) = (83747551284964048474363926426088914009748241478112465952308454958373356892369131116882196608802260398908801 : Int) * 3032508136285503510950645873469848703381797567664089726946216074849920142792651718015951372787201 * 1319624875806996465944449 := rfl
  have hBridge15 : (q11EdgeS000G036082F03LogP4 * (q11EdgeS000G036082F03LogY ^ 2)) = N3.frac (83747551284964048474363926426088914009748241478112465952308454958373356892369131116882196608802260398908801) (4001773172729463883880496032835882426239948424770697768420938567568010008247422960747232471675815215104490662321964197249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4001773172729463883880496032835882426239948424770697768420938567568010008247422960747232471675815215104490662321964197249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4001773172729463883880496032835882426239948424770697768420938567568010008247422960747232471675815215104490662321964197249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83747551284964048474363926426088914009748241478112465952308454958373356892369131116882196608802260398908801 : Int) * 4001773172729463883880496032835882426239948424770697768420938567568010008247422960747232471675815215104490662321964197249 = (83747551284964048474363926426088914009748241478112465952308454958373356892369131116882196608802260398908801 : Int) * 4001773172729463883880496032835882426239948424770697768420938567568010008247422960747232471675815215104490662321964197249 := rfl
  have hBridge19 : (q11EdgeS000G036082F03LogP4 * (q11EdgeS000G036082F03LogY ^ 2)) = q11EdgeS000G036082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F03LogY ^ 2) 4 q11EdgeS000G036082F03LogP4 q11EdgeS000G036082F03LogP5 q11EdgeS000G036082F03LogP4_exact hBridge19
theorem q11EdgeS000G036082F03LogP6_exact : (q11EdgeS000G036082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G036082F03LogP6 := by
  have hBridge1 : q11EdgeS000G036082F03LogP6 = N3.frac (203032957537813461013861484149742638820026572224951168765557886915082209491295748732980041480313432253488582081036041945114799361) (5280839426070888994486796519116947458853720300891556888467424589134961053829189226589527215993259424785720067429579787758741869450822488912620801) := rfl
  have hBridge2 : q11EdgeS000G036082F03LogP5 = N3.frac (83747551284964048474363926426088914009748241478112465952308454958373356892369131116882196608802260398908801) (4001773172729463883880496032835882426239948424770697768420938567568010008247422960747232471675815215104490662321964197249) := rfl
  have hBridge3 : q11EdgeS000G036082F03LogY = N3.frac (49237638081) (1148749265857) := rfl
  have hInt4 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49237638081 : Int) * (49237638081 : Int) * (1319624875806996465944449 : Int) = (2424345003795541362561 : Int) * 1148749265857 * 1148749265857 := rfl
  have hBridge8 : (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogY) = N3.frac (2424345003795541362561) (1319624875806996465944449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F03LogY ^ 2) = (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogY) := pow_two q11EdgeS000G036082F03LogY
  have hBridge10 : (q11EdgeS000G036082F03LogY ^ 2) = N3.frac (2424345003795541362561) (1319624875806996465944449) := hBridge9.trans hBridge8
  have hInt11 : (4001773172729463883880496032835882426239948424770697768420938567568010008247422960747232471675815215104490662321964197249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5280839426070888994486796519116947458853720300891556888467424589134961053829189226589527215993259424785720067429579787758741869450822488912620801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83747551284964048474363926426088914009748241478112465952308454958373356892369131116882196608802260398908801 : Int) * (2424345003795541362561 : Int) * (5280839426070888994486796519116947458853720300891556888467424589134961053829189226589527215993259424785720067429579787758741869450822488912620801 : Int) = (203032957537813461013861484149742638820026572224951168765557886915082209491295748732980041480313432253488582081036041945114799361 : Int) * 4001773172729463883880496032835882426239948424770697768420938567568010008247422960747232471675815215104490662321964197249 * 1319624875806996465944449 := rfl
  have hBridge15 : (q11EdgeS000G036082F03LogP5 * (q11EdgeS000G036082F03LogY ^ 2)) = N3.frac (203032957537813461013861484149742638820026572224951168765557886915082209491295748732980041480313432253488582081036041945114799361) (5280839426070888994486796519116947458853720300891556888467424589134961053829189226589527215993259424785720067429579787758741869450822488912620801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5280839426070888994486796519116947458853720300891556888467424589134961053829189226589527215993259424785720067429579787758741869450822488912620801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5280839426070888994486796519116947458853720300891556888467424589134961053829189226589527215993259424785720067429579787758741869450822488912620801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (203032957537813461013861484149742638820026572224951168765557886915082209491295748732980041480313432253488582081036041945114799361 : Int) * 5280839426070888994486796519116947458853720300891556888467424589134961053829189226589527215993259424785720067429579787758741869450822488912620801 = (203032957537813461013861484149742638820026572224951168765557886915082209491295748732980041480313432253488582081036041945114799361 : Int) * 5280839426070888994486796519116947458853720300891556888467424589134961053829189226589527215993259424785720067429579787758741869450822488912620801 := rfl
  have hBridge19 : (q11EdgeS000G036082F03LogP5 * (q11EdgeS000G036082F03LogY ^ 2)) = q11EdgeS000G036082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F03LogY ^ 2) 5 q11EdgeS000G036082F03LogP5 q11EdgeS000G036082F03LogP6 q11EdgeS000G036082F03LogP5_exact hBridge19
def q11EdgeS000G036082F03LogPositive : QI := ⟨((3904929140803 : Rat) / 1099511627776), ((3904929140805 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G036082F03LogPositive_exact : logPos q11EdgeS000G036082F03LogArgument q11EdgeS000G036082F03LogK = q11EdgeS000G036082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G036082F03LogArgument q11EdgeS000G036082F03LogK q11EdgeS000G036082F03LogDown q11EdgeS000G036082F03LogUp q11EdgeS000G036082F03LogY q11EdgeS000G036082F03LogH0 q11EdgeS000G036082F03LogP6 q11EdgeS000G036082F03LogPositive
    q11EdgeS000G036082F03LogDown_exact q11EdgeS000G036082F03LogUp_exact q11EdgeS000G036082F03LogY_exact q11EdgeS000G036082F03LogH0_exact q11EdgeS000G036082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F03LogDown = N3.frac (598993451969) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G036082F03LogUp = N3.frac (1197986903939) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G036082F03LogY = N3.frac (49237638081) (1148749265857) := rfl
  have hBridge7 : q11EdgeS000G036082F03LogH0 = N3.frac (1541627199758863361499212550701872027937874058028274468024710550842594569188106637557944334709579282613364350958639218086668) (1540682671500843595293990972641814734102380143536718640842061348513683853175257839887684501595188857815228904993956215940865) := rfl
  have hBridge8 : q11EdgeS000G036082F03LogP6 = N3.frac (203032957537813461013861484149742638820026572224951168765557886915082209491295748732980041480313432253488582081036041945114799361) (5280839426070888994486796519116947458853720300891556888467424589134961053829189226589527215993259424785720067429579787758741869450822488912620801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (598993451969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 598993451968 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G036082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1148749265857 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1148749265856 rfl
  have hInt15 : (0 : Int) * 1148749265857 ≤ (49237638081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49237638081 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G036082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1540682671500843595293990972641814734102380143536718640842061348513683853175257839887684501595188857815228904993956215940865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1769858087805195576450152549905870047620314851764139822190084830391649744453672421927661222543110145818510561566213204084070429275546305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49237638081 : Int) * (1541627199758863361499212550701872027937874058028274468024710550842594569188106637557944334709579282613364350958639218086668 : Int) * (1769858087805195576450152549905870047620314851764139822190084830391649744453672421927661222543110145818510561566213204084070429275546305 : Int) = (75906082117552404665429297137951637440782563621754970721533505067169820996700108629711904818774590961092449766288943220404188275204108 : Int) * 1148749265857 * 1540682671500843595293990972641814734102380143536718640842061348513683853175257839887684501595188857815228904993956215940865 := rfl
  have hBridge21 : (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogH0) = N3.frac (75906082117552404665429297137951637440782563621754970721533505067169820996700108629711904818774590961092449766288943220404188275204108) (1769858087805195576450152549905870047620314851764139822190084830391649744453672421927661222543110145818510561566213204084070429275546305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1769858087805195576450152549905870047620314851764139822190084830391649744453672421927661222543110145818510561566213204084070429275546305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1769858087805195576450152549905870047620314851764139822190084830391649744453672421927661222543110145818510561566213204084070429275546305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (75906082117552404665429297137951637440782563621754970721533505067169820996700108629711904818774590961092449766288943220404188275204108 : Int) * (1769858087805195576450152549905870047620314851764139822190084830391649744453672421927661222543110145818510561566213204084070429275546305 : Int) = (151812164235104809330858594275903274881565127243509941443067010134339641993400217259423809637549181922184899532577886440808376550408216 : Int) * 1 * 1769858087805195576450152549905870047620314851764139822190084830391649744453672421927661222543110145818510561566213204084070429275546305 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogH0)) = N3.frac (151812164235104809330858594275903274881565127243509941443067010134339641993400217259423809637549181922184899532577886440808376550408216) (1769858087805195576450152549905870047620314851764139822190084830391649744453672421927661222543110145818510561566213204084070429275546305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5280839426070888994486796519116947458853720300891556888467424589134961053829189226589527215993259424785720067429579787758741869450822488912620801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6066360413807634958456048421815336459285052910402393118196705226628296369278568182722253013256977833283142036996842318233860597965600069903198667370577291457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49237638081 : Int) * (203032957537813461013861484149742638820026572224951168765557886915082209491295748732980041480313432253488582081036041945114799361 : Int) * (6066360413807634958456048421815336459285052910402393118196705226628296369278568182722253013256977833283142036996842318233860597965600069903198667370577291457 : Int) = (9996863281761900065490515080830546059514369258015152565576490773979943411294243195848385591004040263740183054171914446810297756933848066241 : Int) * 1148749265857 * 5280839426070888994486796519116947458853720300891556888467424589134961053829189226589527215993259424785720067429579787758741869450822488912620801 := rfl
  have hBridge31 : (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogP6) = N3.frac (9996863281761900065490515080830546059514369258015152565576490773979943411294243195848385591004040263740183054171914446810297756933848066241) (6066360413807634958456048421815336459285052910402393118196705226628296369278568182722253013256977833283142036996842318233860597965600069903198667370577291457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1148749265857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (49237638081 : Int) * (49237638081 : Int) * (1319624875806996465944449 : Int) = (2424345003795541362561 : Int) * 1148749265857 * 1148749265857 := rfl
  have hBridge36 : (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogY) = N3.frac (2424345003795541362561) (1319624875806996465944449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G036082F03LogY ^ 2) = (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogY) := pow_two q11EdgeS000G036082F03LogY
  have hBridge38 : (q11EdgeS000G036082F03LogY ^ 2) = N3.frac (2424345003795541362561) (1319624875806996465944449) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1319624875806996465944449 - (2424345003795541362561 : Int) * 1) * (1319624875806996465944449 : Int) = (1317200530803200924581888 : Int) * 1 * 1319624875806996465944449 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G036082F03LogY ^ 2)) = N3.frac (1317200530803200924581888) (1319624875806996465944449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6066360413807634958456048421815336459285052910402393118196705226628296369278568182722253013256977833283142036996842318233860597965600069903198667370577291457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1319624875806996465944449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6055215617411277409240680154075657892081509775955283660157027020905051385018811202664906064884432533186384488114237294535892312594918754178723809691103657984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1317200530803200924581888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (9996863281761900065490515080830546059514369258015152565576490773979943411294243195848385591004040263740183054171914446810297756933848066241 : Int) * 1319624875806996465944449 * (6055215617411277409240680154075657892081509775955283660157027020905051385018811202664906064884432533186384488114237294535892312594918754178723809691103657984 : Int) = (9996863281761900065490515080830546059514369258015152565576490773979943411294243195848385591004040263740183054171914446810297756933848066241 : Int) * 6066360413807634958456048421815336459285052910402393118196705226628296369278568182722253013256977833283142036996842318233860597965600069903198667370577291457 * (1317200530803200924581888 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogP6) / ((1 : Rat) - (q11EdgeS000G036082F03LogY ^ 2))) = N3.frac (9996863281761900065490515080830546059514369258015152565576490773979943411294243195848385591004040263740183054171914446810297756933848066241) (6055215617411277409240680154075657892081509775955283660157027020905051385018811202664906064884432533186384488114237294535892312594918754178723809691103657984) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6055215617411277409240680154075657892081509775955283660157027020905051385018811202664906064884432533186384488114237294535892312594918754178723809691103657984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3027607808705638704620340077037828946040754887977641830078513510452525692509405601332453032442216266593192244057118647267946156297459377089361904845551828992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (9996863281761900065490515080830546059514369258015152565576490773979943411294243195848385591004040263740183054171914446810297756933848066241 : Int) * (3027607808705638704620340077037828946040754887977641830078513510452525692509405601332453032442216266593192244057118647267946156297459377089361904845551828992 : Int) = (9996863281761900065490515080830546059514369258015152565576490773979943411294243195848385591004040263740183054171914446810297756933848066241 : Int) * 1 * 6055215617411277409240680154075657892081509775955283660157027020905051385018811202664906064884432533186384488114237294535892312594918754178723809691103657984 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogP6) / ((1 : Rat) - (q11EdgeS000G036082F03LogY ^ 2)))) = N3.frac (9996863281761900065490515080830546059514369258015152565576490773979943411294243195848385591004040263740183054171914446810297756933848066241) (3027607808705638704620340077037828946040754887977641830078513510452525692509405601332453032442216266593192244057118647267946156297459377089361904845551828992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G036082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G036082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G036082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G036082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1197986903939 : Int) * 549755813888 - (598993451969 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G036082F03LogUp - q11EdgeS000G036082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1197986903938 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (598993451969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1197986903938 : Int) = (1 : Int) * 1099511627776 * (598993451969 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G036082F03LogUp - q11EdgeS000G036082F03LogDown) / q11EdgeS000G036082F03LogDown) = N3.frac (1) (1197986903938) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1769858087805195576450152549905870047620314851764139822190084830391649744453672421927661222543110145818510561566213204084070429275546305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3027607808705638704620340077037828946040754887977641830078513510452525692509405601332453032442216266593192244057118647267946156297459377089361904845551828992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (105966273304697354661711902696324013111426421079217464052747972865838399237829196046635856135477569330761728541999152654378115470411078198127666669594314014720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((151812164235104809330858594275903274881565127243509941443067010134339641993400217259423809637549181922184899532577886440808376550408216 : Int) * 3027607808705638704620340077037828946040754887977641830078513510452525692509405601332453032442216266593192244057118647267946156297459377089361904845551828992 - (9996863281761900065490515080830546059514369258015152565576490773979943411294243195848385591004040263740183054171914446810297756933848066241 : Int) * 1769858087805195576450152549905870047620314851764139822190084830391649744453672421927661222543110145818510561566213204084070429275546305) * (105966273304697354661711902696324013111426421079217464052747972865838399237829196046635856135477569330761728541999152654378115470411078198127666669594314014720 : Int) = (9089411968766489201590216886019900972849905800939280622066428574296768221820975803802302038975329397947394232132480317269168582668190469323732883795114044829 : Int) * 1769858087805195576450152549905870047620314851764139822190084830391649744453672421927661222543110145818510561566213204084070429275546305 * 3027607808705638704620340077037828946040754887977641830078513510452525692509405601332453032442216266593192244057118647267946156297459377089361904845551828992 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogP6) / ((1 : Rat) - (q11EdgeS000G036082F03LogY ^ 2))))) = N3.frac (9089411968766489201590216886019900972849905800939280622066428574296768221820975803802302038975329397947394232132480317269168582668190469323732883795114044829) (105966273304697354661711902696324013111426421079217464052747972865838399237829196046635856135477569330761728541999152654378115470411078198127666669594314014720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G036082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (105966273304697354661711902696324013111426421079217464052747972865838399237829196046635856135477569330761728541999152654378115470411078198127666669594314014720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2021146265119502156481016210485916387775925084671353608183822114292877182728370591099469301900435816397890635337813428008615788849088252985528310195814400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((9089411968766489201590216886019900972849905800939280622066428574296768221820975803802302038975329397947394232132480317269168582668190469323732883795114044829 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 105966273304697354661711902696324013111426421079217464052747972865838399237829196046635856135477569330761728541999152654378115470411078198127666669594314014720) * (2021146265119502156481016210485916387775925084671353608183822114292877182728370591099469301900435816397890635337813428008615788849088252985528310195814400000000000000000000 : Int) = (7178125950751196639147629745406057831501310045137866038204027970769672096944909516572904465362254013077558867188946341798497669350721465535078592167233701293723350185036649 : Int) * 105966273304697354661711902696324013111426421079217464052747972865838399237829196046635856135477569330761728541999152654378115470411078198127666669594314014720 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogP6) / ((1 : Rat) - (q11EdgeS000G036082F03LogY ^ 2))))) + ((q11EdgeS000G036082F03LogK : Rat) * L2.lo)) = N3.frac (7178125950751196639147629745406057831501310045137866038204027970769672096944909516572904465362254013077558867188946341798497669350721465535078592167233701293723350185036649) (2021146265119502156481016210485916387775925084671353608183822114292877182728370591099469301900435816397890635337813428008615788849088252985528310195814400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1769858087805195576450152549905870047620314851764139822190084830391649744453672421927661222543110145818510561566213204084070429275546305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3027607808705638704620340077037828946040754887977641830078513510452525692509405601332453032442216266593192244057118647267946156297459377089361904845551828992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (105966273304697354661711902696324013111426421079217464052747972865838399237829196046635856135477569330761728541999152654378115470411078198127666669594314014720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((151812164235104809330858594275903274881565127243509941443067010134339641993400217259423809637549181922184899532577886440808376550408216 : Int) * 3027607808705638704620340077037828946040754887977641830078513510452525692509405601332453032442216266593192244057118647267946156297459377089361904845551828992 + (9996863281761900065490515080830546059514369258015152565576490773979943411294243195848385591004040263740183054171914446810297756933848066241 : Int) * 1769858087805195576450152549905870047620314851764139822190084830391649744453672421927661222543110145818510561566213204084070429275546305) * (105966273304697354661711902696324013111426421079217464052747972865838399237829196046635856135477569330761728541999152654378115470411078198127666669594314014720 : Int) = (9089411968766489901370646609352905557185961459077504788072276635357447812175329982398340829572353107334385602415298779081982374702201746044575869164478681699 : Int) * 1769858087805195576450152549905870047620314851764139822190084830391649744453672421927661222543110145818510561566213204084070429275546305 * 3027607808705638704620340077037828946040754887977641830078513510452525692509405601332453032442216266593192244057118647267946156297459377089361904845551828992 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogP6) / ((1 : Rat) - (q11EdgeS000G036082F03LogY ^ 2))))) = N3.frac (9089411968766489901370646609352905557185961459077504788072276635357447812175329982398340829572353107334385602415298779081982374702201746044575869164478681699) (105966273304697354661711902696324013111426421079217464052747972865838399237829196046635856135477569330761728541999152654378115470411078198127666669594314014720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (105966273304697354661711902696324013111426421079217464052747972865838399237829196046635856135477569330761728541999152654378115470411078198127666669594314014720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1197986903938 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (105966273304697354661711902696324013111426421079217464052747972865838399237829196046635856135477569330761728541999152654378115470411078198127666669594314014720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((9089411968766489901370646609352905557185961459077504788072276635357447812175329982398340829572353107334385602415298779081982374702201746044575869164478681699 : Int) * 1197986903938 + (1 : Int) * 105966273304697354661711902696324013111426421079217464052747972865838399237829196046635856135477569330761728541999152654378115470411078198127666669594314014720) * (105966273304697354661711902696324013111426421079217464052747972865838399237829196046635856135477569330761728541999152654378115470411078198127666669594314014720 : Int) = (9089411968854943517145883396782575642725530561424620016157222886317478874773123059040264092865751428539796930722688382146505781248871780992056914720942871139 : Int) * 105966273304697354661711902696324013111426421079217464052747972865838399237829196046635856135477569330761728541999152654378115470411078198127666669594314014720 * 1197986903938 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogP6) / ((1 : Rat) - (q11EdgeS000G036082F03LogY ^ 2))))) + ((q11EdgeS000G036082F03LogUp - q11EdgeS000G036082F03LogDown) / q11EdgeS000G036082F03LogDown)) = N3.frac (9089411968854943517145883396782575642725530561424620016157222886317478874773123059040264092865751428539796930722688382146505781248871780992056914720942871139) (105966273304697354661711902696324013111426421079217464052747972865838399237829196046635856135477569330761728541999152654378115470411078198127666669594314014720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G036082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (105966273304697354661711902696324013111426421079217464052747972865838399237829196046635856135477569330761728541999152654378115470411078198127666669594314014720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2021146265119502156481016210485916387775925084671353608183822114292877182728370591099469301900435816397890635337813428008615788849088252985528310195814400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((9089411968854943517145883396782575642725530561424620016157222886317478874773123059040264092865751428539796930722688382146505781248871780992056914720942871139 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 105966273304697354661711902696324013111426421079217464052747972865838399237829196046635856135477569330761728541999152654378115470411078198127666669594314014720) * (2021146265119502156481016210485916387775925084671353608183822114292877182728370591099469301900435816397890635337813428008615788849088252985528310195814400000000000000000000 : Int) = (7178125950752883771336150136437059140766145102853605468815598832918277404966757949487011865304262375100446707064503209617924126589694645827975141549975328363208792028984471 : Int) * 105966273304697354661711902696324013111426421079217464052747972865838399237829196046635856135477569330761728541999152654378115470411078198127666669594314014720 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogP6) / ((1 : Rat) - (q11EdgeS000G036082F03LogY ^ 2))))) + ((q11EdgeS000G036082F03LogUp - q11EdgeS000G036082F03LogDown) / q11EdgeS000G036082F03LogDown)) + ((q11EdgeS000G036082F03LogK : Rat) * L2.hi)) = N3.frac (7178125950752883771336150136437059140766145102853605468815598832918277404966757949487011865304262375100446707064503209617924126589694645827975141549975328363208792028984471) (2021146265119502156481016210485916387775925084671353608183822114292877182728370591099469301900435816397890635337813428008615788849088252985528310195814400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2021146265119502156481016210485916387775925084671353608183822114292877182728370591099469301900435816397890635337813428008615788849088252985528310195814400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3904929140803 : Int) * 2021146265119502156481016210485916387775925084671353608183822114292877182728370591099469301900435816397890635337813428008615788849088252985528310195814400000000000000000000 ≤ (7178125950751196639147629745406057831501310045137866038204027970769672096944909516572904465362254013077558867188946341798497669350721465535078592167233701293723350185036649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1305822662550577750486625155257624631791251168492599690520551831365335529883537507247871849432204368133410534786492187343723649759181775911580841612154653769716740206362624 rfl
  have hInt114 : (7178125950751196639147629745406057831501310045137866038204027970769672096944909516572904465362254013077558867188946341798497669350721465535078592167233701293723350185036649 : Int) * 1099511627776 < ((3904929140803 : Int)+1) * 2021146265119502156481016210485916387775925084671353608183822114292877182728370591099469301900435816397890635337813428008615788849088252985528310195814400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 715323602568924405994391055228291755984673916178753917663270282927541652844833083851597452468231448264480100551321240664892139089906477073947468583659746230283259793637375 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogP6) / ((1 : Rat) - (q11EdgeS000G036082F03LogY ^ 2))))) + ((q11EdgeS000G036082F03LogK : Rat) * L2.lo))) = N3.frac (3904929140803) 1099511627776 := root129_rdn_cert (3904929140803 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2021146265119502156481016210485916387775925084671353608183822114292877182728370591099469301900435816397890635337813428008615788849088252985528310195814400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3904929140805 : Int)-1) * 2021146265119502156481016210485916387775925084671353608183822114292877182728370591099469301900435816397890635337813428008615788849088252985528310195814400000000000000000000 < (7178125950752883771336150136437059140766145102853605468815598832918277404966757949487011865304262375100446707064503209617924126589694645827975141549975328363208792028984471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1139697856304416037469889373737692429198895731016927903721456748328899392900129420473064677920677541585492910042334392879367951560302984717866952221023074343369481436266495 rfl
  have hInt118 : (7178125950752883771336150136437059140766145102853605468815598832918277404966757949487011865304262375100446707064503209617924126589694645827975141549975328363208792028984471 : Int) * 1099511627776 ≤ (3904929140805 : Int) * 2021146265119502156481016210485916387775925084671353608183822114292877182728370591099469301900435816397890635337813428008615788849088252985528310195814400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 881448408815086119011126836748223958577029353654425704462365365963977789828241170626404623979758274812397725295479035129247837288785268267661357974791325656630518563733504 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogP6) / ((1 : Rat) - (q11EdgeS000G036082F03LogY ^ 2))))) + ((q11EdgeS000G036082F03LogUp - q11EdgeS000G036082F03LogDown) / q11EdgeS000G036082F03LogDown)) + ((q11EdgeS000G036082F03LogK : Rat) * L2.hi))) = N3.frac (3904929140805) 1099511627776 := root129_rup_cert (3904929140805 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G036082F03LogPositive.lo = N3.frac (3904929140803) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G036082F03LogPositive.hi = N3.frac (3904929140805) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3904929140803 : Int) * 1099511627776 = (3904929140803 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogP6) / ((1 : Rat) - (q11EdgeS000G036082F03LogY ^ 2))))) + ((q11EdgeS000G036082F03LogK : Rat) * L2.lo))) = q11EdgeS000G036082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3904929140805 : Int) * 1099511627776 = (3904929140805 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G036082F03LogY * q11EdgeS000G036082F03LogP6) / ((1 : Rat) - (q11EdgeS000G036082F03LogY ^ 2))))) + ((q11EdgeS000G036082F03LogUp - q11EdgeS000G036082F03LogDown) / q11EdgeS000G036082F03LogDown)) + ((q11EdgeS000G036082F03LogK : Rat) * L2.hi))) = q11EdgeS000G036082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G036082F03LogValue : QI := ⟨((3904929140803 : Rat) / 1099511627776), ((3904929140805 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G036082F03LogValue_exact : logI q11EdgeS000G036082F03LogArgument = q11EdgeS000G036082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G036082F03LogArgument q11EdgeS000G036082F03LogK q11EdgeS000G036082F03LogPositive q11EdgeS000G036082F03LogValue q11EdgeS000G036082F03LogK_exact q11EdgeS000G036082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F03LogArgument = N3.frac (1396828348245500187851146330967237145745401) (40062755638585110169598444740410025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40062755638585110169598444740410025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40062755638585110169598444740410024999999 rfl
  have hInt7 : (0 : Int) * 40062755638585110169598444740410025000000 < (1396828348245500187851146330967237145745401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1396828348245500187851146330967237145745400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G036082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082F03LogPositive.lo = N3.frac (3904929140803) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G036082F03LogPositive.hi = N3.frac (3904929140805) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G036082F03LogValue.lo = N3.frac (3904929140803) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G036082F03LogValue.hi = N3.frac (3904929140805) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3904929140803 : Int) * 1099511627776 = (3904929140803 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G036082F03LogPositive.lo = q11EdgeS000G036082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3904929140805 : Int) * 1099511627776 = (3904929140805 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G036082F03LogPositive.hi = q11EdgeS000G036082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G036082F03AtanMagnitude : Rat := ((393935113708449742567 : Rat) / 4275042990000000000)
def q11EdgeS000G036082F03AtanReduced : Rat := ((4275042990000000000 : Rat) / 393935113708449742567)
def q11EdgeS000G036082F03AtanRatio : Rat := ((4275042990000000000 : Rat) / 393935113708449742567)
def q11EdgeS000G036082F03AtanDown : Rat := ((11932065239 : Rat) / 1099511627776)
def q11EdgeS000G036082F03AtanUp : Rat := ((1491508155 : Rat) / 137438953472)
def q11EdgeS000G036082F03AtanIndex : Nat := 0
theorem q11EdgeS000G036082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G036082F03AtanArgument = q11EdgeS000G036082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G036082F03AtanArgument = N3.frac (393935113708449742567) (4275042990000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4275042990000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4275042989999999999 rfl
  have hInt5 : (0 : Int) * 4275042990000000000 ≤ (393935113708449742567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 393935113708449742567 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G036082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G036082F03AtanMagnitude = N3.frac (393935113708449742567) (4275042990000000000) := rfl
  have hInt8 : (4275042990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4275042990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (393935113708449742567 : Int) * 4275042990000000000 = (393935113708449742567 : Int) * 4275042990000000000 := rfl
  have hBridge11 : q11EdgeS000G036082F03AtanArgument = q11EdgeS000G036082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G036082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G036082F03AtanMagnitude = q11EdgeS000G036082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G036082F03AtanMagnitude = N3.frac (393935113708449742567) (4275042990000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4275042990000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4275042989999999999 rfl
  have hInt5 : (1 : Int) * 4275042990000000000 < (393935113708449742567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389660070718449742566 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G036082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4275042990000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (393935113708449742567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (393935113708449742567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4275042990000000000 * (393935113708449742567 : Int) = (4275042990000000000 : Int) * 1 * (393935113708449742567 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G036082F03AtanMagnitude) = N3.frac (4275042990000000000) (393935113708449742567) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G036082F03AtanReduced = N3.frac (4275042990000000000) (393935113708449742567) := rfl
  have hInt14 : (393935113708449742567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (393935113708449742567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4275042990000000000 : Int) * 393935113708449742567 = (4275042990000000000 : Int) * 393935113708449742567 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G036082F03AtanMagnitude) = q11EdgeS000G036082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G036082F03AtanIndex_exact : atIdx q11EdgeS000G036082F03AtanReduced = q11EdgeS000G036082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G036082F03AtanReduced = N3.frac (4275042990000000000) (393935113708449742567) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (393935113708449742567 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393935113708449742566 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4275042990000000000 : Int) * 8 < (1 : Int) * 393935113708449742567 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359734769788449742566 rfl
  have hBridge13 : q11EdgeS000G036082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G036082F03AtanIndex]
theorem q11EdgeS000G036082F03AtanRatio_exact : (q11EdgeS000G036082F03AtanReduced - (q11EdgeS000G036082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G036082F03AtanReduced * ((q11EdgeS000G036082F03AtanIndex : Rat) / 4)) = q11EdgeS000G036082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G036082F03AtanReduced = N3.frac (4275042990000000000) (393935113708449742567) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G036082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G036082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G036082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G036082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (393935113708449742567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (393935113708449742567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4275042990000000000 : Int) * 1 - (0 : Int) * 393935113708449742567) * (393935113708449742567 : Int) = (4275042990000000000 : Int) * 393935113708449742567 * 1 := rfl
  have hBridge16 : (q11EdgeS000G036082F03AtanReduced - ((q11EdgeS000G036082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (4275042990000000000) (393935113708449742567) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (393935113708449742567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4275042990000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 393935113708449742567 * 1 := rfl
  have hBridge22 : (q11EdgeS000G036082F03AtanReduced * ((q11EdgeS000G036082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G036082F03AtanReduced * ((q11EdgeS000G036082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (393935113708449742567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (393935113708449742567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4275042990000000000 : Int) * 1 * (393935113708449742567 : Int) = (4275042990000000000 : Int) * 393935113708449742567 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082F03AtanReduced - ((q11EdgeS000G036082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082F03AtanReduced * ((q11EdgeS000G036082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4275042990000000000) (393935113708449742567) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G036082F03AtanRatio = N3.frac (4275042990000000000) (393935113708449742567) := rfl
  have hInt35 : (393935113708449742567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (393935113708449742567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4275042990000000000 : Int) * 393935113708449742567 = (4275042990000000000 : Int) * 393935113708449742567 := rfl
  have hBridge38 : ((q11EdgeS000G036082F03AtanReduced - ((q11EdgeS000G036082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082F03AtanReduced * ((q11EdgeS000G036082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G036082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G036082F03AtanDown_exact : rdn q11EdgeS000G036082F03AtanRatio = q11EdgeS000G036082F03AtanDown := by
  have hBridge1 : q11EdgeS000G036082F03AtanRatio = N3.frac (4275042990000000000) (393935113708449742567) := rfl
  have hInt2 : 0 < (393935113708449742567 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (11932065239 : Int) * 393935113708449742567 ≤ (4275042990000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45172536377800671487 rfl
  have hInt4 : (4275042990000000000 : Int) * 1099511627776 < ((11932065239 : Int)+1) * 393935113708449742567 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348762577330649071079 rfl
  have hBridge5 : (rdn q11EdgeS000G036082F03AtanRatio) = N3.frac (11932065239) 1099511627776 := root129_rdn_cert (11932065239 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082F03AtanDown = N3.frac (11932065239) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11932065239 : Int) * 1099511627776 = (11932065239 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G036082F03AtanRatio) = q11EdgeS000G036082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G036082F03AtanUp_exact : rup q11EdgeS000G036082F03AtanRatio = q11EdgeS000G036082F03AtanUp := by
  have hBridge1 : q11EdgeS000G036082F03AtanRatio = N3.frac (4275042990000000000) (393935113708449742567) := rfl
  have hInt2 : 0 < (393935113708449742567 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((11932065240 : Int)-1) * 393935113708449742567 < (4275042990000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45172536377800671486 rfl
  have hInt4 : (4275042990000000000 : Int) * 1099511627776 ≤ (11932065240 : Int) * 393935113708449742567 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 348762577330649071080 rfl
  have hBridge5 : (rup q11EdgeS000G036082F03AtanRatio) = N3.frac (11932065240) 1099511627776 := root129_rup_cert (11932065240 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082F03AtanUp = N3.frac (1491508155) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11932065240 : Int) * 137438953472 = (1491508155 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G036082F03AtanRatio) = q11EdgeS000G036082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G036082F03AtanH0 : Rat := ((8947144606026350684275570821032725843715656750446466557861676631363046313871618517318088765362743895981212750994945083561173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G036082F03AtanH1 : Rat := ((2466890714643127125876985362285013097684009714530185937267854480846700039611163773841306270874386427 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G036082F03AtanH2 : Rat := ((1224322025676363840711511309912032679150063466723249548249022348331363184693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G036082F03AtanH3 : Rat := ((144675410146401145531647104158440839626734841373215 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G036082F03AtanH4 : Rat := ((13296902648133111152623847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G036082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082F03AtanP1 : Rat := ((142374180867752127121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G036082F03AtanP2 : Rat := ((20270407377763395837210025683020143748641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G036082F03AtanP3 : Rat := ((2885982646264702836001589427590249318162659118754418502992561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G036082F03AtanP4 : Rat := ((410889415260484709349889164611171566997311349686550305513167418464215311789346881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G036082F03AtanP5 : Rat := ((58500043924941161000018287738262330327491109758107543354606174620182955205967762743276564655076859601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G036082F03AtanP6 : Rat := ((8328895834541016898165209824272350610043047451087318872741203855920595717330914965174938199815243943299932770512421338721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G036082F03AtanH6_exact : hsum (-q11EdgeS000G036082F03AtanDown ^ 2) 6 0 = q11EdgeS000G036082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G036082F03AtanDown = N3.frac (11932065239) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11932065239 : Int) * (11932065239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (142374180867752127121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanDown) = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F03AtanDown ^ 2) = (q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanDown) := pow_two q11EdgeS000G036082F03AtanDown
  have hBridge8 : (q11EdgeS000G036082F03AtanDown ^ 2) = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F03AtanDown ^ 2)) = N3.frac (-142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G036082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G036082F03AtanH5_exact : hsum (-q11EdgeS000G036082F03AtanDown ^ 2) 5 1 = q11EdgeS000G036082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G036082F03AtanDown = N3.frac (11932065239) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11932065239 : Int) * (11932065239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (142374180867752127121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanDown) = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F03AtanDown ^ 2) = (q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanDown) := pow_two q11EdgeS000G036082F03AtanDown
  have hBridge8 : (q11EdgeS000G036082F03AtanDown ^ 2) = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F03AtanDown ^ 2)) = N3.frac (-142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-142374180867752127121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F03AtanDown ^ 2)) * q11EdgeS000G036082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082F03AtanDown ^ 2)) * q11EdgeS000G036082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082F03AtanDown ^ 2)) * q11EdgeS000G036082F03AtanH6)) = q11EdgeS000G036082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F03AtanDown ^ 2) 5 0 q11EdgeS000G036082F03AtanH6 q11EdgeS000G036082F03AtanH5 q11EdgeS000G036082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cf4bb0b7d120d6d8 : q11EdgeS000G036082F03AtanH4 = N3.frac (13296902648133111152623847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G036082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F03AtanH4_exact : hsum (-q11EdgeS000G036082F03AtanDown ^ 2) 4 2 = q11EdgeS000G036082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G036082F03AtanDown = N3.frac (11932065239) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11932065239 : Int) * (11932065239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (142374180867752127121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanDown) = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F03AtanDown ^ 2) = (q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanDown) := pow_two q11EdgeS000G036082F03AtanDown
  have hBridge8 : (q11EdgeS000G036082F03AtanDown ^ 2) = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F03AtanDown ^ 2)) = N3.frac (-142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F03AtanH4 = N3.frac (13296902648133111152623847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cf4bb0b7d120d6d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-142374180867752127121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-142374180867752127121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F03AtanDown ^ 2)) * q11EdgeS000G036082F03AtanH5) = N3.frac (-142374180867752127121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-142374180867752127121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296902648133111152623847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082F03AtanDown ^ 2)) * q11EdgeS000G036082F03AtanH5)) = N3.frac (13296902648133111152623847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296902648133111152623847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296902648133111152623847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082F03AtanDown ^ 2)) * q11EdgeS000G036082F03AtanH5)) = q11EdgeS000G036082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F03AtanDown ^ 2) 4 1 q11EdgeS000G036082F03AtanH5 q11EdgeS000G036082F03AtanH4 q11EdgeS000G036082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5770425c6a21f2ea : q11EdgeS000G036082F03AtanH3 = N3.frac (144675410146401145531647104158440839626734841373215) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G036082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F03AtanH3_exact : hsum (-q11EdgeS000G036082F03AtanDown ^ 2) 3 3 = q11EdgeS000G036082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G036082F03AtanDown = N3.frac (11932065239) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11932065239 : Int) * (11932065239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (142374180867752127121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanDown) = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F03AtanDown ^ 2) = (q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanDown) := pow_two q11EdgeS000G036082F03AtanDown
  have hBridge8 : (q11EdgeS000G036082F03AtanDown ^ 2) = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F03AtanDown ^ 2)) = N3.frac (-142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F03AtanH3 = N3.frac (144675410146401145531647104158440839626734841373215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5770425c6a21f2ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F03AtanH4 = N3.frac (13296902648133111152623847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cf4bb0b7d120d6d8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-142374180867752127121 : Int) * (13296902648133111152623847 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1893135622606195788242040067311331314640054487 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F03AtanDown ^ 2)) * q11EdgeS000G036082F03AtanH4) = N3.frac (-1893135622606195788242040067311331314640054487) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1893135622606195788242040067311331314640054487 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144675410146401145531647104158440839626734841373215 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082F03AtanDown ^ 2)) * q11EdgeS000G036082F03AtanH4)) = N3.frac (144675410146401145531647104158440839626734841373215) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144675410146401145531647104158440839626734841373215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144675410146401145531647104158440839626734841373215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082F03AtanDown ^ 2)) * q11EdgeS000G036082F03AtanH4)) = q11EdgeS000G036082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F03AtanDown ^ 2) 3 2 q11EdgeS000G036082F03AtanH4 q11EdgeS000G036082F03AtanH3 q11EdgeS000G036082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a621e311ae48a969 : q11EdgeS000G036082F03AtanH2 = N3.frac (1224322025676363840711511309912032679150063466723249548249022348331363184693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G036082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F03AtanH2_exact : hsum (-q11EdgeS000G036082F03AtanDown ^ 2) 2 4 = q11EdgeS000G036082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G036082F03AtanDown = N3.frac (11932065239) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11932065239 : Int) * (11932065239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (142374180867752127121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanDown) = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F03AtanDown ^ 2) = (q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanDown) := pow_two q11EdgeS000G036082F03AtanDown
  have hBridge8 : (q11EdgeS000G036082F03AtanDown ^ 2) = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F03AtanDown ^ 2)) = N3.frac (-142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F03AtanH2 = N3.frac (1224322025676363840711511309912032679150063466723249548249022348331363184693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a621e311ae48a969
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F03AtanH3 = N3.frac (144675410146401145531647104158440839626734841373215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5770425c6a21f2ea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-142374180867752127121 : Int) * (144675410146401145531647104158440839626734841373215 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-20598043011299937942771620561970463676574762310877945850149832884464015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F03AtanDown ^ 2)) * q11EdgeS000G036082F03AtanH3) = N3.frac (-20598043011299937942771620561970463676574762310877945850149832884464015) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-20598043011299937942771620561970463676574762310877945850149832884464015 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224322025676363840711511309912032679150063466723249548249022348331363184693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082F03AtanDown ^ 2)) * q11EdgeS000G036082F03AtanH3)) = N3.frac (1224322025676363840711511309912032679150063466723249548249022348331363184693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224322025676363840711511309912032679150063466723249548249022348331363184693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224322025676363840711511309912032679150063466723249548249022348331363184693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082F03AtanDown ^ 2)) * q11EdgeS000G036082F03AtanH3)) = q11EdgeS000G036082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F03AtanDown ^ 2) 2 3 q11EdgeS000G036082F03AtanH3 q11EdgeS000G036082F03AtanH2 q11EdgeS000G036082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bd43fd862a002c29 : q11EdgeS000G036082F03AtanH1 = N3.frac (2466890714643127125876985362285013097684009714530185937267854480846700039611163773841306270874386427) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G036082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F03AtanH1_exact : hsum (-q11EdgeS000G036082F03AtanDown ^ 2) 1 5 = q11EdgeS000G036082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G036082F03AtanDown = N3.frac (11932065239) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11932065239 : Int) * (11932065239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (142374180867752127121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanDown) = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F03AtanDown ^ 2) = (q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanDown) := pow_two q11EdgeS000G036082F03AtanDown
  have hBridge8 : (q11EdgeS000G036082F03AtanDown ^ 2) = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F03AtanDown ^ 2)) = N3.frac (-142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F03AtanH1 = N3.frac (2466890714643127125876985362285013097684009714530185937267854480846700039611163773841306270874386427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bd43fd862a002c29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F03AtanH2 = N3.frac (1224322025676363840711511309912032679150063466723249548249022348331363184693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a621e311ae48a969
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-142374180867752127121 : Int) * (1224322025676363840711511309912032679150063466723249548249022348331363184693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-174311845524019289264708340819594682114008791748012020978576187963743665476061435214939537358853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F03AtanDown ^ 2)) * q11EdgeS000G036082F03AtanH2) = N3.frac (-174311845524019289264708340819594682114008791748012020978576187963743665476061435214939537358853) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-174311845524019289264708340819594682114008791748012020978576187963743665476061435214939537358853 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466890714643127125876985362285013097684009714530185937267854480846700039611163773841306270874386427 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082F03AtanDown ^ 2)) * q11EdgeS000G036082F03AtanH2)) = N3.frac (2466890714643127125876985362285013097684009714530185937267854480846700039611163773841306270874386427) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466890714643127125876985362285013097684009714530185937267854480846700039611163773841306270874386427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466890714643127125876985362285013097684009714530185937267854480846700039611163773841306270874386427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082F03AtanDown ^ 2)) * q11EdgeS000G036082F03AtanH2)) = q11EdgeS000G036082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F03AtanDown ^ 2) 1 4 q11EdgeS000G036082F03AtanH2 q11EdgeS000G036082F03AtanH1 q11EdgeS000G036082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d055c150a2b26ec0 : q11EdgeS000G036082F03AtanH0 = N3.frac (8947144606026350684275570821032725843715656750446466557861676631363046313871618517318088765362743895981212750994945083561173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G036082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F03AtanH0_exact : hsum (-q11EdgeS000G036082F03AtanDown ^ 2) 0 6 = q11EdgeS000G036082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G036082F03AtanDown = N3.frac (11932065239) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11932065239 : Int) * (11932065239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (142374180867752127121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanDown) = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082F03AtanDown ^ 2) = (q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanDown) := pow_two q11EdgeS000G036082F03AtanDown
  have hBridge8 : (q11EdgeS000G036082F03AtanDown ^ 2) = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082F03AtanDown ^ 2)) = N3.frac (-142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082F03AtanH0 = N3.frac (8947144606026350684275570821032725843715656750446466557861676631363046313871618517318088765362743895981212750994945083561173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d055c150a2b26ec0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082F03AtanH1 = N3.frac (2466890714643127125876985362285013097684009714530185937267854480846700039611163773841306270874386427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bd43fd862a002c29
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-142374180867752127121 : Int) * (2466890714643127125876985362285013097684009714530185937267854480846700039611163773841306270874386427 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-351221544787578882189109957710300836773821706792914096558039050297696416736222073632383752933689944191739890624980986667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082F03AtanDown ^ 2)) * q11EdgeS000G036082F03AtanH1) = N3.frac (-351221544787578882189109957710300836773821706792914096558039050297696416736222073632383752933689944191739890624980986667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-351221544787578882189109957710300836773821706792914096558039050297696416736222073632383752933689944191739890624980986667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947144606026350684275570821032725843715656750446466557861676631363046313871618517318088765362743895981212750994945083561173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082F03AtanDown ^ 2)) * q11EdgeS000G036082F03AtanH1)) = N3.frac (8947144606026350684275570821032725843715656750446466557861676631363046313871618517318088765362743895981212750994945083561173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947144606026350684275570821032725843715656750446466557861676631363046313871618517318088765362743895981212750994945083561173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947144606026350684275570821032725843715656750446466557861676631363046313871618517318088765362743895981212750994945083561173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082F03AtanDown ^ 2)) * q11EdgeS000G036082F03AtanH1)) = q11EdgeS000G036082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082F03AtanDown ^ 2) 0 5 q11EdgeS000G036082F03AtanH1 q11EdgeS000G036082F03AtanH0 q11EdgeS000G036082F03AtanH1_exact hBridge33
theorem q11EdgeS000G036082F03AtanP0_exact : (q11EdgeS000G036082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G036082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G036082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fb3be830963d33aa : q11EdgeS000G036082F03AtanP1 = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G036082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F03AtanP1_exact : (q11EdgeS000G036082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G036082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G036082F03AtanP1 = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fb3be830963d33aa
  have hBridge2 : q11EdgeS000G036082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082F03AtanDown = N3.frac (11932065239) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11932065239 : Int) * (11932065239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (142374180867752127121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanDown) = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F03AtanDown ^ 2) = (q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanDown) := pow_two q11EdgeS000G036082F03AtanDown
  have hBridge10 : (q11EdgeS000G036082F03AtanDown ^ 2) = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (142374180867752127121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (142374180867752127121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F03AtanP0 * (q11EdgeS000G036082F03AtanDown ^ 2)) = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142374180867752127121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (142374180867752127121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F03AtanP0 * (q11EdgeS000G036082F03AtanDown ^ 2)) = q11EdgeS000G036082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F03AtanDown ^ 2) 0 q11EdgeS000G036082F03AtanP0 q11EdgeS000G036082F03AtanP1 q11EdgeS000G036082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_caf4cb6a29258391 : q11EdgeS000G036082F03AtanP2 = N3.frac (20270407377763395837210025683020143748641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G036082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F03AtanP2_exact : (q11EdgeS000G036082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G036082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G036082F03AtanP2 = N3.frac (20270407377763395837210025683020143748641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_caf4cb6a29258391
  have hBridge2 : q11EdgeS000G036082F03AtanP1 = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fb3be830963d33aa
  have hBridge3 : q11EdgeS000G036082F03AtanDown = N3.frac (11932065239) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11932065239 : Int) * (11932065239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (142374180867752127121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanDown) = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F03AtanDown ^ 2) = (q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanDown) := pow_two q11EdgeS000G036082F03AtanDown
  have hBridge10 : (q11EdgeS000G036082F03AtanDown ^ 2) = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (142374180867752127121 : Int) * (142374180867752127121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (20270407377763395837210025683020143748641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F03AtanP1 * (q11EdgeS000G036082F03AtanDown ^ 2)) = N3.frac (20270407377763395837210025683020143748641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20270407377763395837210025683020143748641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (20270407377763395837210025683020143748641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F03AtanP1 * (q11EdgeS000G036082F03AtanDown ^ 2)) = q11EdgeS000G036082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F03AtanDown ^ 2) 1 q11EdgeS000G036082F03AtanP1 q11EdgeS000G036082F03AtanP2 q11EdgeS000G036082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6bc8ac07a6e758c8 : q11EdgeS000G036082F03AtanP3 = N3.frac (2885982646264702836001589427590249318162659118754418502992561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G036082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F03AtanP3_exact : (q11EdgeS000G036082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G036082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G036082F03AtanP3 = N3.frac (2885982646264702836001589427590249318162659118754418502992561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6bc8ac07a6e758c8
  have hBridge2 : q11EdgeS000G036082F03AtanP2 = N3.frac (20270407377763395837210025683020143748641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_caf4cb6a29258391
  have hBridge3 : q11EdgeS000G036082F03AtanDown = N3.frac (11932065239) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11932065239 : Int) * (11932065239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (142374180867752127121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanDown) = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F03AtanDown ^ 2) = (q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanDown) := pow_two q11EdgeS000G036082F03AtanDown
  have hBridge10 : (q11EdgeS000G036082F03AtanDown ^ 2) = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20270407377763395837210025683020143748641 : Int) * (142374180867752127121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2885982646264702836001589427590249318162659118754418502992561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F03AtanP2 * (q11EdgeS000G036082F03AtanDown ^ 2)) = N3.frac (2885982646264702836001589427590249318162659118754418502992561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2885982646264702836001589427590249318162659118754418502992561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2885982646264702836001589427590249318162659118754418502992561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F03AtanP2 * (q11EdgeS000G036082F03AtanDown ^ 2)) = q11EdgeS000G036082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F03AtanDown ^ 2) 2 q11EdgeS000G036082F03AtanP2 q11EdgeS000G036082F03AtanP3 q11EdgeS000G036082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ba6b0d0c87aa25f0 : q11EdgeS000G036082F03AtanP4 = N3.frac (410889415260484709349889164611171566997311349686550305513167418464215311789346881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G036082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F03AtanP4_exact : (q11EdgeS000G036082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G036082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G036082F03AtanP4 = N3.frac (410889415260484709349889164611171566997311349686550305513167418464215311789346881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ba6b0d0c87aa25f0
  have hBridge2 : q11EdgeS000G036082F03AtanP3 = N3.frac (2885982646264702836001589427590249318162659118754418502992561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6bc8ac07a6e758c8
  have hBridge3 : q11EdgeS000G036082F03AtanDown = N3.frac (11932065239) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11932065239 : Int) * (11932065239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (142374180867752127121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanDown) = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F03AtanDown ^ 2) = (q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanDown) := pow_two q11EdgeS000G036082F03AtanDown
  have hBridge10 : (q11EdgeS000G036082F03AtanDown ^ 2) = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2885982646264702836001589427590249318162659118754418502992561 : Int) * (142374180867752127121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (410889415260484709349889164611171566997311349686550305513167418464215311789346881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F03AtanP3 * (q11EdgeS000G036082F03AtanDown ^ 2)) = N3.frac (410889415260484709349889164611171566997311349686550305513167418464215311789346881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (410889415260484709349889164611171566997311349686550305513167418464215311789346881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (410889415260484709349889164611171566997311349686550305513167418464215311789346881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F03AtanP3 * (q11EdgeS000G036082F03AtanDown ^ 2)) = q11EdgeS000G036082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F03AtanDown ^ 2) 3 q11EdgeS000G036082F03AtanP3 q11EdgeS000G036082F03AtanP4 q11EdgeS000G036082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_52515aae3a05b5c4 : q11EdgeS000G036082F03AtanP5 = N3.frac (58500043924941161000018287738262330327491109758107543354606174620182955205967762743276564655076859601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G036082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F03AtanP5_exact : (q11EdgeS000G036082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G036082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G036082F03AtanP5 = N3.frac (58500043924941161000018287738262330327491109758107543354606174620182955205967762743276564655076859601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_52515aae3a05b5c4
  have hBridge2 : q11EdgeS000G036082F03AtanP4 = N3.frac (410889415260484709349889164611171566997311349686550305513167418464215311789346881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ba6b0d0c87aa25f0
  have hBridge3 : q11EdgeS000G036082F03AtanDown = N3.frac (11932065239) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11932065239 : Int) * (11932065239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (142374180867752127121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanDown) = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F03AtanDown ^ 2) = (q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanDown) := pow_two q11EdgeS000G036082F03AtanDown
  have hBridge10 : (q11EdgeS000G036082F03AtanDown ^ 2) = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (410889415260484709349889164611171566997311349686550305513167418464215311789346881 : Int) * (142374180867752127121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (58500043924941161000018287738262330327491109758107543354606174620182955205967762743276564655076859601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F03AtanP4 * (q11EdgeS000G036082F03AtanDown ^ 2)) = N3.frac (58500043924941161000018287738262330327491109758107543354606174620182955205967762743276564655076859601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58500043924941161000018287738262330327491109758107543354606174620182955205967762743276564655076859601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (58500043924941161000018287738262330327491109758107543354606174620182955205967762743276564655076859601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F03AtanP4 * (q11EdgeS000G036082F03AtanDown ^ 2)) = q11EdgeS000G036082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F03AtanDown ^ 2) 4 q11EdgeS000G036082F03AtanP4 q11EdgeS000G036082F03AtanP5 q11EdgeS000G036082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8566e01d8739191a : q11EdgeS000G036082F03AtanP6 = N3.frac (8328895834541016898165209824272350610043047451087318872741203855920595717330914965174938199815243943299932770512421338721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G036082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F03AtanP6_exact : (q11EdgeS000G036082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G036082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G036082F03AtanP6 = N3.frac (8328895834541016898165209824272350610043047451087318872741203855920595717330914965174938199815243943299932770512421338721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8566e01d8739191a
  have hBridge2 : q11EdgeS000G036082F03AtanP5 = N3.frac (58500043924941161000018287738262330327491109758107543354606174620182955205967762743276564655076859601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_52515aae3a05b5c4
  have hBridge3 : q11EdgeS000G036082F03AtanDown = N3.frac (11932065239) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11932065239 : Int) * (11932065239 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (142374180867752127121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanDown) = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082F03AtanDown ^ 2) = (q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanDown) := pow_two q11EdgeS000G036082F03AtanDown
  have hBridge10 : (q11EdgeS000G036082F03AtanDown ^ 2) = N3.frac (142374180867752127121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58500043924941161000018287738262330327491109758107543354606174620182955205967762743276564655076859601 : Int) * (142374180867752127121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8328895834541016898165209824272350610043047451087318872741203855920595717330914965174938199815243943299932770512421338721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082F03AtanP5 * (q11EdgeS000G036082F03AtanDown ^ 2)) = N3.frac (8328895834541016898165209824272350610043047451087318872741203855920595717330914965174938199815243943299932770512421338721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8328895834541016898165209824272350610043047451087318872741203855920595717330914965174938199815243943299932770512421338721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8328895834541016898165209824272350610043047451087318872741203855920595717330914965174938199815243943299932770512421338721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082F03AtanP5 * (q11EdgeS000G036082F03AtanDown ^ 2)) = q11EdgeS000G036082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082F03AtanDown ^ 2) 5 q11EdgeS000G036082F03AtanP5 q11EdgeS000G036082F03AtanP6 q11EdgeS000G036082F03AtanP5_exact hBridge19
def q11EdgeS000G036082F03AtanSeries : QI := ⟨((1677811169390026498893863529520163023104668071130061371556376521657933666027067642094950572459051354854372419201124620380786891436459385047617671588463849739601 : Rat) / (45045 * 2 ^ 520)), ((1677811169530645662342848088292581343711530572011818926648713504749963529566985918817890298460698748616676005121434265054900406374879140244903445579679208598191 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G036082F03AtanShifted : QI := ⟨((1677811169390026498893863529520163023104668071130061371556376521657933666027067642094950572459051354854372419201124620380786891436459385047617671588463849739601 : Rat) / (45045 * 2 ^ 520)), ((1677811169530645662342848088292581343711530572011818926648713504749963529566985918817890298460698748616676005121434265054900406374879140244903445579679208598191 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G036082F03AtanPositive : QI := ⟨((4600272887288881199380693577404657348251740242977199922504209116077054949209152055397783767770631256982960899159504199947130292738421655206510334062248272478176067961321780557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4600272887291563297086955147100585475676652920830179791369643596092417075444262382031627603748986968651584925142442922476474742655356486698419192816689218092226618284062968499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G036082F03AtanValue : QI := ⟨((1715177229315 : Rat) / 1099511627776), ((1715177229317 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_66a69ae6281a717d : q11EdgeS000G036082F03AtanSeries.lo = N3.frac (1677811169390026498893863529520163023104668071130061371556376521657933666027067642094950572459051354854372419201124620380786891436459385047617671588463849739601) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a0c8649682bb29d : q11EdgeS000G036082F03AtanSeries.hi = N3.frac (1677811169530645662342848088292581343711530572011818926648713504749963529566985918817890298460698748616676005121434265054900406374879140244903445579679208598191) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F03AtanSeries_exact : atser q11EdgeS000G036082F03AtanRatio = q11EdgeS000G036082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G036082F03AtanRatio q11EdgeS000G036082F03AtanDown q11EdgeS000G036082F03AtanUp q11EdgeS000G036082F03AtanH0 q11EdgeS000G036082F03AtanP6 q11EdgeS000G036082F03AtanSeries
    q11EdgeS000G036082F03AtanDown_exact q11EdgeS000G036082F03AtanUp_exact q11EdgeS000G036082F03AtanH0_exact q11EdgeS000G036082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F03AtanDown = N3.frac (11932065239) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G036082F03AtanUp = N3.frac (1491508155) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G036082F03AtanH0 = N3.frac (8947144606026350684275570821032725843715656750446466557861676631363046313871618517318088765362743895981212750994945083561173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d055c150a2b26ec0
  have hBridge7 : q11EdgeS000G036082F03AtanP6 = N3.frac (8328895834541016898165209824272350610043047451087318872741203855920595717330914965174938199815243943299932770512421338721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8566e01d8739191a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (11932065239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11932065239 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G036082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11932065239 : Int) * (8947144606026350684275570821032725843715656750446466557861676631363046313871618517318088765362743895981212750994945083561173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (106757913141873368917868402490527278121216534512057981345437293903345622110894622819159886463101223666896860463210346896274222683365347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanH0) = N3.frac (106757913141873368917868402490527278121216534512057981345437293903345622110894622819159886463101223666896860463210346896274222683365347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11932065239 : Int) * (8328895834541016898165209824272350610043047451087318872741203855920595717330914965174938199815243943299932770512421338721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (99380928466578763250308703023341413182915090784746550275143983172242904502936480316028775647988708478154414762068226873474688819319 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanP6) = N3.frac (99380928466578763250308703023341413182915090784746550275143983172242904502936480316028775647988708478154414762068226873474688819319) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (99380928466578763250308703023341413182915090784746550275143983172242904502936480316028775647988708478154414762068226873474688819319 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (99380928466578763250308703023341413182915090784746550275143983172242904502936480316028775647988708478154414762068226873474688819319 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanP6) / (13 : Rat)) = N3.frac (99380928466578763250308703023341413182915090784746550275143983172242904502936480316028775647988708478154414762068226873474688819319) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((106757913141873368917868402490527278121216534512057981345437293903345622110894622819159886463101223666896860463210346896274222683365347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (99380928466578763250308703023341413182915090784746550275143983172242904502936480316028775647988708478154414762068226873474688819319 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1677811169390026498893863529520163023104668071130061371556376521657933666027067642094950572459051354854372419201124620380786891436459385047617671588463849739601 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanH0) - ((q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanP6) / (13 : Rat))) = N3.frac (1677811169390026498893863529520163023104668071130061371556376521657933666027067642094950572459051354854372419201124620380786891436459385047617671588463849739601) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((106757913141873368917868402490527278121216534512057981345437293903345622110894622819159886463101223666896860463210346896274222683365347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (99380928466578763250308703023341413182915090784746550275143983172242904502936480316028775647988708478154414762068226873474688819319 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1677811169390026498893864218229997296495497395769373323312369879259512804320661048842753956102379560204181009280539860942536645046553686180429904768057367620271 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanH0) + ((q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanP6) / (13 : Rat))) = N3.frac (1677811169390026498893864218229997296495497395769373323312369879259512804320661048842753956102379560204181009280539860942536645046553686180429904768057367620271) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1491508155 : Int) * 1099511627776 - (11932065239 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G036082F03AtanUp - q11EdgeS000G036082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1677811169390026498893864218229997296495497395769373323312369879259512804320661048842753956102379560204181009280539860942536645046553686180429904768057367620271 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1677811169530645662342848088292581343711530572011818926648713504749963529566985918817890298460698748616676005121434265054900406374879140244903445579679208598191 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanH0) + ((q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G036082F03AtanUp - q11EdgeS000G036082F03AtanDown)) = N3.frac (1677811169530645662342848088292581343711530572011818926648713504749963529566985918817890298460698748616676005121434265054900406374879140244903445579679208598191) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G036082F03AtanSeries.lo = N3.frac (1677811169390026498893863529520163023104668071130061371556376521657933666027067642094950572459051354854372419201124620380786891436459385047617671588463849739601) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66a69ae6281a717d
  have hBridge52 : q11EdgeS000G036082F03AtanSeries.hi = N3.frac (1677811169530645662342848088292581343711530572011818926648713504749963529566985918817890298460698748616676005121434265054900406374879140244903445579679208598191) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a0c8649682bb29d
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1677811169390026498893863529520163023104668071130061371556376521657933666027067642094950572459051354854372419201124620380786891436459385047617671588463849739601 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1677811169390026498893863529520163023104668071130061371556376521657933666027067642094950572459051354854372419201124620380786891436459385047617671588463849739601 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanH0) - ((q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanP6) / (13 : Rat))) = q11EdgeS000G036082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1677811169530645662342848088292581343711530572011818926648713504749963529566985918817890298460698748616676005121434265054900406374879140244903445579679208598191 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1677811169530645662342848088292581343711530572011818926648713504749963529566985918817890298460698748616676005121434265054900406374879140244903445579679208598191 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanH0) + ((q11EdgeS000G036082F03AtanDown * q11EdgeS000G036082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G036082F03AtanUp - q11EdgeS000G036082F03AtanDown)) = q11EdgeS000G036082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_652a21805b17bc35 : q11EdgeS000G036082F03AtanShifted.lo = N3.frac (1677811169390026498893863529520163023104668071130061371556376521657933666027067642094950572459051354854372419201124620380786891436459385047617671588463849739601) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e5983765f1425fbd : q11EdgeS000G036082F03AtanShifted.hi = N3.frac (1677811169530645662342848088292581343711530572011818926648713504749963529566985918817890298460698748616676005121434265054900406374879140244903445579679208598191) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F03AtanShifted_exact : atanS q11EdgeS000G036082F03AtanReduced = q11EdgeS000G036082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G036082F03AtanReduced q11EdgeS000G036082F03AtanRatio q11EdgeS000G036082F03AtanIndex q11EdgeS000G036082F03AtanSeries q11EdgeS000G036082F03AtanShifted
    q11EdgeS000G036082F03AtanIndex_exact q11EdgeS000G036082F03AtanRatio_exact q11EdgeS000G036082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F03AtanSeries.lo = N3.frac (1677811169390026498893863529520163023104668071130061371556376521657933666027067642094950572459051354854372419201124620380786891436459385047617671588463849739601) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66a69ae6281a717d
  have hBridge5 : q11EdgeS000G036082F03AtanSeries.hi = N3.frac (1677811169530645662342848088292581343711530572011818926648713504749963529566985918817890298460698748616676005121434265054900406374879140244903445579679208598191) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a0c8649682bb29d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1677811169390026498893863529520163023104668071130061371556376521657933666027067642094950572459051354854372419201124620380786891436459385047617671588463849739601 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1677811169390026498893863529520163023104668071130061371556376521657933666027067642094950572459051354854372419201124620380786891436459385047617671588463849739601 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G036082F03AtanSeries.lo) = N3.frac (1677811169390026498893863529520163023104668071130061371556376521657933666027067642094950572459051354854372419201124620380786891436459385047617671588463849739601) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1677811169530645662342848088292581343711530572011818926648713504749963529566985918817890298460698748616676005121434265054900406374879140244903445579679208598191 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1677811169530645662342848088292581343711530572011818926648713504749963529566985918817890298460698748616676005121434265054900406374879140244903445579679208598191 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G036082F03AtanSeries.hi) = N3.frac (1677811169530645662342848088292581343711530572011818926648713504749963529566985918817890298460698748616676005121434265054900406374879140244903445579679208598191) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G036082F03AtanShifted.lo = N3.frac (1677811169390026498893863529520163023104668071130061371556376521657933666027067642094950572459051354854372419201124620380786891436459385047617671588463849739601) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_652a21805b17bc35
  have hBridge17 : q11EdgeS000G036082F03AtanShifted.hi = N3.frac (1677811169530645662342848088292581343711530572011818926648713504749963529566985918817890298460698748616676005121434265054900406374879140244903445579679208598191) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5983765f1425fbd
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1677811169390026498893863529520163023104668071130061371556376521657933666027067642094950572459051354854372419201124620380786891436459385047617671588463849739601 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1677811169390026498893863529520163023104668071130061371556376521657933666027067642094950572459051354854372419201124620380786891436459385047617671588463849739601 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G036082F03AtanSeries.lo) = q11EdgeS000G036082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1677811169530645662342848088292581343711530572011818926648713504749963529566985918817890298460698748616676005121434265054900406374879140244903445579679208598191 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1677811169530645662342848088292581343711530572011818926648713504749963529566985918817890298460698748616676005121434265054900406374879140244903445579679208598191 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G036082F03AtanSeries.hi) = q11EdgeS000G036082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G036082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4ca2549f7d1551af : q11EdgeS000G036082F03AtanPositive.lo = N3.frac (4600272887288881199380693577404657348251740242977199922504209116077054949209152055397783767770631256982960899159504199947130292738421655206510334062248272478176067961321780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bdcfd10d7513f5bc : q11EdgeS000G036082F03AtanPositive.hi = N3.frac (4600272887291563297086955147100585475676652920830179791369643596092417075444262382031627603748986968651584925142442922476474742655356486698419192816689218092226618284062968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082F03AtanPositive_exact : atanP q11EdgeS000G036082F03AtanMagnitude = q11EdgeS000G036082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G036082F03AtanMagnitude q11EdgeS000G036082F03AtanReduced q11EdgeS000G036082F03AtanShifted q11EdgeS000G036082F03AtanPositive
    q11EdgeS000G036082F03AtanReduced_exact q11EdgeS000G036082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F03AtanMagnitude = N3.frac (393935113708449742567) (4275042990000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4275042990000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4275042989999999999 rfl
  have hInt7 : (1 : Int) * 4275042990000000000 < (393935113708449742567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389660070718449742566 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G036082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G036082F03AtanShifted.lo = N3.frac (1677811169390026498893863529520163023104668071130061371556376521657933666027067642094950572459051354854372419201124620380786891436459385047617671588463849739601) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_652a21805b17bc35
  have hBridge24 : q11EdgeS000G036082F03AtanShifted.hi = N3.frac (1677811169530645662342848088292581343711530572011818926648713504749963529566985918817890298460698748616676005121434265054900406374879140244903445579679208598191) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5983765f1425fbd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1677811169530645662342848088292581343711530572011818926648713504749963529566985918817890298460698748616676005121434265054900406374879140244903445579679208598191 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4600272887288881199380693577404657348251740242977199922504209116077054949209152055397783767770631256982960899159504199947130292738421655206510334062248272478176067961321780557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082F03AtanShifted.hi) = N3.frac (4600272887288881199380693577404657348251740242977199922504209116077054949209152055397783767770631256982960899159504199947130292738421655206510334062248272478176067961321780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1677811169390026498893863529520163023104668071130061371556376521657933666027067642094950572459051354854372419201124620380786891436459385047617671588463849739601 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4600272887291563297086955147100585475676652920830179791369643596092417075444262382031627603748986968651584925142442922476474742655356486698419192816689218092226618284062968499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082F03AtanShifted.lo) = N3.frac (4600272887291563297086955147100585475676652920830179791369643596092417075444262382031627603748986968651584925142442922476474742655356486698419192816689218092226618284062968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G036082F03AtanPositive.lo = N3.frac (4600272887288881199380693577404657348251740242977199922504209116077054949209152055397783767770631256982960899159504199947130292738421655206510334062248272478176067961321780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ca2549f7d1551af
  have hBridge46 : q11EdgeS000G036082F03AtanPositive.hi = N3.frac (4600272887291563297086955147100585475676652920830179791369643596092417075444262382031627603748986968651584925142442922476474742655356486698419192816689218092226618284062968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bdcfd10d7513f5bc
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4600272887288881199380693577404657348251740242977199922504209116077054949209152055397783767770631256982960899159504199947130292738421655206510334062248272478176067961321780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4600272887288881199380693577404657348251740242977199922504209116077054949209152055397783767770631256982960899159504199947130292738421655206510334062248272478176067961321780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082F03AtanShifted.hi) = q11EdgeS000G036082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4600272887291563297086955147100585475676652920830179791369643596092417075444262382031627603748986968651584925142442922476474742655356486698419192816689218092226618284062968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4600272887291563297086955147100585475676652920830179791369643596092417075444262382031627603748986968651584925142442922476474742655356486698419192816689218092226618284062968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082F03AtanShifted.lo) = q11EdgeS000G036082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G036082F03AtanValue_exact : atanI q11EdgeS000G036082F03AtanArgument = q11EdgeS000G036082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G036082F03AtanArgument q11EdgeS000G036082F03AtanMagnitude q11EdgeS000G036082F03AtanPositive q11EdgeS000G036082F03AtanValue
    q11EdgeS000G036082F03AtanMagnitude_exact q11EdgeS000G036082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F03AtanArgument = N3.frac (393935113708449742567) (4275042990000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4275042990000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4275042989999999999 rfl
  have hInt7 : (0 : Int) * 4275042990000000000 ≤ (393935113708449742567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 393935113708449742567 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G036082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082F03AtanPositive.lo = N3.frac (4600272887288881199380693577404657348251740242977199922504209116077054949209152055397783767770631256982960899159504199947130292738421655206510334062248272478176067961321780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ca2549f7d1551af
  have hBridge10 : q11EdgeS000G036082F03AtanPositive.hi = N3.frac (4600272887291563297086955147100585475676652920830179791369643596092417075444262382031627603748986968651584925142442922476474742655356486698419192816689218092226618284062968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bdcfd10d7513f5bc
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1715177229315 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4600272887288881199380693577404657348251740242977199922504209116077054949209152055397783767770631256982960899159504199947130292738421655206510334062248272478176067961321780557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1468447221803923332784491486435736991189218057579837237900338020007158093638996212061343651894086030784897119082949871531525104435744052282844226602872223680112748749737951232 rfl
  have hInt13 : (4600272887288881199380693577404657348251740242977199922504209116077054949209152055397783767770631256982960899159504199947130292738421655206510334062248272478176067961321780557 : Int) * 1099511627776 < ((1715177229315 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1480550376849710877910391111436247085042754761700359830945159173510648843541975094432994374282321024392336694647568996440678721986444098318899443902396614719887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G036082F03AtanPositive.lo) = N3.frac (1715177229315) 1099511627776 := root129_rdn_cert (1715177229315 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1715177229317 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4600272887291563297086955147100585475676652920830179791369643596092417075444262382031627603748986968651584925142442922476474742655356486698419192816689218092226618284062968499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1468447238016223526092417632633038555746245666692527592221793729355900876582707733912847666433398890251136517653951057919645840194531764210932537067011827385878453218101428223 rfl
  have hInt17 : (4600272887291563297086955147100585475676652920830179791369643596092417075444262382031627603748986968651584925142442922476474742655356486698419192816689218092226618284062968499 : Int) * 1099511627776 ≤ (1715177229317 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1480550360637410684602464965238945520485727152587669476623703464161906060598263572581490359743008164926097296076567810052557986227656386390811133438257011014121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G036082F03AtanPositive.hi) = N3.frac (1715177229317) 1099511627776 := root129_rup_cert (1715177229317 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G036082F03AtanValue.lo = N3.frac (1715177229315) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G036082F03AtanValue.hi = N3.frac (1715177229317) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1715177229315 : Int) * 1099511627776 = (1715177229315 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G036082F03AtanPositive.lo) = q11EdgeS000G036082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1715177229317 : Int) * 1099511627776 = (1715177229317 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G036082F03AtanPositive.hi) = q11EdgeS000G036082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G036082F03 : EV := ⟨⟨((160814791581 : Rat) / 34359738368), ((5146073330599 : Rat) / 1099511627776)⟩, ⟨((3904929140803 : Rat) / 2199023255552), ((3904929140805 : Rat) / 2199023255552)⟩, ⟨((1715177229315 : Rat) / 1099511627776), ((1715177229317 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G036082F03AtU_exact : edge q11EdgeS000G036082F03U q11EdgeS000G036082Y = q11EdgeS000G036082F03 := by
  refine q11Edge082_exact q11EdgeS000G036082F03U q11EdgeS000G036082Y q11EdgeS000G036082F03LogArgument q11EdgeS000G036082F03AtanArgument q11EdgeS000G036082F03LogValue q11EdgeS000G036082F03AtanValue q11EdgeS000G036082F03
    q11EdgeS000G036082F03LogArgument_exact q11EdgeS000G036082F03AtanArgument_exact q11EdgeS000G036082F03LogValue_exact q11EdgeS000G036082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082F03U = N3.frac (1181805341125349227701) (200156827609215245000) := rfl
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
  have hInt18 : (0 : Int) * 200156827609215245000 ≤ (1181805341125349227701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1181805341125349227701 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G036082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40031365521843049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40031365521843048 rfl
  have hInt22 : (0 : Int) * 40031365521843049 ≤ (2565025794000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2565025794000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G036082F03LogValue.lo = N3.frac (3904929140803) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G036082F03LogValue.hi = N3.frac (3904929140805) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3904929140803 : Int) * (2199023255552 : Int) = (3904929140803 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F03LogValue.lo) = N3.frac (3904929140803) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3904929140805 : Int) * (2199023255552 : Int) = (3904929140805 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F03LogValue.hi) = N3.frac (3904929140805) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G036082F03AtanValue.lo = N3.frac (1715177229315) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G036082F03AtanValue.hi = N3.frac (1715177229317) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3904929140803 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1705905885251 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F03LogValue.lo) - (1 : Rat)) = N3.frac (1705905885251) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1181805341125349227701 : Int) * (1705905885251 : Int) * (440149518670176944895809290240000 : Int) = (2016048686646798910837803576537951 : Int) * 200156827609215245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F03LogValue.lo) - (1 : Rat))) = N3.frac (2016048686646798910837803576537951) (440149518670176944895809290240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2565025794000000 : Int) * (1715177229315 : Int) * (343866811461075738199851008 : Int) = (34370889331831468368046875 : Int) * 40031365521843049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G036082Y * q11EdgeS000G036082F03AtanValue.lo) = N3.frac (34370889331831468368046875) (343866811461075738199851008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2016048686646798910837803576537951 : Int) * 343866811461075738199851008 + (34370889331831468368046875 : Int) * 440149518670176944895809290240000) * (440149518670176944895809290240000 : Int) = (2060043424991543190348903576537951 : Int) * 440149518670176944895809290240000 * 343866811461075738199851008 := rfl
  have hBridge57 : ((q11EdgeS000G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F03AtanValue.lo)) = N3.frac (2060043424991543190348903576537951) (440149518670176944895809290240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3904929140805 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1705905885253 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F03LogValue.hi) - (1 : Rat)) = N3.frac (1705905885253) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1181805341125349227701 : Int) * (1705905885253 : Int) * (440149518670176944895809290240000 : Int) = (2016048686649162521520054274993353 : Int) * 200156827609215245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F03LogValue.hi) - (1 : Rat))) = N3.frac (2016048686649162521520054274993353) (440149518670176944895809290240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2565025794000000 : Int) * (1715177229317 : Int) * (343866811461075738199851008 : Int) = (34370889331871546896078125 : Int) * 40031365521843049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G036082Y * q11EdgeS000G036082F03AtanValue.hi) = N3.frac (34370889331871546896078125) (343866811461075738199851008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (440149518670176944895809290240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2016048686649162521520054274993353 : Int) * 343866811461075738199851008 + (34370889331871546896078125 : Int) * 440149518670176944895809290240000) * (440149518670176944895809290240000 : Int) = (2060043424993958101547034274993353 : Int) * 440149518670176944895809290240000 * 343866811461075738199851008 := rfl
  have hBridge77 : ((q11EdgeS000G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F03AtanValue.hi)) = N3.frac (2060043424993958101547034274993353) (440149518670176944895809290240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (440149518670176944895809290240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5146073330592 : Int) * 440149518670176944895809290240000 ≤ (2060043424991543190348903576537951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194654692782616167498307627646976 rfl
  have hInt80 : (2060043424991543190348903576537951 : Int) * 1099511627776 < ((5146073330592 : Int)+1) * 440149518670176944895809290240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245494825887560777397501662593023 rfl
  have hBridge81 : (rdn ((q11EdgeS000G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F03AtanValue.lo))) = N3.frac (5146073330592) 1099511627776 := root129_rdn_cert (5146073330592 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (440149518670176944895809290240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5146073330599 : Int)-1) * 440149518670176944895809290240000 < (2060043424993958101547034274993353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208980523152729205218313846652927 rfl
  have hInt84 : (2060043424993958101547034274993353 : Int) * 1099511627776 ≤ (5146073330599 : Int) * 440149518670176944895809290240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231168995517447739677495443587072 rfl
  have hBridge85 : (rup ((q11EdgeS000G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F03AtanValue.hi))) = N3.frac (5146073330599) 1099511627776 := root129_rup_cert (5146073330599 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G036082F03.g.lo = N3.frac (160814791581) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5146073330592 : Int) * 34359738368 = (160814791581 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F03AtanValue.lo))) = q11EdgeS000G036082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G036082F03.g.hi = N3.frac (5146073330599) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5146073330599 : Int) * 1099511627776 = (5146073330599 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082F03AtanValue.hi))) = q11EdgeS000G036082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G036082F03.l.lo = N3.frac (3904929140803) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3904929140803 : Int) * 2199023255552 = (3904929140803 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F03LogValue.lo) = q11EdgeS000G036082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G036082F03.l.hi = N3.frac (3904929140805) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3904929140805 : Int) * 2199023255552 = (3904929140805 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082F03LogValue.hi) = q11EdgeS000G036082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G036082F03.a.lo = N3.frac (1715177229315) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1715177229315 : Int) * 1099511627776 = (1715177229315 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G036082F03AtanValue.lo = q11EdgeS000G036082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G036082F03.a.hi = N3.frac (1715177229317) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1715177229317 : Int) * 1099511627776 = (1715177229317 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G036082F03AtanValue.hi = q11EdgeS000G036082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G036082F03_exact : edge (q11EdgeS000G036082X + frequencyEdge 3) q11EdgeS000G036082Y = q11EdgeS000G036082F03 := by
  rw [q11EdgeS000G036082F03U_exact]
  exact q11EdgeS000G036082F03AtU_exact

end Li2Lean.P0.Q11Data
end
