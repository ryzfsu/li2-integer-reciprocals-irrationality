/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G006.Coordinates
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
def q11EdgeS004G006082P00U : Rat := ((2652459133135929082911 : Rat) / 1357548392963695445000)
def q11EdgeS004G006082P00LogArgument : Rat := ((7740532612382348467739294067907025512233921 : Rat) / 1842937639238312068403657790713748025000000)
def q11EdgeS004G006082P00AtanArgument : Rat := ((884153044378643027637 : Rat) / 279879569225000000000)
theorem q11EdgeS004G006082P00U_exact : q11EdgeS004G006082X - pinnedEdge 0 = q11EdgeS004G006082P00U := by
  have hBridge1 : q11EdgeS004G006082X = N3.frac (2991846231376852944161) (1357548392963695445000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2991846231376852944161 : Int) * 32 - (8 : Int) * 1357548392963695445000) * (1357548392963695445000 : Int) = (2652459133135929082911 : Int) * 1357548392963695445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G006082X - pinnedEdge 0) = N3.frac (2652459133135929082911) (1357548392963695445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G006082P00U = N3.frac (2652459133135929082911) (1357548392963695445000) := rfl
  have hInt9 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2652459133135929082911 : Int) * 1357548392963695445000 = (2652459133135929082911 : Int) * 1357548392963695445000 := rfl
  have hBridge12 : (q11EdgeS004G006082X - pinnedEdge 0) = q11EdgeS004G006082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G006082P00LogArgument_exact : q11EdgeS004G006082P00U ^ 2 + q11EdgeS004G006082Y ^ 2 = q11EdgeS004G006082P00LogArgument := by
  have hBridge1 : q11EdgeS004G006082P00U = N3.frac (2652459133135929082911) (1357548392963695445000) := rfl
  have hInt2 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2652459133135929082911 : Int) * (2652459133135929082911 : Int) * (1842937639238312068403657790713748025000000 : Int) = (7035539452956204363833669067907025512233921 : Int) * 1357548392963695445000 * 1357548392963695445000 := rfl
  have hBridge6 : (q11EdgeS004G006082P00U * q11EdgeS004G006082P00U) = N3.frac (7035539452956204363833669067907025512233921) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P00U ^ 2) = (q11EdgeS004G006082P00U * q11EdgeS004G006082P00U) := pow_two q11EdgeS004G006082P00U
  have hBridge8 : (q11EdgeS004G006082P00U ^ 2) = N3.frac (7035539452956204363833669067907025512233921) (1842937639238312068403657790713748025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
  have hInt10 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73717505569532482736146311628549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (167927741535000000 : Int) * (167927741535000000 : Int) * (73717505569532482736146311628549921 : Int) = (28199726377045764156225000000000000 : Int) * 271509678592739089 * 271509678592739089 := rfl
  have hBridge14 : (q11EdgeS004G006082Y * q11EdgeS004G006082Y) = N3.frac (28199726377045764156225000000000000) (73717505569532482736146311628549921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G006082Y ^ 2) = (q11EdgeS004G006082Y * q11EdgeS004G006082Y) := pow_two q11EdgeS004G006082Y
  have hBridge16 : (q11EdgeS004G006082Y ^ 2) = N3.frac (28199726377045764156225000000000000) (73717505569532482736146311628549921) := hBridge15.trans hBridge14
  have hInt17 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73717505569532482736146311628549921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7035539452956204363833669067907025512233921 : Int) * 73717505569532482736146311628549921 + (28199726377045764156225000000000000 : Int) * 1842937639238312068403657790713748025000000) * (1842937639238312068403657790713748025000000 : Int) = (7740532612382348467739294067907025512233921 : Int) * 1842937639238312068403657790713748025000000 * 73717505569532482736146311628549921 := rfl
  have hBridge21 : ((q11EdgeS004G006082P00U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = N3.frac (7740532612382348467739294067907025512233921) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G006082P00LogArgument = N3.frac (7740532612382348467739294067907025512233921) (1842937639238312068403657790713748025000000) := rfl
  have hInt23 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7740532612382348467739294067907025512233921 : Int) * 1842937639238312068403657790713748025000000 = (7740532612382348467739294067907025512233921 : Int) * 1842937639238312068403657790713748025000000 := rfl
  have hBridge26 : ((q11EdgeS004G006082P00U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = q11EdgeS004G006082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G006082P00AtanArgument_exact : q11EdgeS004G006082P00U / q11EdgeS004G006082Y = q11EdgeS004G006082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G006082P00U = N3.frac (2652459133135929082911) (1357548392963695445000) := rfl
  have hBridge2 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (279879569225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (167927741535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2652459133135929082911 : Int) * 271509678592739089 * (279879569225000000000 : Int) = (884153044378643027637 : Int) * 1357548392963695445000 * (167927741535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G006082P00U / q11EdgeS004G006082Y) = N3.frac (884153044378643027637) (279879569225000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G006082P00AtanArgument = N3.frac (884153044378643027637) (279879569225000000000) := rfl
  have hInt10 : (279879569225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (279879569225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (884153044378643027637 : Int) * 279879569225000000000 = (884153044378643027637 : Int) * 279879569225000000000 := rfl
  have hBridge13 : (q11EdgeS004G006082P00U / q11EdgeS004G006082Y) = q11EdgeS004G006082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G006082P00LogK : Int := 2
def q11EdgeS004G006082P00LogDown : Rat := ((577258111675 : Rat) / 549755813888)
def q11EdgeS004G006082P00LogUp : Rat := ((1154516223351 : Rat) / 1099511627776)
def q11EdgeS004G006082P00LogY : Rat := ((27502297787 : Rat) / 1127013925563)
theorem q11EdgeS004G006082P00LogK_exact : logRed q11EdgeS004G006082P00LogArgument = q11EdgeS004G006082P00LogK := by
  have hBridge1 : q11EdgeS004G006082P00LogArgument = N3.frac (7740532612382348467739294067907025512233921) (1842937639238312068403657790713748025000000) := rfl
  have hInt2 : (1842937639238312068403657790713748025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (571253757052002710851339878773394633804481 : Int) * 7740532612382348467739294067907025512233921 + (-2399326077161518975158960864151797526412378 : Int) * 1842937639238312068403657790713748025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G006082P00LogArgument.num = (7740532612382348467739294067907025512233921 : Int) ∧ q11EdgeS004G006082P00LogArgument.den = (1842937639238312068403657790713748025000000 : Nat) := N3.canonical hInt2 (571253757052002710851339878773394633804481) (-2399326077161518975158960864151797526412378) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7740532612382348467739294067907025512233921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7740532612382348467739294067907025512233921 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7740532612382348467739294067907025512233921 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1842937639238312068403657790713748025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1842937639238312068403657790713748025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1842937639238312068403657790713748025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7371750556953248273614631162854992100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7740532612382348467739294067907025512233921 : Int) * 1 * (7371750556953248273614631162854992100000000 : Int) = (7740532612382348467739294067907025512233921 : Int) * 1842937639238312068403657790713748025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G006082P00LogArgument / pow2z (2 : Int)) = N3.frac (7740532612382348467739294067907025512233921) (7371750556953248273614631162854992100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (7371750556953248273614631162854992100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7371750556953248273614631162854992099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7740532612382348467739294067907025512233921 : Int) * 3 ≤ (4 : Int) * 7371750556953248273614631162854992100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6265404390665947691240642447698891863298237 rfl
  have hBridge42 : (q11EdgeS004G006082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (7371750556953248273614631162854992100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7371750556953248273614631162854992099999999 rfl
  have hInt45 : (2 : Int) * 7371750556953248273614631162854992100000000 ≤ (7740532612382348467739294067907025512233921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8478096723240548855988619878011092336701763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G006082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G006082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G006082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7740532612382348467739294067907025512233921 : Int) - (Nat.log2 1842937639238312068403657790713748025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G006082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G006082P00LogDown_exact : rdn (q11EdgeS004G006082P00LogArgument / pow2z q11EdgeS004G006082P00LogK) = q11EdgeS004G006082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G006082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G006082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P00LogArgument = N3.frac (7740532612382348467739294067907025512233921) (1842937639238312068403657790713748025000000) := rfl
  have hInt10 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7371750556953248273614631162854992100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7740532612382348467739294067907025512233921 : Int) * 1 * (7371750556953248273614631162854992100000000 : Int) = (7740532612382348467739294067907025512233921 : Int) * 1842937639238312068403657790713748025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P00LogArgument / pow2z q11EdgeS004G006082P00LogK) = N3.frac (7740532612382348467739294067907025512233921) (7371750556953248273614631162854992100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7371750556953248273614631162854992100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1154516223350 : Int) * 7371750556953248273614631162854992100000000 ≤ (7740532612382348467739294067907025512233921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1806337685219219959030019396593145792989696 rfl
  have hInt18 : (7740532612382348467739294067907025512233921 : Int) * 1099511627776 < ((1154516223350 : Int)+1) * 7371750556953248273614631162854992100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5565412871734028314584611766261846307010303 rfl
  have hBridge19 : (rdn (q11EdgeS004G006082P00LogArgument / pow2z q11EdgeS004G006082P00LogK)) = N3.frac (1154516223350) 1099511627776 := root129_rdn_cert (1154516223350 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082P00LogDown = N3.frac (577258111675) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1154516223350 : Int) * 549755813888 = (577258111675 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G006082P00LogArgument / pow2z q11EdgeS004G006082P00LogK)) = q11EdgeS004G006082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082P00LogUp_exact : rup (q11EdgeS004G006082P00LogArgument / pow2z q11EdgeS004G006082P00LogK) = q11EdgeS004G006082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G006082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G006082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P00LogArgument = N3.frac (7740532612382348467739294067907025512233921) (1842937639238312068403657790713748025000000) := rfl
  have hInt10 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7371750556953248273614631162854992100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7740532612382348467739294067907025512233921 : Int) * 1 * (7371750556953248273614631162854992100000000 : Int) = (7740532612382348467739294067907025512233921 : Int) * 1842937639238312068403657790713748025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P00LogArgument / pow2z q11EdgeS004G006082P00LogK) = N3.frac (7740532612382348467739294067907025512233921) (7371750556953248273614631162854992100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7371750556953248273614631162854992100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1154516223351 : Int)-1) * 7371750556953248273614631162854992100000000 < (7740532612382348467739294067907025512233921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806337685219219959030019396593145792989695 rfl
  have hInt18 : (7740532612382348467739294067907025512233921 : Int) * 1099511627776 ≤ (1154516223351 : Int) * 7371750556953248273614631162854992100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5565412871734028314584611766261846307010304 rfl
  have hBridge19 : (rup (q11EdgeS004G006082P00LogArgument / pow2z q11EdgeS004G006082P00LogK)) = N3.frac (1154516223351) 1099511627776 := root129_rup_cert (1154516223351 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082P00LogUp = N3.frac (1154516223351) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1154516223351 : Int) * 1099511627776 = (1154516223351 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G006082P00LogArgument / pow2z q11EdgeS004G006082P00LogK)) = q11EdgeS004G006082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082P00LogY_exact : logCoordinate q11EdgeS004G006082P00LogDown = q11EdgeS004G006082P00LogY := by
  have hBridge1 : q11EdgeS004G006082P00LogDown = N3.frac (577258111675) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((577258111675 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (27502297787 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G006082P00LogDown - (1 : Rat)) = N3.frac (27502297787) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((577258111675 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1127013925563 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G006082P00LogDown + (1 : Rat)) = N3.frac (1127013925563) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27502297787 : Int) * 549755813888 * (1127013925563 : Int) = (27502297787 : Int) * 549755813888 * (1127013925563 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G006082P00LogDown - (1 : Rat)) / (q11EdgeS004G006082P00LogDown + (1 : Rat))) = N3.frac (27502297787) (1127013925563) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G006082P00LogDown = ((q11EdgeS004G006082P00LogDown - (1 : Rat)) / (q11EdgeS004G006082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G006082P00LogDown = N3.frac (27502297787) (1127013925563) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G006082P00LogY = N3.frac (27502297787) (1127013925563) := rfl
  have hInt23 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27502297787 : Int) * 1127013925563 = (27502297787 : Int) * 1127013925563 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G006082P00LogDown = q11EdgeS004G006082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G006082P00LogH0 : Rat := ((1273033351529217940430747226370792078714969476632724579950047220371948663783740074895692609383079123944382382660534032022188 : Rat) / 1272780615647576723424931173733367538629372982864965329520448961803663627390357719226757312754029357589381298630590488751865)
def q11EdgeS004G006082P00LogH1 : Rat := ((334140366004111660705919966848000526540568385690871871685354719788828519843310455525360648898471467 : Rat) / 1002062910525754480327899170122730653026819586577218713968476404057016354969620971994725117438175585)
def q11EdgeS004G006082P00LogH2 : Rat := ((157852401865657226678916256045430783201665338251141308160858534190554216288 : Rat) / 788926280229728305303625364696816245805664729384107834565089087903994515465)
def q11EdgeS004G006082P00LogH3 : Rat := ((17754605027487852069592789291035271167356341621831 : Rat) / 124224670746581650970235967036365694497494618015997)
def q11EdgeS004G006082P00LogH4 : Rat := ((1553174628888248864379220 : Rat) / 13971764272542156353536659)
def q11EdgeS004G006082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082P00LogP1 : Rat := ((756376383564825097369 : Rat) / 1270160388412923304866969)
def q11EdgeS004G006082P00LogP2 : Rat := ((572105233614603417670201463271900330722161 : Rat) / 1613307412293268194418648922550203824642787246961)
def q11EdgeS004G006082P00LogP3 : Rat := ((432726887619923143318508136876799034310529296745470888911094409 : Rat) / 2049159169427865728061364583628094144949778517880799570298932695854531209)
def q11EdgeS004G006082P00LogP4 : Rat := ((327304398329219952315351211616115070380947842399362824402556087289906528947776509921 : Rat) / 2602760806560401247604932909409690007861869056044723932385652997550691831089924602583701603735521)
def q11EdgeS004G006082P00LogP5 : Rat := ((247565317133116369399321445301200486541036079623111247632000083135704364029609111010246280075179819497849 : Rat) / 3305923677006692788116704347359396204232137617831078777975192108580944486728201868121447565594881448284107269170364905849)
def q11EdgeS004G006082P00LogP6 : Rat := ((187252559269225593359250454731633876952529423320959766377775385204346882659371356543197744587841365046509389088223406111059281 : Rat) / 4199053301650300520698680743636234394736775766156140155015966344288901871241498411440168797115592918618122070853058605528417920266180097155001681)
theorem q11EdgeS004G006082P00LogH6_exact : hsum (q11EdgeS004G006082P00LogY ^ 2) 6 0 = q11EdgeS004G006082P00LogH6 := by
  have hBridge1 : q11EdgeS004G006082P00LogY = N3.frac (27502297787) (1127013925563) := rfl
  have hInt2 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27502297787 : Int) * (27502297787 : Int) * (1270160388412923304866969 : Int) = (756376383564825097369 : Int) * 1127013925563 * 1127013925563 := rfl
  have hBridge6 : (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogY) = N3.frac (756376383564825097369) (1270160388412923304866969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P00LogY ^ 2) = (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogY) := pow_two q11EdgeS004G006082P00LogY
  have hBridge8 : (q11EdgeS004G006082P00LogY ^ 2) = N3.frac (756376383564825097369) (1270160388412923304866969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G006082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G006082P00LogH5_exact : hsum (q11EdgeS004G006082P00LogY ^ 2) 5 1 = q11EdgeS004G006082P00LogH5 := by
  have hBridge1 : q11EdgeS004G006082P00LogY = N3.frac (27502297787) (1127013925563) := rfl
  have hInt2 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27502297787 : Int) * (27502297787 : Int) * (1270160388412923304866969 : Int) = (756376383564825097369 : Int) * 1127013925563 * 1127013925563 := rfl
  have hBridge6 : (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogY) = N3.frac (756376383564825097369) (1270160388412923304866969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P00LogY ^ 2) = (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogY) := pow_two q11EdgeS004G006082P00LogY
  have hBridge8 : (q11EdgeS004G006082P00LogY ^ 2) = N3.frac (756376383564825097369) (1270160388412923304866969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (756376383564825097369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1270160388412923304866969 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G006082P00LogY ^ 2) * q11EdgeS004G006082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082P00LogY ^ 2) * q11EdgeS004G006082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082P00LogY ^ 2) * q11EdgeS004G006082P00LogH6)) = q11EdgeS004G006082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P00LogY ^ 2) 5 0 q11EdgeS004G006082P00LogH6 q11EdgeS004G006082P00LogH5 q11EdgeS004G006082P00LogH6_exact hBridge32
theorem q11EdgeS004G006082P00LogH4_exact : hsum (q11EdgeS004G006082P00LogY ^ 2) 4 2 = q11EdgeS004G006082P00LogH4 := by
  have hBridge1 : q11EdgeS004G006082P00LogY = N3.frac (27502297787) (1127013925563) := rfl
  have hInt2 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27502297787 : Int) * (27502297787 : Int) * (1270160388412923304866969 : Int) = (756376383564825097369 : Int) * 1127013925563 * 1127013925563 := rfl
  have hBridge6 : (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogY) = N3.frac (756376383564825097369) (1270160388412923304866969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P00LogY ^ 2) = (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogY) := pow_two q11EdgeS004G006082P00LogY
  have hBridge8 : (q11EdgeS004G006082P00LogY ^ 2) = N3.frac (756376383564825097369) (1270160388412923304866969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P00LogH4 = N3.frac (1553174628888248864379220) (13971764272542156353536659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13971764272542156353536659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (756376383564825097369 : Int) * (1 : Int) * (13971764272542156353536659 : Int) = (756376383564825097369 : Int) * 1270160388412923304866969 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G006082P00LogY ^ 2) * q11EdgeS004G006082P00LogH5) = N3.frac (756376383564825097369) (13971764272542156353536659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13971764272542156353536659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13971764272542156353536659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13971764272542156353536659 + (756376383564825097369 : Int) * 9) * (13971764272542156353536659 : Int) = (1553174628888248864379220 : Int) * 9 * 13971764272542156353536659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082P00LogY ^ 2) * q11EdgeS004G006082P00LogH5)) = N3.frac (1553174628888248864379220) (13971764272542156353536659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13971764272542156353536659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13971764272542156353536659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1553174628888248864379220 : Int) * 13971764272542156353536659 = (1553174628888248864379220 : Int) * 13971764272542156353536659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082P00LogY ^ 2) * q11EdgeS004G006082P00LogH5)) = q11EdgeS004G006082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P00LogY ^ 2) 4 1 q11EdgeS004G006082P00LogH5 q11EdgeS004G006082P00LogH4 q11EdgeS004G006082P00LogH5_exact hBridge32
theorem q11EdgeS004G006082P00LogH3_exact : hsum (q11EdgeS004G006082P00LogY ^ 2) 3 3 = q11EdgeS004G006082P00LogH3 := by
  have hBridge1 : q11EdgeS004G006082P00LogY = N3.frac (27502297787) (1127013925563) := rfl
  have hInt2 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27502297787 : Int) * (27502297787 : Int) * (1270160388412923304866969 : Int) = (756376383564825097369 : Int) * 1127013925563 * 1127013925563 := rfl
  have hBridge6 : (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogY) = N3.frac (756376383564825097369) (1270160388412923304866969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P00LogY ^ 2) = (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogY) := pow_two q11EdgeS004G006082P00LogY
  have hBridge8 : (q11EdgeS004G006082P00LogY ^ 2) = N3.frac (756376383564825097369) (1270160388412923304866969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P00LogH3 = N3.frac (17754605027487852069592789291035271167356341621831) (124224670746581650970235967036365694497494618015997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P00LogH4 = N3.frac (1553174628888248864379220) (13971764272542156353536659) := rfl
  have hInt19 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13971764272542156353536659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17746381535225950138605138148052242071070659716571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (756376383564825097369 : Int) * (1553174628888248864379220 : Int) * (17746381535225950138605138148052242071070659716571 : Int) = (1174784608843132998235877569004156612240272180 : Int) * 1270160388412923304866969 * 13971764272542156353536659 := rfl
  have hBridge23 : ((q11EdgeS004G006082P00LogY ^ 2) * q11EdgeS004G006082P00LogH4) = N3.frac (1174784608843132998235877569004156612240272180) (17746381535225950138605138148052242071070659716571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17746381535225950138605138148052242071070659716571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (124224670746581650970235967036365694497494618015997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17746381535225950138605138148052242071070659716571 + (1174784608843132998235877569004156612240272180 : Int) * 7) * (124224670746581650970235967036365694497494618015997 : Int) = (17754605027487852069592789291035271167356341621831 : Int) * 7 * 17746381535225950138605138148052242071070659716571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082P00LogY ^ 2) * q11EdgeS004G006082P00LogH4)) = N3.frac (17754605027487852069592789291035271167356341621831) (124224670746581650970235967036365694497494618015997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (124224670746581650970235967036365694497494618015997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (124224670746581650970235967036365694497494618015997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17754605027487852069592789291035271167356341621831 : Int) * 124224670746581650970235967036365694497494618015997 = (17754605027487852069592789291035271167356341621831 : Int) * 124224670746581650970235967036365694497494618015997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082P00LogY ^ 2) * q11EdgeS004G006082P00LogH4)) = q11EdgeS004G006082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P00LogY ^ 2) 3 2 q11EdgeS004G006082P00LogH4 q11EdgeS004G006082P00LogH3 q11EdgeS004G006082P00LogH4_exact hBridge32
theorem q11EdgeS004G006082P00LogH2_exact : hsum (q11EdgeS004G006082P00LogY ^ 2) 2 4 = q11EdgeS004G006082P00LogH2 := by
  have hBridge1 : q11EdgeS004G006082P00LogY = N3.frac (27502297787) (1127013925563) := rfl
  have hInt2 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27502297787 : Int) * (27502297787 : Int) * (1270160388412923304866969 : Int) = (756376383564825097369 : Int) * 1127013925563 * 1127013925563 := rfl
  have hBridge6 : (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogY) = N3.frac (756376383564825097369) (1270160388412923304866969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P00LogY ^ 2) = (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogY) := pow_two q11EdgeS004G006082P00LogY
  have hBridge8 : (q11EdgeS004G006082P00LogY ^ 2) = N3.frac (756376383564825097369) (1270160388412923304866969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P00LogH2 = N3.frac (157852401865657226678916256045430783201665338251141308160858534190554216288) (788926280229728305303625364696816245805664729384107834565089087903994515465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P00LogH3 = N3.frac (17754605027487852069592789291035271167356341621831) (124224670746581650970235967036365694497494618015997) := rfl
  have hInt19 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (124224670746581650970235967036365694497494618015997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (157785256045945661060725072939363249161132945876821566913017817580798903093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (756376383564825097369 : Int) * (17754605027487852069592789291035271167356341621831 : Int) * (157785256045945661060725072939363249161132945876821566913017817580798903093 : Int) = (13429163942313123638236621213506808106478474863948249568143321951062639 : Int) * 1270160388412923304866969 * 124224670746581650970235967036365694497494618015997 := rfl
  have hBridge23 : ((q11EdgeS004G006082P00LogY ^ 2) * q11EdgeS004G006082P00LogH3) = N3.frac (13429163942313123638236621213506808106478474863948249568143321951062639) (157785256045945661060725072939363249161132945876821566913017817580798903093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157785256045945661060725072939363249161132945876821566913017817580798903093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (788926280229728305303625364696816245805664729384107834565089087903994515465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 157785256045945661060725072939363249161132945876821566913017817580798903093 + (13429163942313123638236621213506808106478474863948249568143321951062639 : Int) * 5) * (788926280229728305303625364696816245805664729384107834565089087903994515465 : Int) = (157852401865657226678916256045430783201665338251141308160858534190554216288 : Int) * 5 * 157785256045945661060725072939363249161132945876821566913017817580798903093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082P00LogY ^ 2) * q11EdgeS004G006082P00LogH3)) = N3.frac (157852401865657226678916256045430783201665338251141308160858534190554216288) (788926280229728305303625364696816245805664729384107834565089087903994515465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (788926280229728305303625364696816245805664729384107834565089087903994515465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (788926280229728305303625364696816245805664729384107834565089087903994515465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (157852401865657226678916256045430783201665338251141308160858534190554216288 : Int) * 788926280229728305303625364696816245805664729384107834565089087903994515465 = (157852401865657226678916256045430783201665338251141308160858534190554216288 : Int) * 788926280229728305303625364696816245805664729384107834565089087903994515465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082P00LogY ^ 2) * q11EdgeS004G006082P00LogH3)) = q11EdgeS004G006082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P00LogY ^ 2) 2 3 q11EdgeS004G006082P00LogH3 q11EdgeS004G006082P00LogH2 q11EdgeS004G006082P00LogH3_exact hBridge32
theorem q11EdgeS004G006082P00LogH1_exact : hsum (q11EdgeS004G006082P00LogY ^ 2) 1 5 = q11EdgeS004G006082P00LogH1 := by
  have hBridge1 : q11EdgeS004G006082P00LogY = N3.frac (27502297787) (1127013925563) := rfl
  have hInt2 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27502297787 : Int) * (27502297787 : Int) * (1270160388412923304866969 : Int) = (756376383564825097369 : Int) * 1127013925563 * 1127013925563 := rfl
  have hBridge6 : (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogY) = N3.frac (756376383564825097369) (1270160388412923304866969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P00LogY ^ 2) = (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogY) := pow_two q11EdgeS004G006082P00LogY
  have hBridge8 : (q11EdgeS004G006082P00LogY ^ 2) = N3.frac (756376383564825097369) (1270160388412923304866969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P00LogH1 = N3.frac (334140366004111660705919966848000526540568385690871871685354719788828519843310455525360648898471467) (1002062910525754480327899170122730653026819586577218713968476404057016354969620971994725117438175585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P00LogH2 = N3.frac (157852401865657226678916256045430783201665338251141308160858534190554216288) (788926280229728305303625364696816245805664729384107834565089087903994515465) := rfl
  have hInt19 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (788926280229728305303625364696816245805664729384107834565089087903994515465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1002062910525754480327899170122730653026819586577218713968476404057016354969620971994725117438175585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (756376383564825097369 : Int) * (157852401865657226678916256045430783201665338251141308160858534190554216288 : Int) * (1002062910525754480327899170122730653026819586577218713968476404057016354969620971994725117438175585 : Int) = (119395828860167263286910140423642198295190165132300362529251769823068186770131527118943085746272 : Int) * 1270160388412923304866969 * 788926280229728305303625364696816245805664729384107834565089087903994515465 := rfl
  have hBridge23 : ((q11EdgeS004G006082P00LogY ^ 2) * q11EdgeS004G006082P00LogH2) = N3.frac (119395828860167263286910140423642198295190165132300362529251769823068186770131527118943085746272) (1002062910525754480327899170122730653026819586577218713968476404057016354969620971994725117438175585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1002062910525754480327899170122730653026819586577218713968476404057016354969620971994725117438175585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1002062910525754480327899170122730653026819586577218713968476404057016354969620971994725117438175585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1002062910525754480327899170122730653026819586577218713968476404057016354969620971994725117438175585 + (119395828860167263286910140423642198295190165132300362529251769823068186770131527118943085746272 : Int) * 3) * (1002062910525754480327899170122730653026819586577218713968476404057016354969620971994725117438175585 : Int) = (334140366004111660705919966848000526540568385690871871685354719788828519843310455525360648898471467 : Int) * 3 * 1002062910525754480327899170122730653026819586577218713968476404057016354969620971994725117438175585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082P00LogY ^ 2) * q11EdgeS004G006082P00LogH2)) = N3.frac (334140366004111660705919966848000526540568385690871871685354719788828519843310455525360648898471467) (1002062910525754480327899170122730653026819586577218713968476404057016354969620971994725117438175585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1002062910525754480327899170122730653026819586577218713968476404057016354969620971994725117438175585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1002062910525754480327899170122730653026819586577218713968476404057016354969620971994725117438175585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (334140366004111660705919966848000526540568385690871871685354719788828519843310455525360648898471467 : Int) * 1002062910525754480327899170122730653026819586577218713968476404057016354969620971994725117438175585 = (334140366004111660705919966848000526540568385690871871685354719788828519843310455525360648898471467 : Int) * 1002062910525754480327899170122730653026819586577218713968476404057016354969620971994725117438175585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082P00LogY ^ 2) * q11EdgeS004G006082P00LogH2)) = q11EdgeS004G006082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P00LogY ^ 2) 1 4 q11EdgeS004G006082P00LogH2 q11EdgeS004G006082P00LogH1 q11EdgeS004G006082P00LogH2_exact hBridge32
theorem q11EdgeS004G006082P00LogH0_exact : hsum (q11EdgeS004G006082P00LogY ^ 2) 0 6 = q11EdgeS004G006082P00LogH0 := by
  have hBridge1 : q11EdgeS004G006082P00LogY = N3.frac (27502297787) (1127013925563) := rfl
  have hInt2 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27502297787 : Int) * (27502297787 : Int) * (1270160388412923304866969 : Int) = (756376383564825097369 : Int) * 1127013925563 * 1127013925563 := rfl
  have hBridge6 : (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogY) = N3.frac (756376383564825097369) (1270160388412923304866969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P00LogY ^ 2) = (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogY) := pow_two q11EdgeS004G006082P00LogY
  have hBridge8 : (q11EdgeS004G006082P00LogY ^ 2) = N3.frac (756376383564825097369) (1270160388412923304866969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082P00LogH0 = N3.frac (1273033351529217940430747226370792078714969476632724579950047220371948663783740074895692609383079123944382382660534032022188) (1272780615647576723424931173733367538629372982864965329520448961803663627390357719226757312754029357589381298630590488751865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082P00LogH1 = N3.frac (334140366004111660705919966848000526540568385690871871685354719788828519843310455525360648898471467) (1002062910525754480327899170122730653026819586577218713968476404057016354969620971994725117438175585) := rfl
  have hInt19 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1002062910525754480327899170122730653026819586577218713968476404057016354969620971994725117438175585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1272780615647576723424931173733367538629372982864965329520448961803663627390357719226757312754029357589381298630590488751865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (756376383564825097369 : Int) * (334140366004111660705919966848000526540568385690871871685354719788828519843310455525360648898471467 : Int) * (1272780615647576723424931173733367538629372982864965329520448961803663627390357719226757312754029357589381298630590488751865 : Int) = (252735881641217005816052637424540085596493767759250429598258568285036393382355668935296629049766355001084029943543270323 : Int) * 1270160388412923304866969 * 1002062910525754480327899170122730653026819586577218713968476404057016354969620971994725117438175585 := rfl
  have hBridge23 : ((q11EdgeS004G006082P00LogY ^ 2) * q11EdgeS004G006082P00LogH1) = N3.frac (252735881641217005816052637424540085596493767759250429598258568285036393382355668935296629049766355001084029943543270323) (1272780615647576723424931173733367538629372982864965329520448961803663627390357719226757312754029357589381298630590488751865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1272780615647576723424931173733367538629372982864965329520448961803663627390357719226757312754029357589381298630590488751865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1272780615647576723424931173733367538629372982864965329520448961803663627390357719226757312754029357589381298630590488751865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1272780615647576723424931173733367538629372982864965329520448961803663627390357719226757312754029357589381298630590488751865 + (252735881641217005816052637424540085596493767759250429598258568285036393382355668935296629049766355001084029943543270323 : Int) * 1) * (1272780615647576723424931173733367538629372982864965329520448961803663627390357719226757312754029357589381298630590488751865 : Int) = (1273033351529217940430747226370792078714969476632724579950047220371948663783740074895692609383079123944382382660534032022188 : Int) * 1 * 1272780615647576723424931173733367538629372982864965329520448961803663627390357719226757312754029357589381298630590488751865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082P00LogY ^ 2) * q11EdgeS004G006082P00LogH1)) = N3.frac (1273033351529217940430747226370792078714969476632724579950047220371948663783740074895692609383079123944382382660534032022188) (1272780615647576723424931173733367538629372982864965329520448961803663627390357719226757312754029357589381298630590488751865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1272780615647576723424931173733367538629372982864965329520448961803663627390357719226757312754029357589381298630590488751865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1272780615647576723424931173733367538629372982864965329520448961803663627390357719226757312754029357589381298630590488751865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1273033351529217940430747226370792078714969476632724579950047220371948663783740074895692609383079123944382382660534032022188 : Int) * 1272780615647576723424931173733367538629372982864965329520448961803663627390357719226757312754029357589381298630590488751865 = (1273033351529217940430747226370792078714969476632724579950047220371948663783740074895692609383079123944382382660534032022188 : Int) * 1272780615647576723424931173733367538629372982864965329520448961803663627390357719226757312754029357589381298630590488751865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082P00LogY ^ 2) * q11EdgeS004G006082P00LogH1)) = q11EdgeS004G006082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082P00LogY ^ 2) 0 5 q11EdgeS004G006082P00LogH1 q11EdgeS004G006082P00LogH0 q11EdgeS004G006082P00LogH1_exact hBridge32
theorem q11EdgeS004G006082P00LogP0_exact : (q11EdgeS004G006082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G006082P00LogP0 := by
  have hBridge1 : q11EdgeS004G006082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G006082P00LogP1_exact : (q11EdgeS004G006082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G006082P00LogP1 := by
  have hBridge1 : q11EdgeS004G006082P00LogP1 = N3.frac (756376383564825097369) (1270160388412923304866969) := rfl
  have hBridge2 : q11EdgeS004G006082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082P00LogY = N3.frac (27502297787) (1127013925563) := rfl
  have hInt4 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27502297787 : Int) * (27502297787 : Int) * (1270160388412923304866969 : Int) = (756376383564825097369 : Int) * 1127013925563 * 1127013925563 := rfl
  have hBridge8 : (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogY) = N3.frac (756376383564825097369) (1270160388412923304866969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P00LogY ^ 2) = (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogY) := pow_two q11EdgeS004G006082P00LogY
  have hBridge10 : (q11EdgeS004G006082P00LogY ^ 2) = N3.frac (756376383564825097369) (1270160388412923304866969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (756376383564825097369 : Int) * (1270160388412923304866969 : Int) = (756376383564825097369 : Int) * 1 * 1270160388412923304866969 := rfl
  have hBridge15 : (q11EdgeS004G006082P00LogP0 * (q11EdgeS004G006082P00LogY ^ 2)) = N3.frac (756376383564825097369) (1270160388412923304866969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (756376383564825097369 : Int) * 1270160388412923304866969 = (756376383564825097369 : Int) * 1270160388412923304866969 := rfl
  have hBridge19 : (q11EdgeS004G006082P00LogP0 * (q11EdgeS004G006082P00LogY ^ 2)) = q11EdgeS004G006082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P00LogY ^ 2) 0 q11EdgeS004G006082P00LogP0 q11EdgeS004G006082P00LogP1 q11EdgeS004G006082P00LogP0_exact hBridge19
theorem q11EdgeS004G006082P00LogP2_exact : (q11EdgeS004G006082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G006082P00LogP2 := by
  have hBridge1 : q11EdgeS004G006082P00LogP2 = N3.frac (572105233614603417670201463271900330722161) (1613307412293268194418648922550203824642787246961) := rfl
  have hBridge2 : q11EdgeS004G006082P00LogP1 = N3.frac (756376383564825097369) (1270160388412923304866969) := rfl
  have hBridge3 : q11EdgeS004G006082P00LogY = N3.frac (27502297787) (1127013925563) := rfl
  have hInt4 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27502297787 : Int) * (27502297787 : Int) * (1270160388412923304866969 : Int) = (756376383564825097369 : Int) * 1127013925563 * 1127013925563 := rfl
  have hBridge8 : (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogY) = N3.frac (756376383564825097369) (1270160388412923304866969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P00LogY ^ 2) = (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogY) := pow_two q11EdgeS004G006082P00LogY
  have hBridge10 : (q11EdgeS004G006082P00LogY ^ 2) = N3.frac (756376383564825097369) (1270160388412923304866969) := hBridge9.trans hBridge8
  have hInt11 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1613307412293268194418648922550203824642787246961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (756376383564825097369 : Int) * (756376383564825097369 : Int) * (1613307412293268194418648922550203824642787246961 : Int) = (572105233614603417670201463271900330722161 : Int) * 1270160388412923304866969 * 1270160388412923304866969 := rfl
  have hBridge15 : (q11EdgeS004G006082P00LogP1 * (q11EdgeS004G006082P00LogY ^ 2)) = N3.frac (572105233614603417670201463271900330722161) (1613307412293268194418648922550203824642787246961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1613307412293268194418648922550203824642787246961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1613307412293268194418648922550203824642787246961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (572105233614603417670201463271900330722161 : Int) * 1613307412293268194418648922550203824642787246961 = (572105233614603417670201463271900330722161 : Int) * 1613307412293268194418648922550203824642787246961 := rfl
  have hBridge19 : (q11EdgeS004G006082P00LogP1 * (q11EdgeS004G006082P00LogY ^ 2)) = q11EdgeS004G006082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P00LogY ^ 2) 1 q11EdgeS004G006082P00LogP1 q11EdgeS004G006082P00LogP2 q11EdgeS004G006082P00LogP1_exact hBridge19
theorem q11EdgeS004G006082P00LogP3_exact : (q11EdgeS004G006082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G006082P00LogP3 := by
  have hBridge1 : q11EdgeS004G006082P00LogP3 = N3.frac (432726887619923143318508136876799034310529296745470888911094409) (2049159169427865728061364583628094144949778517880799570298932695854531209) := rfl
  have hBridge2 : q11EdgeS004G006082P00LogP2 = N3.frac (572105233614603417670201463271900330722161) (1613307412293268194418648922550203824642787246961) := rfl
  have hBridge3 : q11EdgeS004G006082P00LogY = N3.frac (27502297787) (1127013925563) := rfl
  have hInt4 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27502297787 : Int) * (27502297787 : Int) * (1270160388412923304866969 : Int) = (756376383564825097369 : Int) * 1127013925563 * 1127013925563 := rfl
  have hBridge8 : (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogY) = N3.frac (756376383564825097369) (1270160388412923304866969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P00LogY ^ 2) = (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogY) := pow_two q11EdgeS004G006082P00LogY
  have hBridge10 : (q11EdgeS004G006082P00LogY ^ 2) = N3.frac (756376383564825097369) (1270160388412923304866969) := hBridge9.trans hBridge8
  have hInt11 : (1613307412293268194418648922550203824642787246961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2049159169427865728061364583628094144949778517880799570298932695854531209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (572105233614603417670201463271900330722161 : Int) * (756376383564825097369 : Int) * (2049159169427865728061364583628094144949778517880799570298932695854531209 : Int) = (432726887619923143318508136876799034310529296745470888911094409 : Int) * 1613307412293268194418648922550203824642787246961 * 1270160388412923304866969 := rfl
  have hBridge15 : (q11EdgeS004G006082P00LogP2 * (q11EdgeS004G006082P00LogY ^ 2)) = N3.frac (432726887619923143318508136876799034310529296745470888911094409) (2049159169427865728061364583628094144949778517880799570298932695854531209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2049159169427865728061364583628094144949778517880799570298932695854531209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2049159169427865728061364583628094144949778517880799570298932695854531209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (432726887619923143318508136876799034310529296745470888911094409 : Int) * 2049159169427865728061364583628094144949778517880799570298932695854531209 = (432726887619923143318508136876799034310529296745470888911094409 : Int) * 2049159169427865728061364583628094144949778517880799570298932695854531209 := rfl
  have hBridge19 : (q11EdgeS004G006082P00LogP2 * (q11EdgeS004G006082P00LogY ^ 2)) = q11EdgeS004G006082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P00LogY ^ 2) 2 q11EdgeS004G006082P00LogP2 q11EdgeS004G006082P00LogP3 q11EdgeS004G006082P00LogP2_exact hBridge19
theorem q11EdgeS004G006082P00LogP4_exact : (q11EdgeS004G006082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G006082P00LogP4 := by
  have hBridge1 : q11EdgeS004G006082P00LogP4 = N3.frac (327304398329219952315351211616115070380947842399362824402556087289906528947776509921) (2602760806560401247604932909409690007861869056044723932385652997550691831089924602583701603735521) := rfl
  have hBridge2 : q11EdgeS004G006082P00LogP3 = N3.frac (432726887619923143318508136876799034310529296745470888911094409) (2049159169427865728061364583628094144949778517880799570298932695854531209) := rfl
  have hBridge3 : q11EdgeS004G006082P00LogY = N3.frac (27502297787) (1127013925563) := rfl
  have hInt4 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27502297787 : Int) * (27502297787 : Int) * (1270160388412923304866969 : Int) = (756376383564825097369 : Int) * 1127013925563 * 1127013925563 := rfl
  have hBridge8 : (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogY) = N3.frac (756376383564825097369) (1270160388412923304866969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P00LogY ^ 2) = (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogY) := pow_two q11EdgeS004G006082P00LogY
  have hBridge10 : (q11EdgeS004G006082P00LogY ^ 2) = N3.frac (756376383564825097369) (1270160388412923304866969) := hBridge9.trans hBridge8
  have hInt11 : (2049159169427865728061364583628094144949778517880799570298932695854531209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2602760806560401247604932909409690007861869056044723932385652997550691831089924602583701603735521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (432726887619923143318508136876799034310529296745470888911094409 : Int) * (756376383564825097369 : Int) * (2602760806560401247604932909409690007861869056044723932385652997550691831089924602583701603735521 : Int) = (327304398329219952315351211616115070380947842399362824402556087289906528947776509921 : Int) * 2049159169427865728061364583628094144949778517880799570298932695854531209 * 1270160388412923304866969 := rfl
  have hBridge15 : (q11EdgeS004G006082P00LogP3 * (q11EdgeS004G006082P00LogY ^ 2)) = N3.frac (327304398329219952315351211616115070380947842399362824402556087289906528947776509921) (2602760806560401247604932909409690007861869056044723932385652997550691831089924602583701603735521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2602760806560401247604932909409690007861869056044723932385652997550691831089924602583701603735521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2602760806560401247604932909409690007861869056044723932385652997550691831089924602583701603735521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (327304398329219952315351211616115070380947842399362824402556087289906528947776509921 : Int) * 2602760806560401247604932909409690007861869056044723932385652997550691831089924602583701603735521 = (327304398329219952315351211616115070380947842399362824402556087289906528947776509921 : Int) * 2602760806560401247604932909409690007861869056044723932385652997550691831089924602583701603735521 := rfl
  have hBridge19 : (q11EdgeS004G006082P00LogP3 * (q11EdgeS004G006082P00LogY ^ 2)) = q11EdgeS004G006082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P00LogY ^ 2) 3 q11EdgeS004G006082P00LogP3 q11EdgeS004G006082P00LogP4 q11EdgeS004G006082P00LogP3_exact hBridge19
theorem q11EdgeS004G006082P00LogP5_exact : (q11EdgeS004G006082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G006082P00LogP5 := by
  have hBridge1 : q11EdgeS004G006082P00LogP5 = N3.frac (247565317133116369399321445301200486541036079623111247632000083135704364029609111010246280075179819497849) (3305923677006692788116704347359396204232137617831078777975192108580944486728201868121447565594881448284107269170364905849) := rfl
  have hBridge2 : q11EdgeS004G006082P00LogP4 = N3.frac (327304398329219952315351211616115070380947842399362824402556087289906528947776509921) (2602760806560401247604932909409690007861869056044723932385652997550691831089924602583701603735521) := rfl
  have hBridge3 : q11EdgeS004G006082P00LogY = N3.frac (27502297787) (1127013925563) := rfl
  have hInt4 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27502297787 : Int) * (27502297787 : Int) * (1270160388412923304866969 : Int) = (756376383564825097369 : Int) * 1127013925563 * 1127013925563 := rfl
  have hBridge8 : (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogY) = N3.frac (756376383564825097369) (1270160388412923304866969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P00LogY ^ 2) = (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogY) := pow_two q11EdgeS004G006082P00LogY
  have hBridge10 : (q11EdgeS004G006082P00LogY ^ 2) = N3.frac (756376383564825097369) (1270160388412923304866969) := hBridge9.trans hBridge8
  have hInt11 : (2602760806560401247604932909409690007861869056044723932385652997550691831089924602583701603735521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3305923677006692788116704347359396204232137617831078777975192108580944486728201868121447565594881448284107269170364905849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (327304398329219952315351211616115070380947842399362824402556087289906528947776509921 : Int) * (756376383564825097369 : Int) * (3305923677006692788116704347359396204232137617831078777975192108580944486728201868121447565594881448284107269170364905849 : Int) = (247565317133116369399321445301200486541036079623111247632000083135704364029609111010246280075179819497849 : Int) * 2602760806560401247604932909409690007861869056044723932385652997550691831089924602583701603735521 * 1270160388412923304866969 := rfl
  have hBridge15 : (q11EdgeS004G006082P00LogP4 * (q11EdgeS004G006082P00LogY ^ 2)) = N3.frac (247565317133116369399321445301200486541036079623111247632000083135704364029609111010246280075179819497849) (3305923677006692788116704347359396204232137617831078777975192108580944486728201868121447565594881448284107269170364905849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3305923677006692788116704347359396204232137617831078777975192108580944486728201868121447565594881448284107269170364905849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3305923677006692788116704347359396204232137617831078777975192108580944486728201868121447565594881448284107269170364905849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (247565317133116369399321445301200486541036079623111247632000083135704364029609111010246280075179819497849 : Int) * 3305923677006692788116704347359396204232137617831078777975192108580944486728201868121447565594881448284107269170364905849 = (247565317133116369399321445301200486541036079623111247632000083135704364029609111010246280075179819497849 : Int) * 3305923677006692788116704347359396204232137617831078777975192108580944486728201868121447565594881448284107269170364905849 := rfl
  have hBridge19 : (q11EdgeS004G006082P00LogP4 * (q11EdgeS004G006082P00LogY ^ 2)) = q11EdgeS004G006082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P00LogY ^ 2) 4 q11EdgeS004G006082P00LogP4 q11EdgeS004G006082P00LogP5 q11EdgeS004G006082P00LogP4_exact hBridge19
theorem q11EdgeS004G006082P00LogP6_exact : (q11EdgeS004G006082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G006082P00LogP6 := by
  have hBridge1 : q11EdgeS004G006082P00LogP6 = N3.frac (187252559269225593359250454731633876952529423320959766377775385204346882659371356543197744587841365046509389088223406111059281) (4199053301650300520698680743636234394736775766156140155015966344288901871241498411440168797115592918618122070853058605528417920266180097155001681) := rfl
  have hBridge2 : q11EdgeS004G006082P00LogP5 = N3.frac (247565317133116369399321445301200486541036079623111247632000083135704364029609111010246280075179819497849) (3305923677006692788116704347359396204232137617831078777975192108580944486728201868121447565594881448284107269170364905849) := rfl
  have hBridge3 : q11EdgeS004G006082P00LogY = N3.frac (27502297787) (1127013925563) := rfl
  have hInt4 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27502297787 : Int) * (27502297787 : Int) * (1270160388412923304866969 : Int) = (756376383564825097369 : Int) * 1127013925563 * 1127013925563 := rfl
  have hBridge8 : (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogY) = N3.frac (756376383564825097369) (1270160388412923304866969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P00LogY ^ 2) = (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogY) := pow_two q11EdgeS004G006082P00LogY
  have hBridge10 : (q11EdgeS004G006082P00LogY ^ 2) = N3.frac (756376383564825097369) (1270160388412923304866969) := hBridge9.trans hBridge8
  have hInt11 : (3305923677006692788116704347359396204232137617831078777975192108580944486728201868121447565594881448284107269170364905849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4199053301650300520698680743636234394736775766156140155015966344288901871241498411440168797115592918618122070853058605528417920266180097155001681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (247565317133116369399321445301200486541036079623111247632000083135704364029609111010246280075179819497849 : Int) * (756376383564825097369 : Int) * (4199053301650300520698680743636234394736775766156140155015966344288901871241498411440168797115592918618122070853058605528417920266180097155001681 : Int) = (187252559269225593359250454731633876952529423320959766377775385204346882659371356543197744587841365046509389088223406111059281 : Int) * 3305923677006692788116704347359396204232137617831078777975192108580944486728201868121447565594881448284107269170364905849 * 1270160388412923304866969 := rfl
  have hBridge15 : (q11EdgeS004G006082P00LogP5 * (q11EdgeS004G006082P00LogY ^ 2)) = N3.frac (187252559269225593359250454731633876952529423320959766377775385204346882659371356543197744587841365046509389088223406111059281) (4199053301650300520698680743636234394736775766156140155015966344288901871241498411440168797115592918618122070853058605528417920266180097155001681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4199053301650300520698680743636234394736775766156140155015966344288901871241498411440168797115592918618122070853058605528417920266180097155001681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4199053301650300520698680743636234394736775766156140155015966344288901871241498411440168797115592918618122070853058605528417920266180097155001681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (187252559269225593359250454731633876952529423320959766377775385204346882659371356543197744587841365046509389088223406111059281 : Int) * 4199053301650300520698680743636234394736775766156140155015966344288901871241498411440168797115592918618122070853058605528417920266180097155001681 = (187252559269225593359250454731633876952529423320959766377775385204346882659371356543197744587841365046509389088223406111059281 : Int) * 4199053301650300520698680743636234394736775766156140155015966344288901871241498411440168797115592918618122070853058605528417920266180097155001681 := rfl
  have hBridge19 : (q11EdgeS004G006082P00LogP5 * (q11EdgeS004G006082P00LogY ^ 2)) = q11EdgeS004G006082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P00LogY ^ 2) 5 q11EdgeS004G006082P00LogP5 q11EdgeS004G006082P00LogP6 q11EdgeS004G006082P00LogP5_exact hBridge19
def q11EdgeS004G006082P00LogPositive : QI := ⟨((1577919754607 : Rat) / 1099511627776), ((1577919754609 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G006082P00LogPositive_exact : logPos q11EdgeS004G006082P00LogArgument q11EdgeS004G006082P00LogK = q11EdgeS004G006082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G006082P00LogArgument q11EdgeS004G006082P00LogK q11EdgeS004G006082P00LogDown q11EdgeS004G006082P00LogUp q11EdgeS004G006082P00LogY q11EdgeS004G006082P00LogH0 q11EdgeS004G006082P00LogP6 q11EdgeS004G006082P00LogPositive
    q11EdgeS004G006082P00LogDown_exact q11EdgeS004G006082P00LogUp_exact q11EdgeS004G006082P00LogY_exact q11EdgeS004G006082P00LogH0_exact q11EdgeS004G006082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P00LogDown = N3.frac (577258111675) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G006082P00LogUp = N3.frac (1154516223351) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G006082P00LogY = N3.frac (27502297787) (1127013925563) := rfl
  have hBridge7 : q11EdgeS004G006082P00LogH0 = N3.frac (1273033351529217940430747226370792078714969476632724579950047220371948663783740074895692609383079123944382382660534032022188) (1272780615647576723424931173733367538629372982864965329520448961803663627390357719226757312754029357589381298630590488751865) := rfl
  have hBridge8 : q11EdgeS004G006082P00LogP6 = N3.frac (187252559269225593359250454731633876952529423320959766377775385204346882659371356543197744587841365046509389088223406111059281) (4199053301650300520698680743636234394736775766156140155015966344288901871241498411440168797115592918618122070853058605528417920266180097155001681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (577258111675 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 577258111674 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G006082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1127013925563 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1127013925562 rfl
  have hInt15 : (0 : Int) * 1127013925563 ≤ (27502297787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27502297787 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G006082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1272780615647576723424931173733367538629372982864965329520448961803663627390357719226757312754029357589381298630590488751865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1434441478021467346415356820252335703990164689955939310364735032724534789580407182520567119994035552942555684014080582924930169887424995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27502297787 : Int) * (1273033351529217940430747226370792078714969476632724579950047220371948663783740074895692609383079123944382382660534032022188 : Int) * (1434441478021467346415356820252335703990164689955939310364735032724534789580407182520567119994035552942555684014080582924930169887424995 : Int) = (35011342326539203628949237270573823027879834840968729426940688239380945052857161708387021106868512425701486313726592281122008167297956 : Int) * 1127013925563 * 1272780615647576723424931173733367538629372982864965329520448961803663627390357719226757312754029357589381298630590488751865 := rfl
  have hBridge21 : (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogH0) = N3.frac (35011342326539203628949237270573823027879834840968729426940688239380945052857161708387021106868512425701486313726592281122008167297956) (1434441478021467346415356820252335703990164689955939310364735032724534789580407182520567119994035552942555684014080582924930169887424995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1434441478021467346415356820252335703990164689955939310364735032724534789580407182520567119994035552942555684014080582924930169887424995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1434441478021467346415356820252335703990164689955939310364735032724534789580407182520567119994035552942555684014080582924930169887424995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (35011342326539203628949237270573823027879834840968729426940688239380945052857161708387021106868512425701486313726592281122008167297956 : Int) * (1434441478021467346415356820252335703990164689955939310364735032724534789580407182520567119994035552942555684014080582924930169887424995 : Int) = (70022684653078407257898474541147646055759669681937458853881376478761890105714323416774042213737024851402972627453184562244016334595912 : Int) * 1 * 1434441478021467346415356820252335703990164689955939310364735032724534789580407182520567119994035552942555684014080582924930169887424995 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogH0)) = N3.frac (70022684653078407257898474541147646055759669681937458853881376478761890105714323416774042213737024851402972627453184562244016334595912) (1434441478021467346415356820252335703990164689955939310364735032724534789580407182520567119994035552942555684014080582924930169887424995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4199053301650300520698680743636234394736775766156140155015966344288901871241498411440168797115592918618122070853058605528417920266180097155001681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4732391545141181176091283120360748556099492962297318435300559574618925683682377501067413144340588086690094144383236403161880974272023965161399172583673871403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27502297787 : Int) * (187252559269225593359250454731633876952529423320959766377775385204346882659371356543197744587841365046509389088223406111059281 : Int) * (4732391545141181176091283120360748556099492962297318435300559574618925683682377501067413144340588086690094144383236403161880974272023965161399172583673871403 : Int) = (5149875646400109373447875677144558053005780263052417973567528982488581813743177533869175300881580801025674323595768529649787940072111147 : Int) * 1127013925563 * 4199053301650300520698680743636234394736775766156140155015966344288901871241498411440168797115592918618122070853058605528417920266180097155001681 := rfl
  have hBridge31 : (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogP6) = N3.frac (5149875646400109373447875677144558053005780263052417973567528982488581813743177533869175300881580801025674323595768529649787940072111147) (4732391545141181176091283120360748556099492962297318435300559574618925683682377501067413144340588086690094144383236403161880974272023965161399172583673871403) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1127013925563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (27502297787 : Int) * (27502297787 : Int) * (1270160388412923304866969 : Int) = (756376383564825097369 : Int) * 1127013925563 * 1127013925563 := rfl
  have hBridge36 : (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogY) = N3.frac (756376383564825097369) (1270160388412923304866969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G006082P00LogY ^ 2) = (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogY) := pow_two q11EdgeS004G006082P00LogY
  have hBridge38 : (q11EdgeS004G006082P00LogY ^ 2) = N3.frac (756376383564825097369) (1270160388412923304866969) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1270160388412923304866969 - (756376383564825097369 : Int) * 1) * (1270160388412923304866969 : Int) = (1269404012029358479769600 : Int) * 1 * 1270160388412923304866969 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G006082P00LogY ^ 2)) = N3.frac (1269404012029358479769600) (1270160388412923304866969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4732391545141181176091283120360748556099492962297318435300559574618925683682377501067413144340588086690094144383236403161880974272023965161399172583673871403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1270160388412923304866969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4729573421355255825402119839387324787797670252736489578838835154327751173460915123830368705912401951958915374739234616250010201013726271662889864480895795200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1269404012029358479769600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (5149875646400109373447875677144558053005780263052417973567528982488581813743177533869175300881580801025674323595768529649787940072111147 : Int) * 1270160388412923304866969 * (4729573421355255825402119839387324787797670252736489578838835154327751173460915123830368705912401951958915374739234616250010201013726271662889864480895795200 : Int) = (5149875646400109373447875677144558053005780263052417973567528982488581813743177533869175300881580801025674323595768529649787940072111147 : Int) * 4732391545141181176091283120360748556099492962297318435300559574618925683682377501067413144340588086690094144383236403161880974272023965161399172583673871403 * (1269404012029358479769600 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogP6) / ((1 : Rat) - (q11EdgeS004G006082P00LogY ^ 2))) = N3.frac (5149875646400109373447875677144558053005780263052417973567528982488581813743177533869175300881580801025674323595768529649787940072111147) (4729573421355255825402119839387324787797670252736489578838835154327751173460915123830368705912401951958915374739234616250010201013726271662889864480895795200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4729573421355255825402119839387324787797670252736489578838835154327751173460915123830368705912401951958915374739234616250010201013726271662889864480895795200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2364786710677627912701059919693662393898835126368244789419417577163875586730457561915184352956200975979457687369617308125005100506863135831444932240447897600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (5149875646400109373447875677144558053005780263052417973567528982488581813743177533869175300881580801025674323595768529649787940072111147 : Int) * (2364786710677627912701059919693662393898835126368244789419417577163875586730457561915184352956200975979457687369617308125005100506863135831444932240447897600 : Int) = (5149875646400109373447875677144558053005780263052417973567528982488581813743177533869175300881580801025674323595768529649787940072111147 : Int) * 1 * 4729573421355255825402119839387324787797670252736489578838835154327751173460915123830368705912401951958915374739234616250010201013726271662889864480895795200 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogP6) / ((1 : Rat) - (q11EdgeS004G006082P00LogY ^ 2)))) = N3.frac (5149875646400109373447875677144558053005780263052417973567528982488581813743177533869175300881580801025674323595768529649787940072111147) (2364786710677627912701059919693662393898835126368244789419417577163875586730457561915184352956200975979457687369617308125005100506863135831444932240447897600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G006082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G006082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G006082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G006082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1154516223351 : Int) * 549755813888 - (577258111675 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G006082P00LogUp - q11EdgeS004G006082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1154516223350 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (577258111675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1154516223350 : Int) = (1 : Int) * 1099511627776 * (577258111675 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G006082P00LogUp - q11EdgeS004G006082P00LogDown) / q11EdgeS004G006082P00LogDown) = N3.frac (1) (1154516223350) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1434441478021467346415356820252335703990164689955939310364735032724534789580407182520567119994035552942555684014080582924930169887424995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2364786710677627912701059919693662393898835126368244789419417577163875586730457561915184352956200975979457687369617308125005100506863135831444932240447897600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1238697800831138430462459957934775539661294590002413937314933016609649116858811103860334661072295749322573074336466209017859814551214023530756869268806041600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((70022684653078407257898474541147646055759669681937458853881376478761890105714323416774042213737024851402972627453184562244016334595912 : Int) * 2364786710677627912701059919693662393898835126368244789419417577163875586730457561915184352956200975979457687369617308125005100506863135831444932240447897600 - (5149875646400109373447875677144558053005780263052417973567528982488581813743177533869175300881580801025674323595768529649787940072111147 : Int) * 1434441478021467346415356820252335703990164689955939310364735032724534789580407182520567119994035552942555684014080582924930169887424995) * (1238697800831138430462459957934775539661294590002413937314933016609649116858811103860334661072295749322573074336466209017859814551214023530756869268806041600 : Int) = (60467399205227427136449878120631427853475795877645949658030088179569063297305987203623388881891977160450195335816900154258255581974543747827546471556011083 : Int) * 1434441478021467346415356820252335703990164689955939310364735032724534789580407182520567119994035552942555684014080582924930169887424995 * 2364786710677627912701059919693662393898835126368244789419417577163875586730457561915184352956200975979457687369617308125005100506863135831444932240447897600 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogP6) / ((1 : Rat) - (q11EdgeS004G006082P00LogY ^ 2))))) = N3.frac (60467399205227427136449878120631427853475795877645949658030088179569063297305987203623388881891977160450195335816900154258255581974543747827546471556011083) (1238697800831138430462459957934775539661294590002413937314933016609649116858811103860334661072295749322573074336466209017859814551214023530756869268806041600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G006082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1238697800831138430462459957934775539661294590002413937314933016609649116858811103860334661072295749322573074336466209017859814551214023530756869268806041600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (23626285568831223115205001028724203866220371055649069544123325664704305970360014035422032567449488626910649763802837543828197756790428610434663186432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((60467399205227427136449878120631427853475795877645949658030088179569063297305987203623388881891977160450195335816900154258255581974543747827546471556011083 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1238697800831138430462459957934775539661294590002413937314933016609649116858811103860334661072295749322573074336466209017859814551214023530756869268806041600) * (23626285568831223115205001028724203866220371055649069544123325664704305970360014035422032567449488626910649763802837543828197756790428610434663186432000000000000000000000 : Int) = (33906310570317153785455871695685801800716518097241941194505594762740302579839612710670377856189498073442459215130707636836042070669355293225147851333570450684452267069663 : Int) * 1238697800831138430462459957934775539661294590002413937314933016609649116858811103860334661072295749322573074336466209017859814551214023530756869268806041600 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogP6) / ((1 : Rat) - (q11EdgeS004G006082P00LogY ^ 2))))) + ((q11EdgeS004G006082P00LogK : Rat) * L2.lo)) = N3.frac (33906310570317153785455871695685801800716518097241941194505594762740302579839612710670377856189498073442459215130707636836042070669355293225147851333570450684452267069663) (23626285568831223115205001028724203866220371055649069544123325664704305970360014035422032567449488626910649763802837543828197756790428610434663186432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1434441478021467346415356820252335703990164689955939310364735032724534789580407182520567119994035552942555684014080582924930169887424995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2364786710677627912701059919693662393898835126368244789419417577163875586730457561915184352956200975979457687369617308125005100506863135831444932240447897600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (26012653817453907039711659116630286332887186390050692683613593348802631454035033181067027882518210735774034561065790389375056105575494494145894254644926873600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((70022684653078407257898474541147646055759669681937458853881376478761890105714323416774042213737024851402972627453184562244016334595912 : Int) * 2364786710677627912701059919693662393898835126368244789419417577163875586730457561915184352956200975979457687369617308125005100506863135831444932240447897600 + (5149875646400109373447875677144558053005780263052417973567528982488581813743177533869175300881580801025674323595768529649787940072111147 : Int) * 1434441478021467346415356820252335703990164689955939310364735032724534789580407182520567119994035552942555684014080582924930169887424995) * (26012653817453907039711659116630286332887186390050692683613593348802631454035033181067027882518210735774034561065790389375056105575494494145894254644926873600 : Int) = (1269815383309775969978744704754062391138844978327745219984759017558103524661911368890839966422081426114575958671549680861988202340572326356673810584262677977 : Int) * 1434441478021467346415356820252335703990164689955939310364735032724534789580407182520567119994035552942555684014080582924930169887424995 * 2364786710677627912701059919693662393898835126368244789419417577163875586730457561915184352956200975979457687369617308125005100506863135831444932240447897600 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogP6) / ((1 : Rat) - (q11EdgeS004G006082P00LogY ^ 2))))) = N3.frac (1269815383309775969978744704754062391138844978327745219984759017558103524661911368890839966422081426114575958671549680861988202340572326356673810584262677977) (26012653817453907039711659116630286332887186390050692683613593348802631454035033181067027882518210735774034561065790389375056105575494494145894254644926873600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (26012653817453907039711659116630286332887186390050692683613593348802631454035033181067027882518210735774034561065790389375056105575494494145894254644926873600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1154516223350 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (26012653817453907039711659116630286332887186390050692683613593348802631454035033181067027882518210735774034561065790389375056105575494494145894254644926873600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1269815383309775969978744704754062391138844978327745219984759017558103524661911368890839966422081426114575958671549680861988202340572326356673810584262677977 : Int) * 1154516223350 + (1 : Int) * 26012653817453907039711659116630286332887186390050692683613593348802631454035033181067027882518210735774034561065790389375056105575494494145894254644926873600) * (26012653817453907039711659116630286332887186390050692683613593348802631454035033181067027882518210735774034561065790389375056105575494494145894254644926873600 : Int) = (1269815383332307185470870346038764966225123679370034203935441491684649191577595452815181325640511007381766049331936618387014528675369825246731737368913515993 : Int) * 26012653817453907039711659116630286332887186390050692683613593348802631454035033181067027882518210735774034561065790389375056105575494494145894254644926873600 * 1154516223350 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogP6) / ((1 : Rat) - (q11EdgeS004G006082P00LogY ^ 2))))) + ((q11EdgeS004G006082P00LogUp - q11EdgeS004G006082P00LogDown) / q11EdgeS004G006082P00LogDown)) = N3.frac (1269815383332307185470870346038764966225123679370034203935441491684649191577595452815181325640511007381766049331936618387014528675369825246731737368913515993) (26012653817453907039711659116630286332887186390050692683613593348802631454035033181067027882518210735774034561065790389375056105575494494145894254644926873600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G006082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (26012653817453907039711659116630286332887186390050692683613593348802631454035033181067027882518210735774034561065790389375056105575494494145894254644926873600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (496151996945455685419305021603208281190627792168630460426589838958790425377560294743862683916439261165123645039859588420392152892599000819127926915072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1269815383332307185470870346038764966225123679370034203935441491684649191577595452815181325640511007381766049331936618387014528675369825246731737368913515993 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 26012653817453907039711659116630286332887186390050692683613593348802631454035033181067027882518210735774034561065790389375056105575494494145894254644926873600) * (496151996945455685419305021603208281190627792168630460426589838958790425377560294743862683916439261165123645039859588420392152892599000819127926915072000000000000000000000 : Int) = (712032521977089978328371680036060712238675787897548176770228909937395754653114199310794690313476498447901651815566251223989074008654315530155155920130457679367771528699317 : Int) * 26012653817453907039711659116630286332887186390050692683613593348802631454035033181067027882518210735774034561065790389375056105575494494145894254644926873600 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogP6) / ((1 : Rat) - (q11EdgeS004G006082P00LogY ^ 2))))) + ((q11EdgeS004G006082P00LogUp - q11EdgeS004G006082P00LogDown) / q11EdgeS004G006082P00LogDown)) + ((q11EdgeS004G006082P00LogK : Rat) * L2.hi)) = N3.frac (712032521977089978328371680036060712238675787897548176770228909937395754653114199310794690313476498447901651815566251223989074008654315530155155920130457679367771528699317) (496151996945455685419305021603208281190627792168630460426589838958790425377560294743862683916439261165123645039859588420392152892599000819127926915072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (23626285568831223115205001028724203866220371055649069544123325664704305970360014035422032567449488626910649763802837543828197756790428610434663186432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1577919754607 : Int) * 23626285568831223115205001028724203866220371055649069544123325664704305970360014035422032567449488626910649763802837543828197756790428610434663186432000000000000000000000 ≤ (33906310570317153785455871695685801800716518097241941194505594762740302579839612710670377856189498073442459215130707636836042070669355293225147851333570450684452267069663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2939681477964448596822931689642223515183662697960933324646965951506410296397446332840993404644475686159794092674463785059483431048364136564766693812045500738646717759488 rfl
  have hInt114 : (33906310570317153785455871695685801800716518097241941194505594762740302579839612710670377856189498073442459215130707636836042070669355293225147851333570450684452267069663 : Int) * 1099511627776 < ((1577919754607 : Int)+1) * 23626285568831223115205001028724203866220371055649069544123325664704305970360014035422032567449488626910649763802837543828197756790428610434663186432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20686604090866774518382069339081980351036708357688136219476359713197895673962567702581039162805012940750855671128373758768714325742064473869896492619954499261353282240511 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogP6) / ((1 : Rat) - (q11EdgeS004G006082P00LogY ^ 2))))) + ((q11EdgeS004G006082P00LogK : Rat) * L2.lo))) = N3.frac (1577919754607) 1099511627776 := root129_rdn_cert (1577919754607 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (496151996945455685419305021603208281190627792168630460426589838958790425377560294743862683916439261165123645039859588420392152892599000819127926915072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1577919754609 : Int)-1) * 496151996945455685419305021603208281190627792168630460426589838958790425377560294743862683916439261165123645039859588420392152892599000819127926915072000000000000000000000 < (712032521977089978328371680036060712238675787897548176770228909937395754653114199310794690313476498447901651815566251223989074008654315530155155920130457679367771528699317 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38095153876286085952406290479472685762316288256685413279282216697643479870808855232257163164356570018696479377314907875807227983682469191553872665761964073853934729428991 rfl
  have hInt118 : (712032521977089978328371680036060712238675787897548176770228909937395754653114199310794690313476498447901651815566251223989074008654315530155155920130457679367771528699317 : Int) * 1099511627776 ≤ (1577919754609 : Int) * 496151996945455685419305021603208281190627792168630460426589838958790425377560294743862683916439261165123645039859588420392152892599000819127926915072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 458056843069169599466898731123735595428311503911945047147307622261146945506751439511605520752082691146427165662544680544584924908916531627574054249310035926146065270571008 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogP6) / ((1 : Rat) - (q11EdgeS004G006082P00LogY ^ 2))))) + ((q11EdgeS004G006082P00LogUp - q11EdgeS004G006082P00LogDown) / q11EdgeS004G006082P00LogDown)) + ((q11EdgeS004G006082P00LogK : Rat) * L2.hi))) = N3.frac (1577919754609) 1099511627776 := root129_rup_cert (1577919754609 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G006082P00LogPositive.lo = N3.frac (1577919754607) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G006082P00LogPositive.hi = N3.frac (1577919754609) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1577919754607 : Int) * 1099511627776 = (1577919754607 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogP6) / ((1 : Rat) - (q11EdgeS004G006082P00LogY ^ 2))))) + ((q11EdgeS004G006082P00LogK : Rat) * L2.lo))) = q11EdgeS004G006082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1577919754609 : Int) * 1099511627776 = (1577919754609 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082P00LogY * q11EdgeS004G006082P00LogP6) / ((1 : Rat) - (q11EdgeS004G006082P00LogY ^ 2))))) + ((q11EdgeS004G006082P00LogUp - q11EdgeS004G006082P00LogDown) / q11EdgeS004G006082P00LogDown)) + ((q11EdgeS004G006082P00LogK : Rat) * L2.hi))) = q11EdgeS004G006082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G006082P00LogValue : QI := ⟨((1577919754607 : Rat) / 1099511627776), ((1577919754609 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G006082P00LogValue_exact : logI q11EdgeS004G006082P00LogArgument = q11EdgeS004G006082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G006082P00LogArgument q11EdgeS004G006082P00LogK q11EdgeS004G006082P00LogPositive q11EdgeS004G006082P00LogValue q11EdgeS004G006082P00LogK_exact q11EdgeS004G006082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P00LogArgument = N3.frac (7740532612382348467739294067907025512233921) (1842937639238312068403657790713748025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1842937639238312068403657790713748025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1842937639238312068403657790713748024999999 rfl
  have hInt7 : (0 : Int) * 1842937639238312068403657790713748025000000 < (7740532612382348467739294067907025512233921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7740532612382348467739294067907025512233920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G006082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082P00LogPositive.lo = N3.frac (1577919754607) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G006082P00LogPositive.hi = N3.frac (1577919754609) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G006082P00LogValue.lo = N3.frac (1577919754607) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G006082P00LogValue.hi = N3.frac (1577919754609) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1577919754607 : Int) * 1099511627776 = (1577919754607 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G006082P00LogPositive.lo = q11EdgeS004G006082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1577919754609 : Int) * 1099511627776 = (1577919754609 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G006082P00LogPositive.hi = q11EdgeS004G006082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G006082P00AtanMagnitude : Rat := ((884153044378643027637 : Rat) / 279879569225000000000)
def q11EdgeS004G006082P00AtanReduced : Rat := ((279879569225000000000 : Rat) / 884153044378643027637)
def q11EdgeS004G006082P00AtanRatio : Rat := ((235365232521356972363 : Rat) / 3816491746739572110548)
def q11EdgeS004G006082P00AtanDown : Rat := ((16951878001 : Rat) / 274877906944)
def q11EdgeS004G006082P00AtanUp : Rat := ((67807512005 : Rat) / 1099511627776)
def q11EdgeS004G006082P00AtanIndex : Nat := 1
theorem q11EdgeS004G006082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G006082P00AtanArgument = q11EdgeS004G006082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G006082P00AtanArgument = N3.frac (884153044378643027637) (279879569225000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (279879569225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279879569224999999999 rfl
  have hInt5 : (0 : Int) * 279879569225000000000 ≤ (884153044378643027637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 884153044378643027637 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G006082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G006082P00AtanMagnitude = N3.frac (884153044378643027637) (279879569225000000000) := rfl
  have hInt8 : (279879569225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (279879569225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (884153044378643027637 : Int) * 279879569225000000000 = (884153044378643027637 : Int) * 279879569225000000000 := rfl
  have hBridge11 : q11EdgeS004G006082P00AtanArgument = q11EdgeS004G006082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G006082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G006082P00AtanMagnitude = q11EdgeS004G006082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G006082P00AtanMagnitude = N3.frac (884153044378643027637) (279879569225000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (279879569225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279879569224999999999 rfl
  have hInt5 : (1 : Int) * 279879569225000000000 < (884153044378643027637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 604273475153643027636 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G006082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (279879569225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (884153044378643027637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (884153044378643027637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 279879569225000000000 * (884153044378643027637 : Int) = (279879569225000000000 : Int) * 1 * (884153044378643027637 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G006082P00AtanMagnitude) = N3.frac (279879569225000000000) (884153044378643027637) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G006082P00AtanReduced = N3.frac (279879569225000000000) (884153044378643027637) := rfl
  have hInt14 : (884153044378643027637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (884153044378643027637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (279879569225000000000 : Int) * 884153044378643027637 = (279879569225000000000 : Int) * 884153044378643027637 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G006082P00AtanMagnitude) = q11EdgeS004G006082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G006082P00AtanIndex_exact : atIdx q11EdgeS004G006082P00AtanReduced = q11EdgeS004G006082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G006082P00AtanReduced = N3.frac (279879569225000000000) (884153044378643027637) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (884153044378643027637 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 884153044378643027636 rfl
  have hInt12 : (1 : Int) * 884153044378643027637 ≤ (279879569225000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1354883509421356972363 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G006082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (884153044378643027637 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 884153044378643027636 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (279879569225000000000 : Int) * 8 < (3 : Int) * 884153044378643027637 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 413422579335929082910 rfl
  have hBridge25 : q11EdgeS004G006082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G006082P00AtanIndex]
theorem q11EdgeS004G006082P00AtanRatio_exact : (q11EdgeS004G006082P00AtanReduced - (q11EdgeS004G006082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G006082P00AtanReduced * ((q11EdgeS004G006082P00AtanIndex : Rat) / 4)) = q11EdgeS004G006082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G006082P00AtanReduced = N3.frac (279879569225000000000) (884153044378643027637) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G006082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G006082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G006082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G006082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (884153044378643027637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3536612177514572110548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((279879569225000000000 : Int) * 4 - (1 : Int) * 884153044378643027637) * (3536612177514572110548 : Int) = (235365232521356972363 : Int) * 884153044378643027637 * 4 := rfl
  have hBridge16 : (q11EdgeS004G006082P00AtanReduced - ((q11EdgeS004G006082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (235365232521356972363) (3536612177514572110548) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (884153044378643027637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (884153044378643027637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (279879569225000000000 : Int) * (1 : Int) * (884153044378643027637 : Int) = (69969892306250000000 : Int) * 884153044378643027637 * 4 := rfl
  have hBridge22 : (q11EdgeS004G006082P00AtanReduced * ((q11EdgeS004G006082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (69969892306250000000) (884153044378643027637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (884153044378643027637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (884153044378643027637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 884153044378643027637 + (69969892306250000000 : Int) * 1) * (884153044378643027637 : Int) = (954122936684893027637 : Int) * 1 * 884153044378643027637 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G006082P00AtanReduced * ((q11EdgeS004G006082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (954122936684893027637) (884153044378643027637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3536612177514572110548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (884153044378643027637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3816491746739572110548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (954122936684893027637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (235365232521356972363 : Int) * 884153044378643027637 * (3816491746739572110548 : Int) = (235365232521356972363 : Int) * 3536612177514572110548 * (954122936684893027637 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G006082P00AtanReduced - ((q11EdgeS004G006082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082P00AtanReduced * ((q11EdgeS004G006082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (235365232521356972363) (3816491746739572110548) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G006082P00AtanRatio = N3.frac (235365232521356972363) (3816491746739572110548) := rfl
  have hInt35 : (3816491746739572110548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3816491746739572110548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (235365232521356972363 : Int) * 3816491746739572110548 = (235365232521356972363 : Int) * 3816491746739572110548 := rfl
  have hBridge38 : ((q11EdgeS004G006082P00AtanReduced - ((q11EdgeS004G006082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082P00AtanReduced * ((q11EdgeS004G006082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G006082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G006082P00AtanDown_exact : rdn q11EdgeS004G006082P00AtanRatio = q11EdgeS004G006082P00AtanDown := by
  have hBridge1 : q11EdgeS004G006082P00AtanRatio = N3.frac (235365232521356972363) (3816491746739572110548) := rfl
  have hInt2 : 0 < (3816491746739572110548 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (67807512004 : Int) * 3816491746739572110548 ≤ (235365232521356972363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1223473619402050136496 rfl
  have hInt4 : (235365232521356972363 : Int) * 1099511627776 < ((67807512004 : Int)+1) * 3816491746739572110548 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2593018127337521974051 rfl
  have hBridge5 : (rdn q11EdgeS004G006082P00AtanRatio) = N3.frac (67807512004) 1099511627776 := root129_rdn_cert (67807512004 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082P00AtanDown = N3.frac (16951878001) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67807512004 : Int) * 274877906944 = (16951878001 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G006082P00AtanRatio) = q11EdgeS004G006082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G006082P00AtanUp_exact : rup q11EdgeS004G006082P00AtanRatio = q11EdgeS004G006082P00AtanUp := by
  have hBridge1 : q11EdgeS004G006082P00AtanRatio = N3.frac (235365232521356972363) (3816491746739572110548) := rfl
  have hInt2 : 0 < (3816491746739572110548 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((67807512005 : Int)-1) * 3816491746739572110548 < (235365232521356972363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1223473619402050136495 rfl
  have hInt4 : (235365232521356972363 : Int) * 1099511627776 ≤ (67807512005 : Int) * 3816491746739572110548 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2593018127337521974052 rfl
  have hBridge5 : (rup q11EdgeS004G006082P00AtanRatio) = N3.frac (67807512005) 1099511627776 := root129_rup_cert (67807512005 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082P00AtanUp = N3.frac (67807512005) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (67807512005 : Int) * 1099511627776 = (67807512005 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G006082P00AtanRatio) = q11EdgeS004G006082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G006082P00AtanH0 : Rat := ((8522203851529029585843652619333703685621656654300062348840478761177248338200037629906894074453366621418683269335465893 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G006082P00AtanH1 : Rat := ((37558754608281976106463291420654862576511497328137901369659108272183501584937313195289534421947 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G006082P00AtanH2 : Rat := ((298122200838343810973759733665489762579250381835292329926830837447138533 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G006082P00AtanH3 : Rat := ((563523405230146341418614884584072992125480813695 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G006082P00AtanH4 : Rat := ((828550205475210467806487 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G006082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082P00AtanP1 : Rat := ((287366167760787756001 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G006082P00AtanP2 : Rat := ((82579314373521212263875246015037111512001 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G006082P00AtanP3 : Rat := ((23730501107832128335795550224530088589947203440119044971268001 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G006082P00AtanP4 : Rat := ((6819343162400847085916505606080944192704900388007891129367506377116353000367024001 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G006082P00AtanP5 : Rat := ((1959648511224862726556649268209451174896174578953914120188399144931801641825828736794585886119298780001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G006082P00AtanP6 : Rat := ((563136682828821870237217182225004603670227458325858812447206905638929711040967828957831801594494853123431079183617766536001 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G006082P00AtanH6_exact : hsum (-q11EdgeS004G006082P00AtanDown ^ 2) 6 0 = q11EdgeS004G006082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G006082P00AtanDown = N3.frac (16951878001) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16951878001 : Int) * (16951878001 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (287366167760787756001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanDown) = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P00AtanDown ^ 2) = (q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanDown) := pow_two q11EdgeS004G006082P00AtanDown
  have hBridge8 : (q11EdgeS004G006082P00AtanDown ^ 2) = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P00AtanDown ^ 2)) = N3.frac (-287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G006082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G006082P00AtanH5_exact : hsum (-q11EdgeS004G006082P00AtanDown ^ 2) 5 1 = q11EdgeS004G006082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G006082P00AtanDown = N3.frac (16951878001) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16951878001 : Int) * (16951878001 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (287366167760787756001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanDown) = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P00AtanDown ^ 2) = (q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanDown) := pow_two q11EdgeS004G006082P00AtanDown
  have hBridge8 : (q11EdgeS004G006082P00AtanDown ^ 2) = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P00AtanDown ^ 2)) = N3.frac (-287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-287366167760787756001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P00AtanDown ^ 2)) * q11EdgeS004G006082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082P00AtanDown ^ 2)) * q11EdgeS004G006082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082P00AtanDown ^ 2)) * q11EdgeS004G006082P00AtanH6)) = q11EdgeS004G006082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P00AtanDown ^ 2) 5 0 q11EdgeS004G006082P00AtanH6 q11EdgeS004G006082P00AtanH5 q11EdgeS004G006082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c442d61dda856a0f : q11EdgeS004G006082P00AtanH4 = N3.frac (828550205475210467806487) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G006082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P00AtanH4_exact : hsum (-q11EdgeS004G006082P00AtanDown ^ 2) 4 2 = q11EdgeS004G006082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G006082P00AtanDown = N3.frac (16951878001) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16951878001 : Int) * (16951878001 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (287366167760787756001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanDown) = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P00AtanDown ^ 2) = (q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanDown) := pow_two q11EdgeS004G006082P00AtanDown
  have hBridge8 : (q11EdgeS004G006082P00AtanDown ^ 2) = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P00AtanDown ^ 2)) = N3.frac (-287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P00AtanH4 = N3.frac (828550205475210467806487) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c442d61dda856a0f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-287366167760787756001 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-287366167760787756001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P00AtanDown ^ 2)) * q11EdgeS004G006082P00AtanH5) = N3.frac (-287366167760787756001) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-287366167760787756001 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828550205475210467806487 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082P00AtanDown ^ 2)) * q11EdgeS004G006082P00AtanH5)) = N3.frac (828550205475210467806487) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828550205475210467806487 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828550205475210467806487 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082P00AtanDown ^ 2)) * q11EdgeS004G006082P00AtanH5)) = q11EdgeS004G006082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P00AtanDown ^ 2) 4 1 q11EdgeS004G006082P00AtanH5 q11EdgeS004G006082P00AtanH4 q11EdgeS004G006082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1b70afb6bde1118c : q11EdgeS004G006082P00AtanH3 = N3.frac (563523405230146341418614884584072992125480813695) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G006082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P00AtanH3_exact : hsum (-q11EdgeS004G006082P00AtanDown ^ 2) 3 3 = q11EdgeS004G006082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G006082P00AtanDown = N3.frac (16951878001) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16951878001 : Int) * (16951878001 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (287366167760787756001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanDown) = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P00AtanDown ^ 2) = (q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanDown) := pow_two q11EdgeS004G006082P00AtanDown
  have hBridge8 : (q11EdgeS004G006082P00AtanDown ^ 2) = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P00AtanDown ^ 2)) = N3.frac (-287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P00AtanH3 = N3.frac (563523405230146341418614884584072992125480813695) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1b70afb6bde1118c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P00AtanH4 = N3.frac (828550205475210467806487) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c442d61dda856a0f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-287366167760787756001 : Int) * (828550205475210467806487 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-238097297344824497209479902561011697440978487 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P00AtanDown ^ 2)) * q11EdgeS004G006082P00AtanH4) = N3.frac (-238097297344824497209479902561011697440978487) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-238097297344824497209479902561011697440978487 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563523405230146341418614884584072992125480813695 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082P00AtanDown ^ 2)) * q11EdgeS004G006082P00AtanH4)) = N3.frac (563523405230146341418614884584072992125480813695) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563523405230146341418614884584072992125480813695 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563523405230146341418614884584072992125480813695 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082P00AtanDown ^ 2)) * q11EdgeS004G006082P00AtanH4)) = q11EdgeS004G006082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P00AtanDown ^ 2) 3 2 q11EdgeS004G006082P00AtanH4 q11EdgeS004G006082P00AtanH3 q11EdgeS004G006082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_951f9de5299d1755 : q11EdgeS004G006082P00AtanH2 = N3.frac (298122200838343810973759733665489762579250381835292329926830837447138533) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G006082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P00AtanH2_exact : hsum (-q11EdgeS004G006082P00AtanDown ^ 2) 2 4 = q11EdgeS004G006082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G006082P00AtanDown = N3.frac (16951878001) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16951878001 : Int) * (16951878001 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (287366167760787756001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanDown) = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P00AtanDown ^ 2) = (q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanDown) := pow_two q11EdgeS004G006082P00AtanDown
  have hBridge8 : (q11EdgeS004G006082P00AtanDown ^ 2) = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P00AtanDown ^ 2)) = N3.frac (-287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P00AtanH2 = N3.frac (298122200838343810973759733665489762579250381835292329926830837447138533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_951f9de5299d1755
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P00AtanH3 = N3.frac (563523405230146341418614884584072992125480813695) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1b70afb6bde1118c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-287366167760787756001 : Int) * (563523405230146341418614884584072992125480813695 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-161937561404496613901625923876780466007655104367507548729198599233695 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P00AtanDown ^ 2)) * q11EdgeS004G006082P00AtanH3) = N3.frac (-161937561404496613901625923876780466007655104367507548729198599233695) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-161937561404496613901625923876780466007655104367507548729198599233695 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298122200838343810973759733665489762579250381835292329926830837447138533 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082P00AtanDown ^ 2)) * q11EdgeS004G006082P00AtanH3)) = N3.frac (298122200838343810973759733665489762579250381835292329926830837447138533) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298122200838343810973759733665489762579250381835292329926830837447138533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298122200838343810973759733665489762579250381835292329926830837447138533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082P00AtanDown ^ 2)) * q11EdgeS004G006082P00AtanH3)) = q11EdgeS004G006082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P00AtanDown ^ 2) 2 3 q11EdgeS004G006082P00AtanH3 q11EdgeS004G006082P00AtanH2 q11EdgeS004G006082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6b01d896a342fc7e : q11EdgeS004G006082P00AtanH1 = N3.frac (37558754608281976106463291420654862576511497328137901369659108272183501584937313195289534421947) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G006082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P00AtanH1_exact : hsum (-q11EdgeS004G006082P00AtanDown ^ 2) 1 5 = q11EdgeS004G006082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G006082P00AtanDown = N3.frac (16951878001) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16951878001 : Int) * (16951878001 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (287366167760787756001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanDown) = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P00AtanDown ^ 2) = (q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanDown) := pow_two q11EdgeS004G006082P00AtanDown
  have hBridge8 : (q11EdgeS004G006082P00AtanDown ^ 2) = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P00AtanDown ^ 2)) = N3.frac (-287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P00AtanH1 = N3.frac (37558754608281976106463291420654862576511497328137901369659108272183501584937313195289534421947) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6b01d896a342fc7e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P00AtanH2 = N3.frac (298122200838343810973759733665489762579250381835292329926830837447138533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_951f9de5299d1755
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-287366167760787756001 : Int) * (298122200838343810973759733665489762579250381835292329926830837447138533 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-85670234379326767777584901150445839719638586808600542096767231885464834689149134979649086533 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P00AtanDown ^ 2)) * q11EdgeS004G006082P00AtanH2) = N3.frac (-85670234379326767777584901150445839719638586808600542096767231885464834689149134979649086533) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-85670234379326767777584901150445839719638586808600542096767231885464834689149134979649086533 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37558754608281976106463291420654862576511497328137901369659108272183501584937313195289534421947 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082P00AtanDown ^ 2)) * q11EdgeS004G006082P00AtanH2)) = N3.frac (37558754608281976106463291420654862576511497328137901369659108272183501584937313195289534421947) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37558754608281976106463291420654862576511497328137901369659108272183501584937313195289534421947 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37558754608281976106463291420654862576511497328137901369659108272183501584937313195289534421947 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082P00AtanDown ^ 2)) * q11EdgeS004G006082P00AtanH2)) = q11EdgeS004G006082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P00AtanDown ^ 2) 1 4 q11EdgeS004G006082P00AtanH2 q11EdgeS004G006082P00AtanH1 q11EdgeS004G006082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e25422246aa1bef7 : q11EdgeS004G006082P00AtanH0 = N3.frac (8522203851529029585843652619333703685621656654300062348840478761177248338200037629906894074453366621418683269335465893) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G006082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P00AtanH0_exact : hsum (-q11EdgeS004G006082P00AtanDown ^ 2) 0 6 = q11EdgeS004G006082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G006082P00AtanDown = N3.frac (16951878001) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16951878001 : Int) * (16951878001 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (287366167760787756001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanDown) = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082P00AtanDown ^ 2) = (q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanDown) := pow_two q11EdgeS004G006082P00AtanDown
  have hBridge8 : (q11EdgeS004G006082P00AtanDown ^ 2) = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082P00AtanDown ^ 2)) = N3.frac (-287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082P00AtanH0 = N3.frac (8522203851529029585843652619333703685621656654300062348840478761177248338200037629906894074453366621418683269335465893) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e25422246aa1bef7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082P00AtanH1 = N3.frac (37558754608281976106463291420654862576511497328137901369659108272183501584937313195289534421947) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6b01d896a342fc7e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-287366167760787756001 : Int) * (37558754608281976106463291420654862576511497328137901369659108272183501584937313195289534421947 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-10793115377649818565527002353647679040924381460110945187073529179715782939827043127507961370147922043502104815353947 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082P00AtanDown ^ 2)) * q11EdgeS004G006082P00AtanH1) = N3.frac (-10793115377649818565527002353647679040924381460110945187073529179715782939827043127507961370147922043502104815353947) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-10793115377649818565527002353647679040924381460110945187073529179715782939827043127507961370147922043502104815353947 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8522203851529029585843652619333703685621656654300062348840478761177248338200037629906894074453366621418683269335465893 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082P00AtanDown ^ 2)) * q11EdgeS004G006082P00AtanH1)) = N3.frac (8522203851529029585843652619333703685621656654300062348840478761177248338200037629906894074453366621418683269335465893) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8522203851529029585843652619333703685621656654300062348840478761177248338200037629906894074453366621418683269335465893 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8522203851529029585843652619333703685621656654300062348840478761177248338200037629906894074453366621418683269335465893 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082P00AtanDown ^ 2)) * q11EdgeS004G006082P00AtanH1)) = q11EdgeS004G006082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082P00AtanDown ^ 2) 0 5 q11EdgeS004G006082P00AtanH1 q11EdgeS004G006082P00AtanH0 q11EdgeS004G006082P00AtanH1_exact hBridge33
theorem q11EdgeS004G006082P00AtanP0_exact : (q11EdgeS004G006082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G006082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G006082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e9bf8fe54544ed18 : q11EdgeS004G006082P00AtanP1 = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G006082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P00AtanP1_exact : (q11EdgeS004G006082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G006082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G006082P00AtanP1 = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e9bf8fe54544ed18
  have hBridge2 : q11EdgeS004G006082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082P00AtanDown = N3.frac (16951878001) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16951878001 : Int) * (16951878001 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (287366167760787756001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanDown) = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P00AtanDown ^ 2) = (q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanDown) := pow_two q11EdgeS004G006082P00AtanDown
  have hBridge10 : (q11EdgeS004G006082P00AtanDown ^ 2) = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (287366167760787756001 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (287366167760787756001 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P00AtanP0 * (q11EdgeS004G006082P00AtanDown ^ 2)) = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (287366167760787756001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (287366167760787756001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P00AtanP0 * (q11EdgeS004G006082P00AtanDown ^ 2)) = q11EdgeS004G006082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P00AtanDown ^ 2) 0 q11EdgeS004G006082P00AtanP0 q11EdgeS004G006082P00AtanP1 q11EdgeS004G006082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7e680fb2189d97df : q11EdgeS004G006082P00AtanP2 = N3.frac (82579314373521212263875246015037111512001) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G006082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P00AtanP2_exact : (q11EdgeS004G006082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G006082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G006082P00AtanP2 = N3.frac (82579314373521212263875246015037111512001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7e680fb2189d97df
  have hBridge2 : q11EdgeS004G006082P00AtanP1 = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e9bf8fe54544ed18
  have hBridge3 : q11EdgeS004G006082P00AtanDown = N3.frac (16951878001) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16951878001 : Int) * (16951878001 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (287366167760787756001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanDown) = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P00AtanDown ^ 2) = (q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanDown) := pow_two q11EdgeS004G006082P00AtanDown
  have hBridge10 : (q11EdgeS004G006082P00AtanDown ^ 2) = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (287366167760787756001 : Int) * (287366167760787756001 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (82579314373521212263875246015037111512001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P00AtanP1 * (q11EdgeS004G006082P00AtanDown ^ 2)) = N3.frac (82579314373521212263875246015037111512001) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82579314373521212263875246015037111512001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (82579314373521212263875246015037111512001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P00AtanP1 * (q11EdgeS004G006082P00AtanDown ^ 2)) = q11EdgeS004G006082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P00AtanDown ^ 2) 1 q11EdgeS004G006082P00AtanP1 q11EdgeS004G006082P00AtanP2 q11EdgeS004G006082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6d78bf4904eee772 : q11EdgeS004G006082P00AtanP3 = N3.frac (23730501107832128335795550224530088589947203440119044971268001) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G006082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P00AtanP3_exact : (q11EdgeS004G006082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G006082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G006082P00AtanP3 = N3.frac (23730501107832128335795550224530088589947203440119044971268001) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6d78bf4904eee772
  have hBridge2 : q11EdgeS004G006082P00AtanP2 = N3.frac (82579314373521212263875246015037111512001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7e680fb2189d97df
  have hBridge3 : q11EdgeS004G006082P00AtanDown = N3.frac (16951878001) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16951878001 : Int) * (16951878001 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (287366167760787756001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanDown) = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P00AtanDown ^ 2) = (q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanDown) := pow_two q11EdgeS004G006082P00AtanDown
  have hBridge10 : (q11EdgeS004G006082P00AtanDown ^ 2) = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82579314373521212263875246015037111512001 : Int) * (287366167760787756001 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (23730501107832128335795550224530088589947203440119044971268001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P00AtanP2 * (q11EdgeS004G006082P00AtanDown ^ 2)) = N3.frac (23730501107832128335795550224530088589947203440119044971268001) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23730501107832128335795550224530088589947203440119044971268001 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (23730501107832128335795550224530088589947203440119044971268001 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P00AtanP2 * (q11EdgeS004G006082P00AtanDown ^ 2)) = q11EdgeS004G006082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P00AtanDown ^ 2) 2 q11EdgeS004G006082P00AtanP2 q11EdgeS004G006082P00AtanP3 q11EdgeS004G006082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f070afb912191fa3 : q11EdgeS004G006082P00AtanP4 = N3.frac (6819343162400847085916505606080944192704900388007891129367506377116353000367024001) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G006082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P00AtanP4_exact : (q11EdgeS004G006082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G006082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G006082P00AtanP4 = N3.frac (6819343162400847085916505606080944192704900388007891129367506377116353000367024001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f070afb912191fa3
  have hBridge2 : q11EdgeS004G006082P00AtanP3 = N3.frac (23730501107832128335795550224530088589947203440119044971268001) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6d78bf4904eee772
  have hBridge3 : q11EdgeS004G006082P00AtanDown = N3.frac (16951878001) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16951878001 : Int) * (16951878001 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (287366167760787756001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanDown) = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P00AtanDown ^ 2) = (q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanDown) := pow_two q11EdgeS004G006082P00AtanDown
  have hBridge10 : (q11EdgeS004G006082P00AtanDown ^ 2) = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23730501107832128335795550224530088589947203440119044971268001 : Int) * (287366167760787756001 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (6819343162400847085916505606080944192704900388007891129367506377116353000367024001 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P00AtanP3 * (q11EdgeS004G006082P00AtanDown ^ 2)) = N3.frac (6819343162400847085916505606080944192704900388007891129367506377116353000367024001) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6819343162400847085916505606080944192704900388007891129367506377116353000367024001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (6819343162400847085916505606080944192704900388007891129367506377116353000367024001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P00AtanP3 * (q11EdgeS004G006082P00AtanDown ^ 2)) = q11EdgeS004G006082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P00AtanDown ^ 2) 3 q11EdgeS004G006082P00AtanP3 q11EdgeS004G006082P00AtanP4 q11EdgeS004G006082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2eb9bc398ec25047 : q11EdgeS004G006082P00AtanP5 = N3.frac (1959648511224862726556649268209451174896174578953914120188399144931801641825828736794585886119298780001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G006082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P00AtanP5_exact : (q11EdgeS004G006082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G006082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G006082P00AtanP5 = N3.frac (1959648511224862726556649268209451174896174578953914120188399144931801641825828736794585886119298780001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2eb9bc398ec25047
  have hBridge2 : q11EdgeS004G006082P00AtanP4 = N3.frac (6819343162400847085916505606080944192704900388007891129367506377116353000367024001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f070afb912191fa3
  have hBridge3 : q11EdgeS004G006082P00AtanDown = N3.frac (16951878001) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16951878001 : Int) * (16951878001 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (287366167760787756001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanDown) = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P00AtanDown ^ 2) = (q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanDown) := pow_two q11EdgeS004G006082P00AtanDown
  have hBridge10 : (q11EdgeS004G006082P00AtanDown ^ 2) = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6819343162400847085916505606080944192704900388007891129367506377116353000367024001 : Int) * (287366167760787756001 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1959648511224862726556649268209451174896174578953914120188399144931801641825828736794585886119298780001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P00AtanP4 * (q11EdgeS004G006082P00AtanDown ^ 2)) = N3.frac (1959648511224862726556649268209451174896174578953914120188399144931801641825828736794585886119298780001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1959648511224862726556649268209451174896174578953914120188399144931801641825828736794585886119298780001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1959648511224862726556649268209451174896174578953914120188399144931801641825828736794585886119298780001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P00AtanP4 * (q11EdgeS004G006082P00AtanDown ^ 2)) = q11EdgeS004G006082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P00AtanDown ^ 2) 4 q11EdgeS004G006082P00AtanP4 q11EdgeS004G006082P00AtanP5 q11EdgeS004G006082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a83a7be0880646cf : q11EdgeS004G006082P00AtanP6 = N3.frac (563136682828821870237217182225004603670227458325858812447206905638929711040967828957831801594494853123431079183617766536001) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G006082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P00AtanP6_exact : (q11EdgeS004G006082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G006082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G006082P00AtanP6 = N3.frac (563136682828821870237217182225004603670227458325858812447206905638929711040967828957831801594494853123431079183617766536001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a83a7be0880646cf
  have hBridge2 : q11EdgeS004G006082P00AtanP5 = N3.frac (1959648511224862726556649268209451174896174578953914120188399144931801641825828736794585886119298780001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2eb9bc398ec25047
  have hBridge3 : q11EdgeS004G006082P00AtanDown = N3.frac (16951878001) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16951878001 : Int) * (16951878001 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (287366167760787756001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanDown) = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082P00AtanDown ^ 2) = (q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanDown) := pow_two q11EdgeS004G006082P00AtanDown
  have hBridge10 : (q11EdgeS004G006082P00AtanDown ^ 2) = N3.frac (287366167760787756001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1959648511224862726556649268209451174896174578953914120188399144931801641825828736794585886119298780001 : Int) * (287366167760787756001 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (563136682828821870237217182225004603670227458325858812447206905638929711040967828957831801594494853123431079183617766536001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082P00AtanP5 * (q11EdgeS004G006082P00AtanDown ^ 2)) = N3.frac (563136682828821870237217182225004603670227458325858812447206905638929711040967828957831801594494853123431079183617766536001) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (563136682828821870237217182225004603670227458325858812447206905638929711040967828957831801594494853123431079183617766536001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (563136682828821870237217182225004603670227458325858812447206905638929711040967828957831801594494853123431079183617766536001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082P00AtanP5 * (q11EdgeS004G006082P00AtanDown ^ 2)) = q11EdgeS004G006082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082P00AtanDown ^ 2) 5 q11EdgeS004G006082P00AtanP5 q11EdgeS004G006082P00AtanP6 q11EdgeS004G006082P00AtanP5_exact hBridge19
def q11EdgeS004G006082P00AtanSeries : QI := ⟨((141903386287330039208970932910421981187687853933002655982489646141242095007001853823441860129531125505066529396446335611742545794262666646490974834828359 : Rat) / (45045 * 2 ^ 494)), ((141903386289425494185802964353046797803145141982498029040083178190539522112052338153636257954768326912215965672174328629795738980844953890152107503344569 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G006082P00AtanShifted : QI := ⟨((67359046915939632447289516331827235014789588683878533582445384421020161045947528698012947334376052570752576118005660584921728767829278053507138964325544058814693559191 : Rat) / (4295825958251953125 * 2 ^ 494)), ((67359046916139470606987987419332682409128963427213336989800310490224752322604783269457074528263998611244332503964201409980438963421798097344467030894002519175718843497 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G006082P00AtanPositive : QI := ⟨((277772305306727793693194006838019050693214011920006466312007664186155064718921976185279127647649564036555469709911049025047476506280268315329479766635083119101289089943 : Rat) / (4295825958251953125 * 2 ^ 494)), ((277772305306927631853991065139969684572417324532216528908756696531424840569723377047710167888218262751721594755342207005113174234000630244544350443082241117053110006889 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G006082P00AtanValue : QI := ⟨((1390030193065 : Rat) / 1099511627776), ((1390030193067 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_17ca2d26a4870c14 : q11EdgeS004G006082P00AtanSeries.lo = N3.frac (141903386287330039208970932910421981187687853933002655982489646141242095007001853823441860129531125505066529396446335611742545794262666646490974834828359) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G006082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f951ab99b8f79a00 : q11EdgeS004G006082P00AtanSeries.hi = N3.frac (141903386289425494185802964353046797803145141982498029040083178190539522112052338153636257954768326912215965672174328629795738980844953890152107503344569) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G006082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P00AtanSeries_exact : atser q11EdgeS004G006082P00AtanRatio = q11EdgeS004G006082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G006082P00AtanRatio q11EdgeS004G006082P00AtanDown q11EdgeS004G006082P00AtanUp q11EdgeS004G006082P00AtanH0 q11EdgeS004G006082P00AtanP6 q11EdgeS004G006082P00AtanSeries
    q11EdgeS004G006082P00AtanDown_exact q11EdgeS004G006082P00AtanUp_exact q11EdgeS004G006082P00AtanH0_exact q11EdgeS004G006082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P00AtanDown = N3.frac (16951878001) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G006082P00AtanUp = N3.frac (67807512005) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G006082P00AtanH0 = N3.frac (8522203851529029585843652619333703685621656654300062348840478761177248338200037629906894074453366621418683269335465893) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e25422246aa1bef7
  have hBridge7 : q11EdgeS004G006082P00AtanP6 = N3.frac (563136682828821870237217182225004603670227458325858812447206905638929711040967828957831801594494853123431079183617766536001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a83a7be0880646cf
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (16951878001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16951878001 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G006082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (16951878001 : Int) * (8522203851529029585843652619333703685621656654300062348840478761177248338200037629906894074453366621418683269335465893 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (144467359990772426849141155863169038786142381447204488984237299769908328966047025835790857338963281730015072323834642160632519893 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanH0) = N3.frac (144467359990772426849141155863169038786142381447204488984237299769908328966047025835790857338963281730015072323834642160632519893) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16951878001 : Int) * (563136682828821870237217182225004603670227458325858812447206905638929711040967828957831801594494853123431079183617766536001 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (9546224345202019910821958602819263773081052709460270292155791717595855417780669349458999674107914023370817448852459056134389326414001 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanP6) = N3.frac (9546224345202019910821958602819263773081052709460270292155791717595855417780669349458999674107914023370817448852459056134389326414001) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9546224345202019910821958602819263773081052709460270292155791717595855417780669349458999674107914023370817448852459056134389326414001 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (9546224345202019910821958602819263773081052709460270292155791717595855417780669349458999674107914023370817448852459056134389326414001 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanP6) / (13 : Rat)) = N3.frac (9546224345202019910821958602819263773081052709460270292155791717595855417780669349458999674107914023370817448852459056134389326414001) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((144467359990772426849141155863169038786142381447204488984237299769908328966047025835790857338963281730015072323834642160632519893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (9546224345202019910821958602819263773081052709460270292155791717595855417780669349458999674107914023370817448852459056134389326414001 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (141903386287330039208970932910421981187687853933002655982489646141242095007001853823441860129531125505066529396446335611742545794262666646490974834828359 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanH0) - ((q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanP6) / (13 : Rat))) = N3.frac (141903386287330039208970932910421981187687853933002655982489646141242095007001853823441860129531125505066529396446335611742545794262666646490974834828359) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((144467359990772426849141155863169038786142381447204488984237299769908328966047025835790857338963281730015072323834642160632519893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (9546224345202019910821958602819263773081052709460270292155791717595855417780669349458999674107914023370817448852459056134389326414001 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (141903386287330105364305645160419963183860971470500603434184922700915219646638456762719905349569717255934270964290517571507466341803925657809006883855289 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanH0) + ((q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanP6) / (13 : Rat))) = N3.frac (141903386287330105364305645160419963183860971470500603434184922700915219646638456762719905349569717255934270964290517571507466341803925657809006883855289) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((67807512005 : Int) * 274877906944 - (16951878001 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G006082P00AtanUp - q11EdgeS004G006082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((141903386287330105364305645160419963183860971470500603434184922700915219646638456762719905349569717255934270964290517571507466341803925657809006883855289 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (141903386289425494185802964353046797803145141982498029040083178190539522112052338153636257954768326912215965672174328629795738980844953890152107503344569 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanH0) + ((q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G006082P00AtanUp - q11EdgeS004G006082P00AtanDown)) = N3.frac (141903386289425494185802964353046797803145141982498029040083178190539522112052338153636257954768326912215965672174328629795738980844953890152107503344569) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G006082P00AtanSeries.lo = N3.frac (141903386287330039208970932910421981187687853933002655982489646141242095007001853823441860129531125505066529396446335611742545794262666646490974834828359) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_17ca2d26a4870c14
  have hBridge52 : q11EdgeS004G006082P00AtanSeries.hi = N3.frac (141903386289425494185802964353046797803145141982498029040083178190539522112052338153636257954768326912215965672174328629795738980844953890152107503344569) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f951ab99b8f79a00
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (141903386287330039208970932910421981187687853933002655982489646141242095007001853823441860129531125505066529396446335611742545794262666646490974834828359 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (141903386287330039208970932910421981187687853933002655982489646141242095007001853823441860129531125505066529396446335611742545794262666646490974834828359 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanH0) - ((q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanP6) / (13 : Rat))) = q11EdgeS004G006082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (141903386289425494185802964353046797803145141982498029040083178190539522112052338153636257954768326912215965672174328629795738980844953890152107503344569 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (141903386289425494185802964353046797803145141982498029040083178190539522112052338153636257954768326912215965672174328629795738980844953890152107503344569 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanH0) + ((q11EdgeS004G006082P00AtanDown * q11EdgeS004G006082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G006082P00AtanUp - q11EdgeS004G006082P00AtanDown)) = q11EdgeS004G006082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bf05456017e83898 : q11EdgeS004G006082P00AtanShifted.lo = N3.frac (67359046915939632447289516331827235014789588683878533582445384421020161045947528698012947334376052570752576118005660584921728767829278053507138964325544058814693559191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G006082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0e6289848e5303f9 : q11EdgeS004G006082P00AtanShifted.hi = N3.frac (67359046916139470606987987419332682409128963427213336989800310490224752322604783269457074528263998611244332503964201409980438963421798097344467030894002519175718843497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G006082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P00AtanShifted_exact : atanS q11EdgeS004G006082P00AtanReduced = q11EdgeS004G006082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G006082P00AtanReduced q11EdgeS004G006082P00AtanRatio q11EdgeS004G006082P00AtanIndex q11EdgeS004G006082P00AtanSeries q11EdgeS004G006082P00AtanShifted
    q11EdgeS004G006082P00AtanIndex_exact q11EdgeS004G006082P00AtanRatio_exact q11EdgeS004G006082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G006082P00AtanSeries.lo = N3.frac (141903386287330039208970932910421981187687853933002655982489646141242095007001853823441860129531125505066529396446335611742545794262666646490974834828359) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_17ca2d26a4870c14
  have hBridge9 : q11EdgeS004G006082P00AtanSeries.hi = N3.frac (141903386289425494185802964353046797803145141982498029040083178190539522112052338153636257954768326912215965672174328629795738980844953890152107503344569) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f951ab99b8f79a00
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (141903386287330039208970932910421981187687853933002655982489646141242095007001853823441860129531125505066529396446335611742545794262666646490974834828359 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (67359046915939632447289516331827235014789588683878533582445384421020161045947528698012947334376052570752576118005660584921728767829278053507138964325544058814693559191 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G006082P00AtanSeries.lo) = N3.frac (67359046915939632447289516331827235014789588683878533582445384421020161045947528698012947334376052570752576118005660584921728767829278053507138964325544058814693559191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (141903386289425494185802964353046797803145141982498029040083178190539522112052338153636257954768326912215965672174328629795738980844953890152107503344569 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (67359046916139470606987987419332682409128963427213336989800310490224752322604783269457074528263998611244332503964201409980438963421798097344467030894002519175718843497 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G006082P00AtanSeries.hi) = N3.frac (67359046916139470606987987419332682409128963427213336989800310490224752322604783269457074528263998611244332503964201409980438963421798097344467030894002519175718843497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G006082P00AtanShifted.lo = N3.frac (67359046915939632447289516331827235014789588683878533582445384421020161045947528698012947334376052570752576118005660584921728767829278053507138964325544058814693559191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bf05456017e83898
  have hBridge21 : q11EdgeS004G006082P00AtanShifted.hi = N3.frac (67359046916139470606987987419332682409128963427213336989800310490224752322604783269457074528263998611244332503964201409980438963421798097344467030894002519175718843497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0e6289848e5303f9
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (67359046915939632447289516331827235014789588683878533582445384421020161045947528698012947334376052570752576118005660584921728767829278053507138964325544058814693559191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (67359046915939632447289516331827235014789588683878533582445384421020161045947528698012947334376052570752576118005660584921728767829278053507138964325544058814693559191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G006082P00AtanSeries.lo) = q11EdgeS004G006082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (67359046916139470606987987419332682409128963427213336989800310490224752322604783269457074528263998611244332503964201409980438963421798097344467030894002519175718843497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (67359046916139470606987987419332682409128963427213336989800310490224752322604783269457074528263998611244332503964201409980438963421798097344467030894002519175718843497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G006082P00AtanSeries.hi) = q11EdgeS004G006082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G006082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_205512f9cbe447b3 : q11EdgeS004G006082P00AtanPositive.lo = N3.frac (277772305306727793693194006838019050693214011920006466312007664186155064718921976185279127647649564036555469709911049025047476506280268315329479766635083119101289089943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G006082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7487d2807c4b394a : q11EdgeS004G006082P00AtanPositive.hi = N3.frac (277772305306927631853991065139969684572417324532216528908756696531424840569723377047710167888218262751721594755342207005113174234000630244544350443082241117053110006889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G006082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082P00AtanPositive_exact : atanP q11EdgeS004G006082P00AtanMagnitude = q11EdgeS004G006082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G006082P00AtanMagnitude q11EdgeS004G006082P00AtanReduced q11EdgeS004G006082P00AtanShifted q11EdgeS004G006082P00AtanPositive
    q11EdgeS004G006082P00AtanReduced_exact q11EdgeS004G006082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P00AtanMagnitude = N3.frac (884153044378643027637) (279879569225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (279879569225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279879569224999999999 rfl
  have hInt7 : (1 : Int) * 279879569225000000000 < (884153044378643027637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 604273475153643027636 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G006082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G006082P00AtanShifted.lo = N3.frac (67359046915939632447289516331827235014789588683878533582445384421020161045947528698012947334376052570752576118005660584921728767829278053507138964325544058814693559191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bf05456017e83898
  have hBridge24 : q11EdgeS004G006082P00AtanShifted.hi = N3.frac (67359046916139470606987987419332682409128963427213336989800310490224752322604783269457074528263998611244332503964201409980438963421798097344467030894002519175718843497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0e6289848e5303f9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (67359046916139470606987987419332682409128963427213336989800310490224752322604783269457074528263998611244332503964201409980438963421798097344467030894002519175718843497 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (277772305306727793693194006838019050693214011920006466312007664186155064718921976185279127647649564036555469709911049025047476506280268315329479766635083119101289089943 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082P00AtanShifted.hi) = N3.frac (277772305306727793693194006838019050693214011920006466312007664186155064718921976185279127647649564036555469709911049025047476506280268315329479766635083119101289089943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (67359046915939632447289516331827235014789588683878533582445384421020161045947528698012947334376052570752576118005660584921728767829278053507138964325544058814693559191 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (277772305306927631853991065139969684572417324532216528908756696531424840569723377047710167888218262751721594755342207005113174234000630244544350443082241117053110006889 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082P00AtanShifted.lo) = N3.frac (277772305306927631853991065139969684572417324532216528908756696531424840569723377047710167888218262751721594755342207005113174234000630244544350443082241117053110006889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G006082P00AtanPositive.lo = N3.frac (277772305306727793693194006838019050693214011920006466312007664186155064718921976185279127647649564036555469709911049025047476506280268315329479766635083119101289089943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_205512f9cbe447b3
  have hBridge46 : q11EdgeS004G006082P00AtanPositive.hi = N3.frac (277772305306927631853991065139969684572417324532216528908756696531424840569723377047710167888218262751721594755342207005113174234000630244544350443082241117053110006889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7487d2807c4b394a
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (277772305306727793693194006838019050693214011920006466312007664186155064718921976185279127647649564036555469709911049025047476506280268315329479766635083119101289089943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (277772305306727793693194006838019050693214011920006466312007664186155064718921976185279127647649564036555469709911049025047476506280268315329479766635083119101289089943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082P00AtanShifted.hi) = q11EdgeS004G006082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (277772305306927631853991065139969684572417324532216528908756696531424840569723377047710167888218262751721594755342207005113174234000630244544350443082241117053110006889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (277772305306927631853991065139969684572417324532216528908756696531424840569723377047710167888218262751721594755342207005113174234000630244544350443082241117053110006889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082P00AtanShifted.lo) = q11EdgeS004G006082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G006082P00AtanValue_exact : atanI q11EdgeS004G006082P00AtanArgument = q11EdgeS004G006082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G006082P00AtanArgument q11EdgeS004G006082P00AtanMagnitude q11EdgeS004G006082P00AtanPositive q11EdgeS004G006082P00AtanValue
    q11EdgeS004G006082P00AtanMagnitude_exact q11EdgeS004G006082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P00AtanArgument = N3.frac (884153044378643027637) (279879569225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (279879569225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279879569224999999999 rfl
  have hInt7 : (0 : Int) * 279879569225000000000 ≤ (884153044378643027637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 884153044378643027637 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G006082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082P00AtanPositive.lo = N3.frac (277772305306727793693194006838019050693214011920006466312007664186155064718921976185279127647649564036555469709911049025047476506280268315329479766635083119101289089943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_205512f9cbe447b3
  have hBridge10 : q11EdgeS004G006082P00AtanPositive.hi = N3.frac (277772305306927631853991065139969684572417324532216528908756696531424840569723377047710167888218262751721594755342207005113174234000630244544350443082241117053110006889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7487d2807c4b394a
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1390030193065 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (277772305306727793693194006838019050693214011920006466312007664186155064718921976185279127647649564036555469709911049025047476506280268315329479766635083119101289089943 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 95694124675197965269764103913009984894436450671759143878451158645730383989399862043004923211071527318170795069857804110796408565977910864593726152117645503177601056768 rfl
  have hInt13 : (277772305306727793693194006838019050693214011920006466312007664186155064718921976185279127647649564036555469709911049025047476506280268315329479766635083119101289089943 : Int) * 1099511627776 < ((1390030193065 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 124023318213839331703023469862041852984384804541277770950378099551652225346750672891868808683451903683226711355710572964712113409761996653565400375882354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS004G006082P00AtanPositive.lo) = N3.frac (1390030193065) 1099511627776 := root129_rdn_cert (1390030193065 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1390030193067 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (277772305306927631853991065139969684572417324532216528908756696531424840569723377047710167888218262751721594755342207005113174234000630244544350443082241117053110006889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 95701063255896271467092502655805751318091774057104268750068000017651351005892626564779747582974023273147751054936895062287469121140150472179514401181535917718963748863 rfl
  have hInt17 : (277772305306927631853991065139969684572417324532216528908756696531424840569723377047710167888218262751721594755342207005113174234000630244544350443082241117053110006889 : Int) * 1099511627776 ≤ (1390030193067 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 124016379633141025505695071119246086560729481155932646078761258179731258330257908370093984311549407728249755370631482013221052854599757045979612126818464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS004G006082P00AtanPositive.hi) = N3.frac (1390030193067) 1099511627776 := root129_rup_cert (1390030193067 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G006082P00AtanValue.lo = N3.frac (1390030193065) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G006082P00AtanValue.hi = N3.frac (1390030193067) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1390030193065 : Int) * 1099511627776 = (1390030193065 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G006082P00AtanPositive.lo) = q11EdgeS004G006082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1390030193067 : Int) * 1099511627776 = (1390030193067 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G006082P00AtanPositive.hi) = q11EdgeS004G006082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G006082P00 : EV := ⟨⟨((252954023489 : Rat) / 1099511627776), ((252954023493 : Rat) / 1099511627776)⟩, ⟨((1577919754607 : Rat) / 2199023255552), ((1577919754609 : Rat) / 2199023255552)⟩, ⟨((1390030193065 : Rat) / 1099511627776), ((1390030193067 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G006082P00AtU_exact : edge q11EdgeS004G006082P00U q11EdgeS004G006082Y = q11EdgeS004G006082P00 := by
  refine q11Edge082_exact q11EdgeS004G006082P00U q11EdgeS004G006082Y q11EdgeS004G006082P00LogArgument q11EdgeS004G006082P00AtanArgument q11EdgeS004G006082P00LogValue q11EdgeS004G006082P00AtanValue q11EdgeS004G006082P00
    q11EdgeS004G006082P00LogArgument_exact q11EdgeS004G006082P00AtanArgument_exact q11EdgeS004G006082P00LogValue_exact q11EdgeS004G006082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082P00U = N3.frac (2652459133135929082911) (1357548392963695445000) := rfl
  have hBridge5 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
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
  have hInt17 : 0 < (1357548392963695445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1357548392963695444999 rfl
  have hInt18 : (0 : Int) * 1357548392963695445000 ≤ (2652459133135929082911 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2652459133135929082911 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G006082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (271509678592739089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271509678592739088 rfl
  have hInt22 : (0 : Int) * 271509678592739089 ≤ (167927741535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167927741535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G006082P00LogValue.lo = N3.frac (1577919754607) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G006082P00LogValue.hi = N3.frac (1577919754609) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1577919754607 : Int) * (2199023255552 : Int) = (1577919754607 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P00LogValue.lo) = N3.frac (1577919754607) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1577919754609 : Int) * (2199023255552 : Int) = (1577919754609 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P00LogValue.hi) = N3.frac (1577919754609) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G006082P00AtanValue.lo = N3.frac (1390030193065) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G006082P00AtanValue.hi = N3.frac (1390030193067) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1577919754607 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-621103500945 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P00LogValue.lo) - (1 : Rat)) = N3.frac (-621103500945) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (597056097332882273441706672128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2652459133135929082911 : Int) * (-621103500945 : Int) * (597056097332882273441706672128000 : Int) = (-329490330740853081992253054370179 : Int) * 1357548392963695445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P00LogValue.lo) - (1 : Rat))) = N3.frac (-329490330740853081992253054370179) (597056097332882273441706672128000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (167927741535000000 : Int) * (1390030193065 : Int) * (4664500760413142761263333376 : Int) = (3647259859169772960230859375 : Int) * 271509678592739089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G006082Y * q11EdgeS004G006082P00AtanValue.lo) = N3.frac (3647259859169772960230859375) (4664500760413142761263333376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (597056097332882273441706672128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (597056097332882273441706672128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-329490330740853081992253054370179 : Int) * 4664500760413142761263333376 + (3647259859169772960230859375 : Int) * 597056097332882273441706672128000) * (597056097332882273441706672128000 : Int) = (137358931232877856917296945629821 : Int) * 597056097332882273441706672128000 * 4664500760413142761263333376 := rfl
  have hBridge57 : ((q11EdgeS004G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P00AtanValue.lo)) = N3.frac (137358931232877856917296945629821) (597056097332882273441706672128000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1577919754609 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-621103500943 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P00LogValue.hi) - (1 : Rat)) = N3.frac (-621103500943) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2652459133135929082911 : Int) * (-621103500943 : Int) * (2985280486664411367208533360640000 : Int) = (-1647451653698960491694993413685073 : Int) * 1357548392963695445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1647451653698960491694993413685073) (2985280486664411367208533360640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (167927741535000000 : Int) * (1390030193067 : Int) * (4664500760413142761263333376 : Int) = (3647259859175020702153828125 : Int) * 271509678592739089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G006082Y * q11EdgeS004G006082P00AtanValue.hi) = N3.frac (3647259859175020702153828125) (4664500760413142761263333376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2985280486664411367208533360640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1647451653698960491694993413685073 : Int) * 4664500760413142761263333376 + (3647259859175020702153828125 : Int) * 2985280486664411367208533360640000) * (2985280486664411367208533360640000 : Int) = (686794656173052757683456586314927 : Int) * 2985280486664411367208533360640000 * 4664500760413142761263333376 := rfl
  have hBridge77 : ((q11EdgeS004G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P00AtanValue.hi)) = N3.frac (686794656173052757683456586314927) (2985280486664411367208533360640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (597056097332882273441706672128000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (252954023489 : Int) * 597056097332882273441706672128000 ≤ (137358931232877856917296945629821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 440606139878395685683323622916096 rfl
  have hInt80 : (137358931232877856917296945629821 : Int) * 1099511627776 < ((252954023489 : Int)+1) * 597056097332882273441706672128000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156449957454486587758383049211903 rfl
  have hBridge81 : (rdn ((q11EdgeS004G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P00AtanValue.lo))) = N3.frac (252954023489) 1099511627776 := root129_rdn_cert (252954023489 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2985280486664411367208533360640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((252954023493 : Int)-1) * 2985280486664411367208533360640000 < (686794656173052757683456586314927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2772778646443855995157362981732351 rfl
  have hInt84 : (686794656173052757683456586314927 : Int) * 1099511627776 ≤ (252954023493 : Int) * 2985280486664411367208533360640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212501840220555372051170378907648 rfl
  have hBridge85 : (rup ((q11EdgeS004G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P00AtanValue.hi))) = N3.frac (252954023493) 1099511627776 := root129_rup_cert (252954023493 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G006082P00.g.lo = N3.frac (252954023489) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (252954023489 : Int) * 1099511627776 = (252954023489 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P00AtanValue.lo))) = q11EdgeS004G006082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G006082P00.g.hi = N3.frac (252954023493) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (252954023493 : Int) * 1099511627776 = (252954023493 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G006082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082P00AtanValue.hi))) = q11EdgeS004G006082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G006082P00.l.lo = N3.frac (1577919754607) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1577919754607 : Int) * 2199023255552 = (1577919754607 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P00LogValue.lo) = q11EdgeS004G006082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G006082P00.l.hi = N3.frac (1577919754609) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1577919754609 : Int) * 2199023255552 = (1577919754609 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082P00LogValue.hi) = q11EdgeS004G006082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G006082P00.a.lo = N3.frac (1390030193065) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1390030193065 : Int) * 1099511627776 = (1390030193065 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G006082P00AtanValue.lo = q11EdgeS004G006082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G006082P00.a.hi = N3.frac (1390030193067) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1390030193067 : Int) * 1099511627776 = (1390030193067 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G006082P00AtanValue.hi = q11EdgeS004G006082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G006082P00_exact : edge (q11EdgeS004G006082X - pinnedEdge 0) q11EdgeS004G006082Y = q11EdgeS004G006082P00 := by
  rw [q11EdgeS004G006082P00U_exact]
  exact q11EdgeS004G006082P00AtU_exact

end Li2Lean.P0.Q11Data
end
