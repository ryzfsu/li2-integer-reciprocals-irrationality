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
def q11EdgeS004G006082E0U : Rat := ((2991846231376852944161 : Rat) / 1357548392963695445000)
def q11EdgeS004G006082E0LogArgument : Rat := ((9656137031630021586306325755904813783993921 : Rat) / 1842937639238312068403657790713748025000000)
def q11EdgeS004G006082E0AtanArgument : Rat := ((2991846231376852944161 : Rat) / 839638707675000000000)
theorem q11EdgeS004G006082E0U_exact : q11EdgeS004G006082X = q11EdgeS004G006082E0U := by
  have hBridge1 : q11EdgeS004G006082X = N3.frac (2991846231376852944161) (1357548392963695445000) := rfl
  have hBridge2 : q11EdgeS004G006082E0U = N3.frac (2991846231376852944161) (1357548392963695445000) := rfl
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2991846231376852944161 : Int) * 1357548392963695445000 = (2991846231376852944161 : Int) * 1357548392963695445000 := rfl
  have hBridge6 : q11EdgeS004G006082X = q11EdgeS004G006082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G006082E0LogArgument_exact : q11EdgeS004G006082E0U ^ 2 + q11EdgeS004G006082Y ^ 2 = q11EdgeS004G006082E0LogArgument := by
  have hBridge1 : q11EdgeS004G006082E0U = N3.frac (2991846231376852944161) (1357548392963695445000) := rfl
  have hInt2 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2991846231376852944161 : Int) * (2991846231376852944161 : Int) * (1842937639238312068403657790713748025000000 : Int) = (8951143872203877482400700755904813783993921 : Int) * 1357548392963695445000 * 1357548392963695445000 := rfl
  have hBridge6 : (q11EdgeS004G006082E0U * q11EdgeS004G006082E0U) = N3.frac (8951143872203877482400700755904813783993921) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E0U ^ 2) = (q11EdgeS004G006082E0U * q11EdgeS004G006082E0U) := pow_two q11EdgeS004G006082E0U
  have hBridge8 : (q11EdgeS004G006082E0U ^ 2) = N3.frac (8951143872203877482400700755904813783993921) (1842937639238312068403657790713748025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((8951143872203877482400700755904813783993921 : Int) * 73717505569532482736146311628549921 + (28199726377045764156225000000000000 : Int) * 1842937639238312068403657790713748025000000) * (1842937639238312068403657790713748025000000 : Int) = (9656137031630021586306325755904813783993921 : Int) * 1842937639238312068403657790713748025000000 * 73717505569532482736146311628549921 := rfl
  have hBridge21 : ((q11EdgeS004G006082E0U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = N3.frac (9656137031630021586306325755904813783993921) (1842937639238312068403657790713748025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G006082E0LogArgument = N3.frac (9656137031630021586306325755904813783993921) (1842937639238312068403657790713748025000000) := rfl
  have hInt23 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9656137031630021586306325755904813783993921 : Int) * 1842937639238312068403657790713748025000000 = (9656137031630021586306325755904813783993921 : Int) * 1842937639238312068403657790713748025000000 := rfl
  have hBridge26 : ((q11EdgeS004G006082E0U ^ 2) + (q11EdgeS004G006082Y ^ 2)) = q11EdgeS004G006082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G006082E0AtanArgument_exact : q11EdgeS004G006082E0U / q11EdgeS004G006082Y = q11EdgeS004G006082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G006082E0U = N3.frac (2991846231376852944161) (1357548392963695445000) := rfl
  have hBridge2 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := rfl
  have hInt3 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (167927741535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2991846231376852944161 : Int) * 271509678592739089 * (839638707675000000000 : Int) = (2991846231376852944161 : Int) * 1357548392963695445000 * (167927741535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G006082E0U / q11EdgeS004G006082Y) = N3.frac (2991846231376852944161) (839638707675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G006082E0AtanArgument = N3.frac (2991846231376852944161) (839638707675000000000) := rfl
  have hInt10 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2991846231376852944161 : Int) * 839638707675000000000 = (2991846231376852944161 : Int) * 839638707675000000000 := rfl
  have hBridge13 : (q11EdgeS004G006082E0U / q11EdgeS004G006082Y) = q11EdgeS004G006082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G006082E0LogK : Int := 2
def q11EdgeS004G006082E0LogDown : Rat := ((180029066089 : Rat) / 137438953472)
def q11EdgeS004G006082E0LogUp : Rat := ((1440232528713 : Rat) / 1099511627776)
def q11EdgeS004G006082E0LogY : Rat := ((42590112617 : Rat) / 317468019561)
theorem q11EdgeS004G006082E0LogK_exact : logRed q11EdgeS004G006082E0LogArgument = q11EdgeS004G006082E0LogK := by
  have hBridge1 : q11EdgeS004G006082E0LogArgument = N3.frac (9656137031630021586306325755904813783993921) (1842937639238312068403657790713748025000000) := rfl
  have hInt2 : (1842937639238312068403657790713748025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-582653167944029434941542692289636836555519 : Int) * 9656137031630021586306325755904813783993921 + (3052831909117768118076292872110906407691699 : Int) * 1842937639238312068403657790713748025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G006082E0LogArgument.num = (9656137031630021586306325755904813783993921 : Int) ∧ q11EdgeS004G006082E0LogArgument.den = (1842937639238312068403657790713748025000000 : Nat) := N3.canonical hInt2 (-582653167944029434941542692289636836555519) (3052831909117768118076292872110906407691699) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9656137031630021586306325755904813783993921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9656137031630021586306325755904813783993921 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9656137031630021586306325755904813783993921 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (9656137031630021586306325755904813783993921 : Int) * 1 * (7371750556953248273614631162854992100000000 : Int) = (9656137031630021586306325755904813783993921 : Int) * 1842937639238312068403657790713748025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G006082E0LogArgument / pow2z (2 : Int)) = N3.frac (9656137031630021586306325755904813783993921) (7371750556953248273614631162854992100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (9656137031630021586306325755904813783993921 : Int) * 3 ≤ (4 : Int) * 7371750556953248273614631162854992100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 518591132922928335539547383705527048018237 rfl
  have hBridge42 : (q11EdgeS004G006082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (7371750556953248273614631162854992100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7371750556953248273614631162854992099999999 rfl
  have hInt45 : (2 : Int) * 7371750556953248273614631162854992100000000 ≤ (9656137031630021586306325755904813783993921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14224909980983568211689714942004457151981763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G006082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G006082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G006082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9656137031630021586306325755904813783993921 : Int) - (Nat.log2 1842937639238312068403657790713748025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G006082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G006082E0LogDown_exact : rdn (q11EdgeS004G006082E0LogArgument / pow2z q11EdgeS004G006082E0LogK) = q11EdgeS004G006082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G006082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G006082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082E0LogArgument = N3.frac (9656137031630021586306325755904813783993921) (1842937639238312068403657790713748025000000) := rfl
  have hInt10 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7371750556953248273614631162854992100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9656137031630021586306325755904813783993921 : Int) * 1 * (7371750556953248273614631162854992100000000 : Int) = (9656137031630021586306325755904813783993921 : Int) * 1842937639238312068403657790713748025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082E0LogArgument / pow2z q11EdgeS004G006082E0LogK) = N3.frac (9656137031630021586306325755904813783993921) (7371750556953248273614631162854992100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7371750556953248273614631162854992100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1440232528712 : Int) * 7371750556953248273614631162854992100000000 ≤ (9656137031630021586306325755904813783993921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 766697479337194960773089797534957998749696 rfl
  have hInt18 : (9656137031630021586306325755904813783993921 : Int) * 1099511627776 < ((1440232528712 : Int)+1) * 7371750556953248273614631162854992100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6605053077616053312841541365320034101250303 rfl
  have hBridge19 : (rdn (q11EdgeS004G006082E0LogArgument / pow2z q11EdgeS004G006082E0LogK)) = N3.frac (1440232528712) 1099511627776 := root129_rdn_cert (1440232528712 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082E0LogDown = N3.frac (180029066089) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1440232528712 : Int) * 137438953472 = (180029066089 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G006082E0LogArgument / pow2z q11EdgeS004G006082E0LogK)) = q11EdgeS004G006082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082E0LogUp_exact : rup (q11EdgeS004G006082E0LogArgument / pow2z q11EdgeS004G006082E0LogK) = q11EdgeS004G006082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G006082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G006082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G006082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082E0LogArgument = N3.frac (9656137031630021586306325755904813783993921) (1842937639238312068403657790713748025000000) := rfl
  have hInt10 : (1842937639238312068403657790713748025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7371750556953248273614631162854992100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9656137031630021586306325755904813783993921 : Int) * 1 * (7371750556953248273614631162854992100000000 : Int) = (9656137031630021586306325755904813783993921 : Int) * 1842937639238312068403657790713748025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082E0LogArgument / pow2z q11EdgeS004G006082E0LogK) = N3.frac (9656137031630021586306325755904813783993921) (7371750556953248273614631162854992100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7371750556953248273614631162854992100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1440232528713 : Int)-1) * 7371750556953248273614631162854992100000000 < (9656137031630021586306325755904813783993921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 766697479337194960773089797534957998749695 rfl
  have hInt18 : (9656137031630021586306325755904813783993921 : Int) * 1099511627776 ≤ (1440232528713 : Int) * 7371750556953248273614631162854992100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6605053077616053312841541365320034101250304 rfl
  have hBridge19 : (rup (q11EdgeS004G006082E0LogArgument / pow2z q11EdgeS004G006082E0LogK)) = N3.frac (1440232528713) 1099511627776 := root129_rup_cert (1440232528713 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G006082E0LogUp = N3.frac (1440232528713) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1440232528713 : Int) * 1099511627776 = (1440232528713 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G006082E0LogArgument / pow2z q11EdgeS004G006082E0LogK)) = q11EdgeS004G006082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G006082E0LogY_exact : logCoordinate q11EdgeS004G006082E0LogDown = q11EdgeS004G006082E0LogY := by
  have hBridge1 : q11EdgeS004G006082E0LogDown = N3.frac (180029066089) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((180029066089 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (42590112617 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G006082E0LogDown - (1 : Rat)) = N3.frac (42590112617) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((180029066089 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (317468019561 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G006082E0LogDown + (1 : Rat)) = N3.frac (317468019561) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42590112617 : Int) * 137438953472 * (317468019561 : Int) = (42590112617 : Int) * 137438953472 * (317468019561 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G006082E0LogDown - (1 : Rat)) / (q11EdgeS004G006082E0LogDown + (1 : Rat))) = N3.frac (42590112617) (317468019561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G006082E0LogDown = ((q11EdgeS004G006082E0LogDown - (1 : Rat)) / (q11EdgeS004G006082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G006082E0LogDown = N3.frac (42590112617) (317468019561) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G006082E0LogY = N3.frac (42590112617) (317468019561) := rfl
  have hInt23 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42590112617 : Int) * 317468019561 = (42590112617 : Int) * 317468019561 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G006082E0LogDown = q11EdgeS004G006082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G006082E0LogH0 : Rat := ((63936078022942938532672646533624777156970617328061591474049206486786535046260615155143835562967666238742777141834804 : Rat) / 63550651586451275462537274012482885355665712518408958094923279780740111691021466533061717280261678126240569904390895)
def q11EdgeS004G006082E0LogH1 : Rat := ((212482869557246566467778598090384534837651647832095797728819241038245022368735835907849460981 : Rat) / 630550743633932788121997716100504843418178442334296160827971311456517780173973473329531114495)
def q11EdgeS004G006082E0LogH2 : Rat := ((1267581409648600823028957073877702469772999051516853509193258948784544 : Rat) / 6256336172359104590828501903161978165041365208922268405419675607086095)
def q11EdgeS004G006082E0LogH3 : Rat := ((1798777887461684738044872544171284311208294185 : Rat) / 12415096706092466635283958709644008049303389139)
def q11EdgeS004G006082E0LogH4 : Rat := ((13888526384177493188372 : Rat) / 123182819764868696106659)
def q11EdgeS004G006082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082E0LogP1 : Rat := ((1813917692728742588689 : Rat) / 100785943443983478632721)
def q11EdgeS004G006082E0LogP2 : Rat := ((3290297395994365013604778132145145030738721 : Rat) / 10157806395893836337959602580617824767611863841)
def q11EdgeS004G006082E0LogP3 : Rat := ((5968328660933488472397137048903911202721800965735812019528926769 : Rat) / 1023764100931489842135573038699232790643132488732734829977765099341361)
def q11EdgeS004G006082E0LogP4 : Rat := ((10826056954087299253874643875781503512904619565739347918676305612846488263958968715841 : Rat) / 103181030776461728965417808089173519832065563291066644499122578238339273119377477453923273281)
def q11EdgeS004G006082E0LogP5 : Rat := ((19637576251507992599117744954044745739952832761762620030113939388824142744618189787178826960632736381722449 : Rat) / 10399197532328390530233372111133563058199843866648738597351082145939291003985330887228281009497365511566638711627601)
def q11EdgeS004G006082E0LogP6 : Rat := ((35620947004920127608046304629940410132668709943750469736462828368464094927031720539471706040124108378640301878881836748964779361 : Rat) / 1048092934356061720653807345898125238019706431193381620013464694063586636860482374900702169436224465954877650164480919414559545036005332321)
theorem q11EdgeS004G006082E0LogH6_exact : hsum (q11EdgeS004G006082E0LogY ^ 2) 6 0 = q11EdgeS004G006082E0LogH6 := by
  have hBridge1 : q11EdgeS004G006082E0LogY = N3.frac (42590112617) (317468019561) := rfl
  have hInt2 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42590112617 : Int) * (42590112617 : Int) * (100785943443983478632721 : Int) = (1813917692728742588689 : Int) * 317468019561 * 317468019561 := rfl
  have hBridge6 : (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogY) = N3.frac (1813917692728742588689) (100785943443983478632721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E0LogY ^ 2) = (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogY) := pow_two q11EdgeS004G006082E0LogY
  have hBridge8 : (q11EdgeS004G006082E0LogY ^ 2) = N3.frac (1813917692728742588689) (100785943443983478632721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G006082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G006082E0LogH5_exact : hsum (q11EdgeS004G006082E0LogY ^ 2) 5 1 = q11EdgeS004G006082E0LogH5 := by
  have hBridge1 : q11EdgeS004G006082E0LogY = N3.frac (42590112617) (317468019561) := rfl
  have hInt2 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42590112617 : Int) * (42590112617 : Int) * (100785943443983478632721 : Int) = (1813917692728742588689 : Int) * 317468019561 * 317468019561 := rfl
  have hBridge6 : (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogY) = N3.frac (1813917692728742588689) (100785943443983478632721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E0LogY ^ 2) = (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogY) := pow_two q11EdgeS004G006082E0LogY
  have hBridge8 : (q11EdgeS004G006082E0LogY ^ 2) = N3.frac (1813917692728742588689) (100785943443983478632721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1813917692728742588689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 100785943443983478632721 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G006082E0LogY ^ 2) * q11EdgeS004G006082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082E0LogY ^ 2) * q11EdgeS004G006082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G006082E0LogY ^ 2) * q11EdgeS004G006082E0LogH6)) = q11EdgeS004G006082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082E0LogY ^ 2) 5 0 q11EdgeS004G006082E0LogH6 q11EdgeS004G006082E0LogH5 q11EdgeS004G006082E0LogH6_exact hBridge32
theorem q11EdgeS004G006082E0LogH4_exact : hsum (q11EdgeS004G006082E0LogY ^ 2) 4 2 = q11EdgeS004G006082E0LogH4 := by
  have hBridge1 : q11EdgeS004G006082E0LogY = N3.frac (42590112617) (317468019561) := rfl
  have hInt2 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42590112617 : Int) * (42590112617 : Int) * (100785943443983478632721 : Int) = (1813917692728742588689 : Int) * 317468019561 * 317468019561 := rfl
  have hBridge6 : (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogY) = N3.frac (1813917692728742588689) (100785943443983478632721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E0LogY ^ 2) = (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogY) := pow_two q11EdgeS004G006082E0LogY
  have hBridge8 : (q11EdgeS004G006082E0LogY ^ 2) = N3.frac (1813917692728742588689) (100785943443983478632721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082E0LogH4 = N3.frac (13888526384177493188372) (123182819764868696106659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1108645377883818264959931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1813917692728742588689 : Int) * (1 : Int) * (1108645377883818264959931 : Int) = (1813917692728742588689 : Int) * 100785943443983478632721 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G006082E0LogY ^ 2) * q11EdgeS004G006082E0LogH5) = N3.frac (1813917692728742588689) (1108645377883818264959931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1108645377883818264959931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (123182819764868696106659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1108645377883818264959931 + (1813917692728742588689 : Int) * 9) * (123182819764868696106659 : Int) = (13888526384177493188372 : Int) * 9 * 1108645377883818264959931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082E0LogY ^ 2) * q11EdgeS004G006082E0LogH5)) = N3.frac (13888526384177493188372) (123182819764868696106659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123182819764868696106659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123182819764868696106659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13888526384177493188372 : Int) * 123182819764868696106659 = (13888526384177493188372 : Int) * 123182819764868696106659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G006082E0LogY ^ 2) * q11EdgeS004G006082E0LogH5)) = q11EdgeS004G006082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082E0LogY ^ 2) 4 1 q11EdgeS004G006082E0LogH5 q11EdgeS004G006082E0LogH4 q11EdgeS004G006082E0LogH5_exact hBridge32
theorem q11EdgeS004G006082E0LogH3_exact : hsum (q11EdgeS004G006082E0LogY ^ 2) 3 3 = q11EdgeS004G006082E0LogH3 := by
  have hBridge1 : q11EdgeS004G006082E0LogY = N3.frac (42590112617) (317468019561) := rfl
  have hInt2 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42590112617 : Int) * (42590112617 : Int) * (100785943443983478632721 : Int) = (1813917692728742588689 : Int) * 317468019561 * 317468019561 := rfl
  have hBridge6 : (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogY) = N3.frac (1813917692728742588689) (100785943443983478632721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E0LogY ^ 2) = (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogY) := pow_two q11EdgeS004G006082E0LogY
  have hBridge8 : (q11EdgeS004G006082E0LogY ^ 2) = N3.frac (1813917692728742588689) (100785943443983478632721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082E0LogH3 = N3.frac (1798777887461684738044872544171284311208294185) (12415096706092466635283958709644008049303389139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082E0LogH4 = N3.frac (13888526384177493188372) (123182819764868696106659) := rfl
  have hInt19 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123182819764868696106659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12415096706092466635283958709644008049303389139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1813917692728742588689 : Int) * (13888526384177493188372 : Int) * (12415096706092466635283958709644008049303389139 : Int) = (25192643734189504432878442793568875593524308 : Int) * 100785943443983478632721 * 123182819764868696106659 := rfl
  have hBridge23 : ((q11EdgeS004G006082E0LogY ^ 2) * q11EdgeS004G006082E0LogH4) = N3.frac (25192643734189504432878442793568875593524308) (12415096706092466635283958709644008049303389139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12415096706092466635283958709644008049303389139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12415096706092466635283958709644008049303389139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12415096706092466635283958709644008049303389139 + (25192643734189504432878442793568875593524308 : Int) * 7) * (12415096706092466635283958709644008049303389139 : Int) = (1798777887461684738044872544171284311208294185 : Int) * 7 * 12415096706092466635283958709644008049303389139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082E0LogY ^ 2) * q11EdgeS004G006082E0LogH4)) = N3.frac (1798777887461684738044872544171284311208294185) (12415096706092466635283958709644008049303389139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12415096706092466635283958709644008049303389139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12415096706092466635283958709644008049303389139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1798777887461684738044872544171284311208294185 : Int) * 12415096706092466635283958709644008049303389139 = (1798777887461684738044872544171284311208294185 : Int) * 12415096706092466635283958709644008049303389139 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G006082E0LogY ^ 2) * q11EdgeS004G006082E0LogH4)) = q11EdgeS004G006082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082E0LogY ^ 2) 3 2 q11EdgeS004G006082E0LogH4 q11EdgeS004G006082E0LogH3 q11EdgeS004G006082E0LogH4_exact hBridge32
theorem q11EdgeS004G006082E0LogH2_exact : hsum (q11EdgeS004G006082E0LogY ^ 2) 2 4 = q11EdgeS004G006082E0LogH2 := by
  have hBridge1 : q11EdgeS004G006082E0LogY = N3.frac (42590112617) (317468019561) := rfl
  have hInt2 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42590112617 : Int) * (42590112617 : Int) * (100785943443983478632721 : Int) = (1813917692728742588689 : Int) * 317468019561 * 317468019561 := rfl
  have hBridge6 : (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogY) = N3.frac (1813917692728742588689) (100785943443983478632721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E0LogY ^ 2) = (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogY) := pow_two q11EdgeS004G006082E0LogY
  have hBridge8 : (q11EdgeS004G006082E0LogY ^ 2) = N3.frac (1813917692728742588689) (100785943443983478632721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082E0LogH2 = N3.frac (1267581409648600823028957073877702469772999051516853509193258948784544) (6256336172359104590828501903161978165041365208922268405419675607086095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082E0LogH3 = N3.frac (1798777887461684738044872544171284311208294185) (12415096706092466635283958709644008049303389139) := rfl
  have hInt19 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12415096706092466635283958709644008049303389139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1251267234471820918165700380632395633008273041784453681083935121417219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1813917692728742588689 : Int) * (1798777887461684738044872544171284311208294185 : Int) * (1251267234471820918165700380632395633008273041784453681083935121417219 : Int) = (3262835035355980972651338649061367352945201946479965621864765473465 : Int) * 100785943443983478632721 * 12415096706092466635283958709644008049303389139 := rfl
  have hBridge23 : ((q11EdgeS004G006082E0LogY ^ 2) * q11EdgeS004G006082E0LogH3) = N3.frac (3262835035355980972651338649061367352945201946479965621864765473465) (1251267234471820918165700380632395633008273041784453681083935121417219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1251267234471820918165700380632395633008273041784453681083935121417219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6256336172359104590828501903161978165041365208922268405419675607086095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1251267234471820918165700380632395633008273041784453681083935121417219 + (3262835035355980972651338649061367352945201946479965621864765473465 : Int) * 5) * (6256336172359104590828501903161978165041365208922268405419675607086095 : Int) = (1267581409648600823028957073877702469772999051516853509193258948784544 : Int) * 5 * 1251267234471820918165700380632395633008273041784453681083935121417219 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082E0LogY ^ 2) * q11EdgeS004G006082E0LogH3)) = N3.frac (1267581409648600823028957073877702469772999051516853509193258948784544) (6256336172359104590828501903161978165041365208922268405419675607086095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6256336172359104590828501903161978165041365208922268405419675607086095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6256336172359104590828501903161978165041365208922268405419675607086095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1267581409648600823028957073877702469772999051516853509193258948784544 : Int) * 6256336172359104590828501903161978165041365208922268405419675607086095 = (1267581409648600823028957073877702469772999051516853509193258948784544 : Int) * 6256336172359104590828501903161978165041365208922268405419675607086095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G006082E0LogY ^ 2) * q11EdgeS004G006082E0LogH3)) = q11EdgeS004G006082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082E0LogY ^ 2) 2 3 q11EdgeS004G006082E0LogH3 q11EdgeS004G006082E0LogH2 q11EdgeS004G006082E0LogH3_exact hBridge32
theorem q11EdgeS004G006082E0LogH1_exact : hsum (q11EdgeS004G006082E0LogY ^ 2) 1 5 = q11EdgeS004G006082E0LogH1 := by
  have hBridge1 : q11EdgeS004G006082E0LogY = N3.frac (42590112617) (317468019561) := rfl
  have hInt2 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42590112617 : Int) * (42590112617 : Int) * (100785943443983478632721 : Int) = (1813917692728742588689 : Int) * 317468019561 * 317468019561 := rfl
  have hBridge6 : (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogY) = N3.frac (1813917692728742588689) (100785943443983478632721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E0LogY ^ 2) = (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogY) := pow_two q11EdgeS004G006082E0LogY
  have hBridge8 : (q11EdgeS004G006082E0LogY ^ 2) = N3.frac (1813917692728742588689) (100785943443983478632721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082E0LogH1 = N3.frac (212482869557246566467778598090384534837651647832095797728819241038245022368735835907849460981) (630550743633932788121997716100504843418178442334296160827971311456517780173973473329531114495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082E0LogH2 = N3.frac (1267581409648600823028957073877702469772999051516853509193258948784544) (6256336172359104590828501903161978165041365208922268405419675607086095) := rfl
  have hInt19 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6256336172359104590828501903161978165041365208922268405419675607086095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (630550743633932788121997716100504843418178442334296160827971311456517780173973473329531114495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1813917692728742588689 : Int) * (1267581409648600823028957073877702469772999051516853509193258948784544 : Int) * (630550743633932788121997716100504843418178442334296160827971311456517780173973473329531114495 : Int) = (2299288345935637093779359390216253698258833720663744119495470552739095644078011464672422816 : Int) * 100785943443983478632721 * 6256336172359104590828501903161978165041365208922268405419675607086095 := rfl
  have hBridge23 : ((q11EdgeS004G006082E0LogY ^ 2) * q11EdgeS004G006082E0LogH2) = N3.frac (2299288345935637093779359390216253698258833720663744119495470552739095644078011464672422816) (630550743633932788121997716100504843418178442334296160827971311456517780173973473329531114495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (630550743633932788121997716100504843418178442334296160827971311456517780173973473329531114495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (630550743633932788121997716100504843418178442334296160827971311456517780173973473329531114495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 630550743633932788121997716100504843418178442334296160827971311456517780173973473329531114495 + (2299288345935637093779359390216253698258833720663744119495470552739095644078011464672422816 : Int) * 3) * (630550743633932788121997716100504843418178442334296160827971311456517780173973473329531114495 : Int) = (212482869557246566467778598090384534837651647832095797728819241038245022368735835907849460981 : Int) * 3 * 630550743633932788121997716100504843418178442334296160827971311456517780173973473329531114495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082E0LogY ^ 2) * q11EdgeS004G006082E0LogH2)) = N3.frac (212482869557246566467778598090384534837651647832095797728819241038245022368735835907849460981) (630550743633932788121997716100504843418178442334296160827971311456517780173973473329531114495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (630550743633932788121997716100504843418178442334296160827971311456517780173973473329531114495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (630550743633932788121997716100504843418178442334296160827971311456517780173973473329531114495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (212482869557246566467778598090384534837651647832095797728819241038245022368735835907849460981 : Int) * 630550743633932788121997716100504843418178442334296160827971311456517780173973473329531114495 = (212482869557246566467778598090384534837651647832095797728819241038245022368735835907849460981 : Int) * 630550743633932788121997716100504843418178442334296160827971311456517780173973473329531114495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G006082E0LogY ^ 2) * q11EdgeS004G006082E0LogH2)) = q11EdgeS004G006082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082E0LogY ^ 2) 1 4 q11EdgeS004G006082E0LogH2 q11EdgeS004G006082E0LogH1 q11EdgeS004G006082E0LogH2_exact hBridge32
theorem q11EdgeS004G006082E0LogH0_exact : hsum (q11EdgeS004G006082E0LogY ^ 2) 0 6 = q11EdgeS004G006082E0LogH0 := by
  have hBridge1 : q11EdgeS004G006082E0LogY = N3.frac (42590112617) (317468019561) := rfl
  have hInt2 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42590112617 : Int) * (42590112617 : Int) * (100785943443983478632721 : Int) = (1813917692728742588689 : Int) * 317468019561 * 317468019561 := rfl
  have hBridge6 : (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogY) = N3.frac (1813917692728742588689) (100785943443983478632721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E0LogY ^ 2) = (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogY) := pow_two q11EdgeS004G006082E0LogY
  have hBridge8 : (q11EdgeS004G006082E0LogY ^ 2) = N3.frac (1813917692728742588689) (100785943443983478632721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G006082E0LogH0 = N3.frac (63936078022942938532672646533624777156970617328061591474049206486786535046260615155143835562967666238742777141834804) (63550651586451275462537274012482885355665712518408958094923279780740111691021466533061717280261678126240569904390895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G006082E0LogH1 = N3.frac (212482869557246566467778598090384534837651647832095797728819241038245022368735835907849460981) (630550743633932788121997716100504843418178442334296160827971311456517780173973473329531114495) := rfl
  have hInt19 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (630550743633932788121997716100504843418178442334296160827971311456517780173973473329531114495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63550651586451275462537274012482885355665712518408958094923279780740111691021466533061717280261678126240569904390895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1813917692728742588689 : Int) * (212482869557246566467778598090384534837651647832095797728819241038245022368735835907849460981 : Int) * (63550651586451275462537274012482885355665712518408958094923279780740111691021466533061717280261678126240569904390895 : Int) = (385426436491663070135372521141891801304904809652633379125926706046423355239148622082118282705988112502207237443909 : Int) * 100785943443983478632721 * 630550743633932788121997716100504843418178442334296160827971311456517780173973473329531114495 := rfl
  have hBridge23 : ((q11EdgeS004G006082E0LogY ^ 2) * q11EdgeS004G006082E0LogH1) = N3.frac (385426436491663070135372521141891801304904809652633379125926706046423355239148622082118282705988112502207237443909) (63550651586451275462537274012482885355665712518408958094923279780740111691021466533061717280261678126240569904390895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63550651586451275462537274012482885355665712518408958094923279780740111691021466533061717280261678126240569904390895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (63550651586451275462537274012482885355665712518408958094923279780740111691021466533061717280261678126240569904390895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63550651586451275462537274012482885355665712518408958094923279780740111691021466533061717280261678126240569904390895 + (385426436491663070135372521141891801304904809652633379125926706046423355239148622082118282705988112502207237443909 : Int) * 1) * (63550651586451275462537274012482885355665712518408958094923279780740111691021466533061717280261678126240569904390895 : Int) = (63936078022942938532672646533624777156970617328061591474049206486786535046260615155143835562967666238742777141834804 : Int) * 1 * 63550651586451275462537274012482885355665712518408958094923279780740111691021466533061717280261678126240569904390895 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082E0LogY ^ 2) * q11EdgeS004G006082E0LogH1)) = N3.frac (63936078022942938532672646533624777156970617328061591474049206486786535046260615155143835562967666238742777141834804) (63550651586451275462537274012482885355665712518408958094923279780740111691021466533061717280261678126240569904390895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63550651586451275462537274012482885355665712518408958094923279780740111691021466533061717280261678126240569904390895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63550651586451275462537274012482885355665712518408958094923279780740111691021466533061717280261678126240569904390895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63936078022942938532672646533624777156970617328061591474049206486786535046260615155143835562967666238742777141834804 : Int) * 63550651586451275462537274012482885355665712518408958094923279780740111691021466533061717280261678126240569904390895 = (63936078022942938532672646533624777156970617328061591474049206486786535046260615155143835562967666238742777141834804 : Int) * 63550651586451275462537274012482885355665712518408958094923279780740111691021466533061717280261678126240569904390895 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G006082E0LogY ^ 2) * q11EdgeS004G006082E0LogH1)) = q11EdgeS004G006082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G006082E0LogY ^ 2) 0 5 q11EdgeS004G006082E0LogH1 q11EdgeS004G006082E0LogH0 q11EdgeS004G006082E0LogH1_exact hBridge32
theorem q11EdgeS004G006082E0LogP0_exact : (q11EdgeS004G006082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G006082E0LogP0 := by
  have hBridge1 : q11EdgeS004G006082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G006082E0LogP1_exact : (q11EdgeS004G006082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G006082E0LogP1 := by
  have hBridge1 : q11EdgeS004G006082E0LogP1 = N3.frac (1813917692728742588689) (100785943443983478632721) := rfl
  have hBridge2 : q11EdgeS004G006082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082E0LogY = N3.frac (42590112617) (317468019561) := rfl
  have hInt4 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42590112617 : Int) * (42590112617 : Int) * (100785943443983478632721 : Int) = (1813917692728742588689 : Int) * 317468019561 * 317468019561 := rfl
  have hBridge8 : (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogY) = N3.frac (1813917692728742588689) (100785943443983478632721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082E0LogY ^ 2) = (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogY) := pow_two q11EdgeS004G006082E0LogY
  have hBridge10 : (q11EdgeS004G006082E0LogY ^ 2) = N3.frac (1813917692728742588689) (100785943443983478632721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1813917692728742588689 : Int) * (100785943443983478632721 : Int) = (1813917692728742588689 : Int) * 1 * 100785943443983478632721 := rfl
  have hBridge15 : (q11EdgeS004G006082E0LogP0 * (q11EdgeS004G006082E0LogY ^ 2)) = N3.frac (1813917692728742588689) (100785943443983478632721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1813917692728742588689 : Int) * 100785943443983478632721 = (1813917692728742588689 : Int) * 100785943443983478632721 := rfl
  have hBridge19 : (q11EdgeS004G006082E0LogP0 * (q11EdgeS004G006082E0LogY ^ 2)) = q11EdgeS004G006082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082E0LogY ^ 2) 0 q11EdgeS004G006082E0LogP0 q11EdgeS004G006082E0LogP1 q11EdgeS004G006082E0LogP0_exact hBridge19
theorem q11EdgeS004G006082E0LogP2_exact : (q11EdgeS004G006082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G006082E0LogP2 := by
  have hBridge1 : q11EdgeS004G006082E0LogP2 = N3.frac (3290297395994365013604778132145145030738721) (10157806395893836337959602580617824767611863841) := rfl
  have hBridge2 : q11EdgeS004G006082E0LogP1 = N3.frac (1813917692728742588689) (100785943443983478632721) := rfl
  have hBridge3 : q11EdgeS004G006082E0LogY = N3.frac (42590112617) (317468019561) := rfl
  have hInt4 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42590112617 : Int) * (42590112617 : Int) * (100785943443983478632721 : Int) = (1813917692728742588689 : Int) * 317468019561 * 317468019561 := rfl
  have hBridge8 : (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogY) = N3.frac (1813917692728742588689) (100785943443983478632721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082E0LogY ^ 2) = (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogY) := pow_two q11EdgeS004G006082E0LogY
  have hBridge10 : (q11EdgeS004G006082E0LogY ^ 2) = N3.frac (1813917692728742588689) (100785943443983478632721) := hBridge9.trans hBridge8
  have hInt11 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10157806395893836337959602580617824767611863841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1813917692728742588689 : Int) * (1813917692728742588689 : Int) * (10157806395893836337959602580617824767611863841 : Int) = (3290297395994365013604778132145145030738721 : Int) * 100785943443983478632721 * 100785943443983478632721 := rfl
  have hBridge15 : (q11EdgeS004G006082E0LogP1 * (q11EdgeS004G006082E0LogY ^ 2)) = N3.frac (3290297395994365013604778132145145030738721) (10157806395893836337959602580617824767611863841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10157806395893836337959602580617824767611863841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10157806395893836337959602580617824767611863841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3290297395994365013604778132145145030738721 : Int) * 10157806395893836337959602580617824767611863841 = (3290297395994365013604778132145145030738721 : Int) * 10157806395893836337959602580617824767611863841 := rfl
  have hBridge19 : (q11EdgeS004G006082E0LogP1 * (q11EdgeS004G006082E0LogY ^ 2)) = q11EdgeS004G006082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082E0LogY ^ 2) 1 q11EdgeS004G006082E0LogP1 q11EdgeS004G006082E0LogP2 q11EdgeS004G006082E0LogP1_exact hBridge19
theorem q11EdgeS004G006082E0LogP3_exact : (q11EdgeS004G006082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G006082E0LogP3 := by
  have hBridge1 : q11EdgeS004G006082E0LogP3 = N3.frac (5968328660933488472397137048903911202721800965735812019528926769) (1023764100931489842135573038699232790643132488732734829977765099341361) := rfl
  have hBridge2 : q11EdgeS004G006082E0LogP2 = N3.frac (3290297395994365013604778132145145030738721) (10157806395893836337959602580617824767611863841) := rfl
  have hBridge3 : q11EdgeS004G006082E0LogY = N3.frac (42590112617) (317468019561) := rfl
  have hInt4 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42590112617 : Int) * (42590112617 : Int) * (100785943443983478632721 : Int) = (1813917692728742588689 : Int) * 317468019561 * 317468019561 := rfl
  have hBridge8 : (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogY) = N3.frac (1813917692728742588689) (100785943443983478632721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082E0LogY ^ 2) = (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogY) := pow_two q11EdgeS004G006082E0LogY
  have hBridge10 : (q11EdgeS004G006082E0LogY ^ 2) = N3.frac (1813917692728742588689) (100785943443983478632721) := hBridge9.trans hBridge8
  have hInt11 : (10157806395893836337959602580617824767611863841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1023764100931489842135573038699232790643132488732734829977765099341361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3290297395994365013604778132145145030738721 : Int) * (1813917692728742588689 : Int) * (1023764100931489842135573038699232790643132488732734829977765099341361 : Int) = (5968328660933488472397137048903911202721800965735812019528926769 : Int) * 10157806395893836337959602580617824767611863841 * 100785943443983478632721 := rfl
  have hBridge15 : (q11EdgeS004G006082E0LogP2 * (q11EdgeS004G006082E0LogY ^ 2)) = N3.frac (5968328660933488472397137048903911202721800965735812019528926769) (1023764100931489842135573038699232790643132488732734829977765099341361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1023764100931489842135573038699232790643132488732734829977765099341361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1023764100931489842135573038699232790643132488732734829977765099341361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5968328660933488472397137048903911202721800965735812019528926769 : Int) * 1023764100931489842135573038699232790643132488732734829977765099341361 = (5968328660933488472397137048903911202721800965735812019528926769 : Int) * 1023764100931489842135573038699232790643132488732734829977765099341361 := rfl
  have hBridge19 : (q11EdgeS004G006082E0LogP2 * (q11EdgeS004G006082E0LogY ^ 2)) = q11EdgeS004G006082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082E0LogY ^ 2) 2 q11EdgeS004G006082E0LogP2 q11EdgeS004G006082E0LogP3 q11EdgeS004G006082E0LogP2_exact hBridge19
theorem q11EdgeS004G006082E0LogP4_exact : (q11EdgeS004G006082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G006082E0LogP4 := by
  have hBridge1 : q11EdgeS004G006082E0LogP4 = N3.frac (10826056954087299253874643875781503512904619565739347918676305612846488263958968715841) (103181030776461728965417808089173519832065563291066644499122578238339273119377477453923273281) := rfl
  have hBridge2 : q11EdgeS004G006082E0LogP3 = N3.frac (5968328660933488472397137048903911202721800965735812019528926769) (1023764100931489842135573038699232790643132488732734829977765099341361) := rfl
  have hBridge3 : q11EdgeS004G006082E0LogY = N3.frac (42590112617) (317468019561) := rfl
  have hInt4 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42590112617 : Int) * (42590112617 : Int) * (100785943443983478632721 : Int) = (1813917692728742588689 : Int) * 317468019561 * 317468019561 := rfl
  have hBridge8 : (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogY) = N3.frac (1813917692728742588689) (100785943443983478632721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082E0LogY ^ 2) = (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogY) := pow_two q11EdgeS004G006082E0LogY
  have hBridge10 : (q11EdgeS004G006082E0LogY ^ 2) = N3.frac (1813917692728742588689) (100785943443983478632721) := hBridge9.trans hBridge8
  have hInt11 : (1023764100931489842135573038699232790643132488732734829977765099341361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (103181030776461728965417808089173519832065563291066644499122578238339273119377477453923273281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5968328660933488472397137048903911202721800965735812019528926769 : Int) * (1813917692728742588689 : Int) * (103181030776461728965417808089173519832065563291066644499122578238339273119377477453923273281 : Int) = (10826056954087299253874643875781503512904619565739347918676305612846488263958968715841 : Int) * 1023764100931489842135573038699232790643132488732734829977765099341361 * 100785943443983478632721 := rfl
  have hBridge15 : (q11EdgeS004G006082E0LogP3 * (q11EdgeS004G006082E0LogY ^ 2)) = N3.frac (10826056954087299253874643875781503512904619565739347918676305612846488263958968715841) (103181030776461728965417808089173519832065563291066644499122578238339273119377477453923273281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (103181030776461728965417808089173519832065563291066644499122578238339273119377477453923273281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (103181030776461728965417808089173519832065563291066644499122578238339273119377477453923273281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10826056954087299253874643875781503512904619565739347918676305612846488263958968715841 : Int) * 103181030776461728965417808089173519832065563291066644499122578238339273119377477453923273281 = (10826056954087299253874643875781503512904619565739347918676305612846488263958968715841 : Int) * 103181030776461728965417808089173519832065563291066644499122578238339273119377477453923273281 := rfl
  have hBridge19 : (q11EdgeS004G006082E0LogP3 * (q11EdgeS004G006082E0LogY ^ 2)) = q11EdgeS004G006082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082E0LogY ^ 2) 3 q11EdgeS004G006082E0LogP3 q11EdgeS004G006082E0LogP4 q11EdgeS004G006082E0LogP3_exact hBridge19
theorem q11EdgeS004G006082E0LogP5_exact : (q11EdgeS004G006082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G006082E0LogP5 := by
  have hBridge1 : q11EdgeS004G006082E0LogP5 = N3.frac (19637576251507992599117744954044745739952832761762620030113939388824142744618189787178826960632736381722449) (10399197532328390530233372111133563058199843866648738597351082145939291003985330887228281009497365511566638711627601) := rfl
  have hBridge2 : q11EdgeS004G006082E0LogP4 = N3.frac (10826056954087299253874643875781503512904619565739347918676305612846488263958968715841) (103181030776461728965417808089173519832065563291066644499122578238339273119377477453923273281) := rfl
  have hBridge3 : q11EdgeS004G006082E0LogY = N3.frac (42590112617) (317468019561) := rfl
  have hInt4 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42590112617 : Int) * (42590112617 : Int) * (100785943443983478632721 : Int) = (1813917692728742588689 : Int) * 317468019561 * 317468019561 := rfl
  have hBridge8 : (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogY) = N3.frac (1813917692728742588689) (100785943443983478632721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082E0LogY ^ 2) = (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogY) := pow_two q11EdgeS004G006082E0LogY
  have hBridge10 : (q11EdgeS004G006082E0LogY ^ 2) = N3.frac (1813917692728742588689) (100785943443983478632721) := hBridge9.trans hBridge8
  have hInt11 : (103181030776461728965417808089173519832065563291066644499122578238339273119377477453923273281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10399197532328390530233372111133563058199843866648738597351082145939291003985330887228281009497365511566638711627601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10826056954087299253874643875781503512904619565739347918676305612846488263958968715841 : Int) * (1813917692728742588689 : Int) * (10399197532328390530233372111133563058199843866648738597351082145939291003985330887228281009497365511566638711627601 : Int) = (19637576251507992599117744954044745739952832761762620030113939388824142744618189787178826960632736381722449 : Int) * 103181030776461728965417808089173519832065563291066644499122578238339273119377477453923273281 * 100785943443983478632721 := rfl
  have hBridge15 : (q11EdgeS004G006082E0LogP4 * (q11EdgeS004G006082E0LogY ^ 2)) = N3.frac (19637576251507992599117744954044745739952832761762620030113939388824142744618189787178826960632736381722449) (10399197532328390530233372111133563058199843866648738597351082145939291003985330887228281009497365511566638711627601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10399197532328390530233372111133563058199843866648738597351082145939291003985330887228281009497365511566638711627601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10399197532328390530233372111133563058199843866648738597351082145939291003985330887228281009497365511566638711627601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19637576251507992599117744954044745739952832761762620030113939388824142744618189787178826960632736381722449 : Int) * 10399197532328390530233372111133563058199843866648738597351082145939291003985330887228281009497365511566638711627601 = (19637576251507992599117744954044745739952832761762620030113939388824142744618189787178826960632736381722449 : Int) * 10399197532328390530233372111133563058199843866648738597351082145939291003985330887228281009497365511566638711627601 := rfl
  have hBridge19 : (q11EdgeS004G006082E0LogP4 * (q11EdgeS004G006082E0LogY ^ 2)) = q11EdgeS004G006082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082E0LogY ^ 2) 4 q11EdgeS004G006082E0LogP4 q11EdgeS004G006082E0LogP5 q11EdgeS004G006082E0LogP4_exact hBridge19
theorem q11EdgeS004G006082E0LogP6_exact : (q11EdgeS004G006082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G006082E0LogP6 := by
  have hBridge1 : q11EdgeS004G006082E0LogP6 = N3.frac (35620947004920127608046304629940410132668709943750469736462828368464094927031720539471706040124108378640301878881836748964779361) (1048092934356061720653807345898125238019706431193381620013464694063586636860482374900702169436224465954877650164480919414559545036005332321) := rfl
  have hBridge2 : q11EdgeS004G006082E0LogP5 = N3.frac (19637576251507992599117744954044745739952832761762620030113939388824142744618189787178826960632736381722449) (10399197532328390530233372111133563058199843866648738597351082145939291003985330887228281009497365511566638711627601) := rfl
  have hBridge3 : q11EdgeS004G006082E0LogY = N3.frac (42590112617) (317468019561) := rfl
  have hInt4 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (42590112617 : Int) * (42590112617 : Int) * (100785943443983478632721 : Int) = (1813917692728742588689 : Int) * 317468019561 * 317468019561 := rfl
  have hBridge8 : (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogY) = N3.frac (1813917692728742588689) (100785943443983478632721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082E0LogY ^ 2) = (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogY) := pow_two q11EdgeS004G006082E0LogY
  have hBridge10 : (q11EdgeS004G006082E0LogY ^ 2) = N3.frac (1813917692728742588689) (100785943443983478632721) := hBridge9.trans hBridge8
  have hInt11 : (10399197532328390530233372111133563058199843866648738597351082145939291003985330887228281009497365511566638711627601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1048092934356061720653807345898125238019706431193381620013464694063586636860482374900702169436224465954877650164480919414559545036005332321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19637576251507992599117744954044745739952832761762620030113939388824142744618189787178826960632736381722449 : Int) * (1813917692728742588689 : Int) * (1048092934356061720653807345898125238019706431193381620013464694063586636860482374900702169436224465954877650164480919414559545036005332321 : Int) = (35620947004920127608046304629940410132668709943750469736462828368464094927031720539471706040124108378640301878881836748964779361 : Int) * 10399197532328390530233372111133563058199843866648738597351082145939291003985330887228281009497365511566638711627601 * 100785943443983478632721 := rfl
  have hBridge15 : (q11EdgeS004G006082E0LogP5 * (q11EdgeS004G006082E0LogY ^ 2)) = N3.frac (35620947004920127608046304629940410132668709943750469736462828368464094927031720539471706040124108378640301878881836748964779361) (1048092934356061720653807345898125238019706431193381620013464694063586636860482374900702169436224465954877650164480919414559545036005332321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1048092934356061720653807345898125238019706431193381620013464694063586636860482374900702169436224465954877650164480919414559545036005332321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1048092934356061720653807345898125238019706431193381620013464694063586636860482374900702169436224465954877650164480919414559545036005332321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35620947004920127608046304629940410132668709943750469736462828368464094927031720539471706040124108378640301878881836748964779361 : Int) * 1048092934356061720653807345898125238019706431193381620013464694063586636860482374900702169436224465954877650164480919414559545036005332321 = (35620947004920127608046304629940410132668709943750469736462828368464094927031720539471706040124108378640301878881836748964779361 : Int) * 1048092934356061720653807345898125238019706431193381620013464694063586636860482374900702169436224465954877650164480919414559545036005332321 := rfl
  have hBridge19 : (q11EdgeS004G006082E0LogP5 * (q11EdgeS004G006082E0LogY ^ 2)) = q11EdgeS004G006082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082E0LogY ^ 2) 5 q11EdgeS004G006082E0LogP5 q11EdgeS004G006082E0LogP6 q11EdgeS004G006082E0LogP5_exact hBridge19
def q11EdgeS004G006082E0LogPositive : QI := ⟨((910523629349 : Rat) / 549755813888), ((56907726835 : Rat) / 34359738368)⟩
theorem q11EdgeS004G006082E0LogPositive_exact : logPos q11EdgeS004G006082E0LogArgument q11EdgeS004G006082E0LogK = q11EdgeS004G006082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G006082E0LogArgument q11EdgeS004G006082E0LogK q11EdgeS004G006082E0LogDown q11EdgeS004G006082E0LogUp q11EdgeS004G006082E0LogY q11EdgeS004G006082E0LogH0 q11EdgeS004G006082E0LogP6 q11EdgeS004G006082E0LogPositive
    q11EdgeS004G006082E0LogDown_exact q11EdgeS004G006082E0LogUp_exact q11EdgeS004G006082E0LogY_exact q11EdgeS004G006082E0LogH0_exact q11EdgeS004G006082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082E0LogDown = N3.frac (180029066089) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G006082E0LogUp = N3.frac (1440232528713) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G006082E0LogY = N3.frac (42590112617) (317468019561) := rfl
  have hBridge7 : q11EdgeS004G006082E0LogH0 = N3.frac (63936078022942938532672646533624777156970617328061591474049206486786535046260615155143835562967666238742777141834804) (63550651586451275462537274012482885355665712518408958094923279780740111691021466533061717280261678126240569904390895) := rfl
  have hBridge8 : q11EdgeS004G006082E0LogP6 = N3.frac (35620947004920127608046304629940410132668709943750469736462828368464094927031720539471706040124108378640301878881836748964779361) (1048092934356061720653807345898125238019706431193381620013464694063586636860482374900702169436224465954877650164480919414559545036005332321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (180029066089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180029066088 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G006082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (317468019561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317468019560 rfl
  have hInt15 : (0 : Int) * 317468019561 ≤ (42590112617 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42590112617 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G006082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63550651586451275462537274012482885355665712518408958094923279780740111691021466533061717280261678126240569904390895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20175299500961809201114182628886533606270202863971257681076733080226277569382527725388944114750366150580027073798956553650297095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42590112617 : Int) * (63936078022942938532672646533624777156970617328061591474049206486786535046260615155143835562967666238742777141834804 : Int) * (20175299500961809201114182628886533606270202863971257681076733080226277569382527725388944114750366150580027073798956553650297095 : Int) = (2723044763286438461871436749862513936336907678562154815192002737271725450059456904189272883460122499837723686966077684370122068 : Int) * 317468019561 * 63550651586451275462537274012482885355665712518408958094923279780740111691021466533061717280261678126240569904390895 := rfl
  have hBridge21 : (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogH0) = N3.frac (2723044763286438461871436749862513936336907678562154815192002737271725450059456904189272883460122499837723686966077684370122068) (20175299500961809201114182628886533606270202863971257681076733080226277569382527725388944114750366150580027073798956553650297095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (20175299500961809201114182628886533606270202863971257681076733080226277569382527725388944114750366150580027073798956553650297095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20175299500961809201114182628886533606270202863971257681076733080226277569382527725388944114750366150580027073798956553650297095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2723044763286438461871436749862513936336907678562154815192002737271725450059456904189272883460122499837723686966077684370122068 : Int) * (20175299500961809201114182628886533606270202863971257681076733080226277569382527725388944114750366150580027073798956553650297095 : Int) = (5446089526572876923742873499725027872673815357124309630384005474543450900118913808378545766920244999675447373932155368740244136 : Int) * 1 * 20175299500961809201114182628886533606270202863971257681076733080226277569382527725388944114750366150580027073798956553650297095 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogH0)) = N3.frac (5446089526572876923742873499725027872673815357124309630384005474543450900118913808378545766920244999675447373932155368740244136) (20175299500961809201114182628886533606270202863971257681076733080226277569382527725388944114750366150580027073798956553650297095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1048092934356061720653807345898125238019706431193381620013464694063586636860482374900702169436224465954877650164480919414559545036005332321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (332735988185896091271446228196711516176867942201577976716172478578361603008641822222871851759214445099749876385779143392112654311689801290583533531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42590112617 : Int) * (35620947004920127608046304629940410132668709943750469736462828368464094927031720539471706040124108378640301878881836748964779361 : Int) * (332735988185896091271446228196711516176867942201577976716172478578361603008641822222871851759214445099749876385779143392112654311689801290583533531081 : Int) = (1517100144463737087916702949539850577549528267256440241422602171447228174263259375307371953934004896503003734356454121174219111151547297737 : Int) * 317468019561 * 1048092934356061720653807345898125238019706431193381620013464694063586636860482374900702169436224465954877650164480919414559545036005332321 := rfl
  have hBridge31 : (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogP6) = N3.frac (1517100144463737087916702949539850577549528267256440241422602171447228174263259375307371953934004896503003734356454121174219111151547297737) (332735988185896091271446228196711516176867942201577976716172478578361603008641822222871851759214445099749876385779143392112654311689801290583533531081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (317468019561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (42590112617 : Int) * (42590112617 : Int) * (100785943443983478632721 : Int) = (1813917692728742588689 : Int) * 317468019561 * 317468019561 := rfl
  have hBridge36 : (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogY) = N3.frac (1813917692728742588689) (100785943443983478632721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G006082E0LogY ^ 2) = (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogY) := pow_two q11EdgeS004G006082E0LogY
  have hBridge38 : (q11EdgeS004G006082E0LogY ^ 2) = N3.frac (1813917692728742588689) (100785943443983478632721) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 100785943443983478632721 - (1813917692728742588689 : Int) * 1) * (100785943443983478632721 : Int) = (98972025751254736044032 : Int) * 1 * 100785943443983478632721 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G006082E0LogY ^ 2)) = N3.frac (98972025751254736044032) (100785943443983478632721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (332735988185896091271446228196711516176867942201577976716172478578361603008641822222871851759214445099749876385779143392112654311689801290583533531081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (100785943443983478632721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (326747497377022200900369395360587683115611241492933520642742947993368015646437601766235153352751154330509745036373964252624832403777478064819931185152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (98972025751254736044032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1517100144463737087916702949539850577549528267256440241422602171447228174263259375307371953934004896503003734356454121174219111151547297737 : Int) * 100785943443983478632721 * (326747497377022200900369395360587683115611241492933520642742947993368015646437601766235153352751154330509745036373964252624832403777478064819931185152 : Int) = (1517100144463737087916702949539850577549528267256440241422602171447228174263259375307371953934004896503003734356454121174219111151547297737 : Int) * 332735988185896091271446228196711516176867942201577976716172478578361603008641822222871851759214445099749876385779143392112654311689801290583533531081 * (98972025751254736044032 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogP6) / ((1 : Rat) - (q11EdgeS004G006082E0LogY ^ 2))) = N3.frac (1517100144463737087916702949539850577549528267256440241422602171447228174263259375307371953934004896503003734356454121174219111151547297737) (326747497377022200900369395360587683115611241492933520642742947993368015646437601766235153352751154330509745036373964252624832403777478064819931185152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (326747497377022200900369395360587683115611241492933520642742947993368015646437601766235153352751154330509745036373964252624832403777478064819931185152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (163373748688511100450184697680293841557805620746466760321371473996684007823218800883117576676375577165254872518186982126312416201888739032409965592576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1517100144463737087916702949539850577549528267256440241422602171447228174263259375307371953934004896503003734356454121174219111151547297737 : Int) * (163373748688511100450184697680293841557805620746466760321371473996684007823218800883117576676375577165254872518186982126312416201888739032409965592576 : Int) = (1517100144463737087916702949539850577549528267256440241422602171447228174263259375307371953934004896503003734356454121174219111151547297737 : Int) * 1 * 326747497377022200900369395360587683115611241492933520642742947993368015646437601766235153352751154330509745036373964252624832403777478064819931185152 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogP6) / ((1 : Rat) - (q11EdgeS004G006082E0LogY ^ 2)))) = N3.frac (1517100144463737087916702949539850577549528267256440241422602171447228174263259375307371953934004896503003734356454121174219111151547297737) (163373748688511100450184697680293841557805620746466760321371473996684007823218800883117576676375577165254872518186982126312416201888739032409965592576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G006082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G006082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G006082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G006082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1440232528713 : Int) * 137438953472 - (180029066089 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS004G006082E0LogUp - q11EdgeS004G006082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1440232528712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (180029066089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1440232528712 : Int) = (1 : Int) * 1099511627776 * (180029066089 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G006082E0LogUp - q11EdgeS004G006082E0LogDown) / q11EdgeS004G006082E0LogDown) = N3.frac (1) (1440232528712) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (20175299500961809201114182628886533606270202863971257681076733080226277569382527725388944114750366150580027073798956553650297095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (163373748688511100450184697680293841557805620746466760321371473996684007823218800883117576676375577165254872518186982126312416201888739032409965592576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8985556177868110524760158372416161285679309141055671817675431069817620430277034048571466717200656744089017988500284016947182891103880646782548107591680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((5446089526572876923742873499725027872673815357124309630384005474543450900118913808378545766920244999675447373932155368740244136 : Int) * 163373748688511100450184697680293841557805620746466760321371473996684007823218800883117576676375577165254872518186982126312416201888739032409965592576 - (1517100144463737087916702949539850577549528267256440241422602171447228174263259375307371953934004896503003734356454121174219111151547297737 : Int) * 20175299500961809201114182628886533606270202863971257681076733080226277569382527725388944114750366150580027073798956553650297095) * (8985556177868110524760158372416161285679309141055671817675431069817620430277034048571466717200656744089017988500284016947182891103880646782548107591680 : Int) = (2425547307820802192447739257938891278911228153484341287942716006767498126604125382274134482234798022056141321627711514024709328442866666618358264708049 : Int) * 20175299500961809201114182628886533606270202863971257681076733080226277569382527725388944114750366150580027073798956553650297095 * 163373748688511100450184697680293841557805620746466760321371473996684007823218800883117576676375577165254872518186982126312416201888739032409965592576 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogP6) / ((1 : Rat) - (q11EdgeS004G006082E0LogY ^ 2))))) = N3.frac (2425547307820802192447739257938891278911228153484341287942716006767498126604125382274134482234798022056141321627711514024709328442866666618358264708049) (8985556177868110524760158372416161285679309141055671817675431069817620430277034048571466717200656744089017988500284016947182891103880646782548107591680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G006082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (8985556177868110524760158372416161285679309141055671817675431069817620430277034048571466717200656744089017988500284016947182891103880646782548107591680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (856929414545832684017196500054947022025996126275603467719596011144411128070548443658014938087526010903264807558086778349607743368518891027693568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2425547307820802192447739257938891278911228153484341287942716006767498126604125382274134482234798022056141321627711514024709328442866666618358264708049 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 8985556177868110524760158372416161285679309141055671817675431069817620430277034048571466717200656744089017988500284016947182891103880646782548107591680) * (856929414545832684017196500054947022025996126275603467719596011144411128070548443658014938087526010903264807558086778349607743368518891027693568000000000000000000000 : Int) = (1419274632332359381235101435922065494652918270342675986370424625145586364541408207370471368783051655796393227607084849533240733298531586911912821158910001579954350337 : Int) * 8985556177868110524760158372416161285679309141055671817675431069817620430277034048571466717200656744089017988500284016947182891103880646782548107591680 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogP6) / ((1 : Rat) - (q11EdgeS004G006082E0LogY ^ 2))))) + ((q11EdgeS004G006082E0LogK : Rat) * L2.lo)) = N3.frac (1419274632332359381235101435922065494652918270342675986370424625145586364541408207370471368783051655796393227607084849533240733298531586911912821158910001579954350337) (856929414545832684017196500054947022025996126275603467719596011144411128070548443658014938087526010903264807558086778349607743368518891027693568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (20175299500961809201114182628886533606270202863971257681076733080226277569382527725388944114750366150580027073798956553650297095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (163373748688511100450184697680293841557805620746466760321371473996684007823218800883117576676375577165254872518186982126312416201888739032409965592576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8985556177868110524760158372416161285679309141055671817675431069817620430277034048571466717200656744089017988500284016947182891103880646782548107591680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((5446089526572876923742873499725027872673815357124309630384005474543450900118913808378545766920244999675447373932155368740244136 : Int) * 163373748688511100450184697680293841557805620746466760321371473996684007823218800883117576676375577165254872518186982126312416201888739032409965592576 + (1517100144463737087916702949539850577549528267256440241422602171447228174263259375307371953934004896503003734356454121174219111151547297737 : Int) * 20175299500961809201114182628886533606270202863971257681076733080226277569382527725388944114750366150580027073798956553650297095) * (8985556177868110524760158372416161285679309141055671817675431069817620430277034048571466717200656744089017988500284016947182891103880646782548107591680 : Int) = (2425547307987683208338750337609728603360611717014789397340924433323984365463320481443093013518608936988881860243041924803919281772030768845028467459119 : Int) * 20175299500961809201114182628886533606270202863971257681076733080226277569382527725388944114750366150580027073798956553650297095 * 163373748688511100450184697680293841557805620746466760321371473996684007823218800883117576676375577165254872518186982126312416201888739032409965592576 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogP6) / ((1 : Rat) - (q11EdgeS004G006082E0LogY ^ 2))))) = N3.frac (2425547307987683208338750337609728603360611717014789397340924433323984365463320481443093013518608936988881860243041924803919281772030768845028467459119) (8985556177868110524760158372416161285679309141055671817675431069817620430277034048571466717200656744089017988500284016947182891103880646782548107591680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (8985556177868110524760158372416161285679309141055671817675431069817620430277034048571466717200656744089017988500284016947182891103880646782548107591680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1440232528712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (8985556177868110524760158372416161285679309141055671817675431069817620430277034048571466717200656744089017988500284016947182891103880646782548107591680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2425547307987683208338750337609728603360611717014789397340924433323984365463320481443093013518608936988881860243041924803919281772030768845028467459119 : Int) * 1440232528712 + (1 : Int) * 8985556177868110524760158372416161285679309141055671817675431069817620430277034048571466717200656744089017988500284016947182891103880646782548107591680) * (8985556177868110524760158372416161285679309141055671817675431069817620430277034048571466717200656744089017988500284016947182891103880646782548107591680 : Int) = (2425547307993922170449892136166320569043616122619618350593407463690527727861839192306795789098202769426285223798137121999238080747164177316975501427759 : Int) * 8985556177868110524760158372416161285679309141055671817675431069817620430277034048571466717200656744089017988500284016947182891103880646782548107591680 * 1440232528712 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogP6) / ((1 : Rat) - (q11EdgeS004G006082E0LogY ^ 2))))) + ((q11EdgeS004G006082E0LogUp - q11EdgeS004G006082E0LogDown) / q11EdgeS004G006082E0LogDown)) = N3.frac (2425547307993922170449892136166320569043616122619618350593407463690527727861839192306795789098202769426285223798137121999238080747164177316975501427759) (8985556177868110524760158372416161285679309141055671817675431069817620430277034048571466717200656744089017988500284016947182891103880646782548107591680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G006082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (8985556177868110524760158372416161285679309141055671817675431069817620430277034048571466717200656744089017988500284016947182891103880646782548107591680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (856929414545832684017196500054947022025996126275603467719596011144411128070548443658014938087526010903264807558086778349607743368518891027693568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2425547307993922170449892136166320569043616122619618350593407463690527727861839192306795789098202769426285223798137121999238080747164177316975501427759 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 8985556177868110524760158372416161285679309141055671817675431069817620430277034048571466717200656744089017988500284016947182891103880646782548107591680) * (856929414545832684017196500054947022025996126275603467719596011144411128070548443658014938087526010903264807558086778349607743368518891027693568000000000000000000000 : Int) = (1419274632348869388904562113124592112769479042845585588079985980279133283877065772694520035520031981062972553817567153292120088565226426268574770555226316400583956223 : Int) * 8985556177868110524760158372416161285679309141055671817675431069817620430277034048571466717200656744089017988500284016947182891103880646782548107591680 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogP6) / ((1 : Rat) - (q11EdgeS004G006082E0LogY ^ 2))))) + ((q11EdgeS004G006082E0LogUp - q11EdgeS004G006082E0LogDown) / q11EdgeS004G006082E0LogDown)) + ((q11EdgeS004G006082E0LogK : Rat) * L2.hi)) = N3.frac (1419274632348869388904562113124592112769479042845585588079985980279133283877065772694520035520031981062972553817567153292120088565226426268574770555226316400583956223) (856929414545832684017196500054947022025996126275603467719596011144411128070548443658014938087526010903264807558086778349607743368518891027693568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (856929414545832684017196500054947022025996126275603467719596011144411128070548443658014938087526010903264807558086778349607743368518891027693568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1821047258698 : Int) * 856929414545832684017196500054947022025996126275603467719596011144411128070548443658014938087526010903264807558086778349607743368518891027693568000000000000000000000 ≤ (1419274632332359381235101435922065494652918270342675986370424625145586364541408207370471368783051655796393227607084849533240733298531586911912821158910001579954350337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 565726791143204442883910667853919726211355767458920267592942082555824568354728966432485321222746654017885145290034764701135977661323110270856139062339550807444160512 rfl
  have hInt114 : (1419274632332359381235101435922065494652918270342675986370424625145586364541408207370471368783051655796393227607084849533240733298531586911912821158910001579954350337 : Int) * 1099511627776 < ((1821047258698 : Int)+1) * 856929414545832684017196500054947022025996126275603467719596011144411128070548443658014938087526010903264807558086778349607743368518891027693568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 291202623402628241133285832201027295814640358816683200126653928588586559715819477225529616864779356885379662268052013648471765707195780756837428937660449192555839487 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogP6) / ((1 : Rat) - (q11EdgeS004G006082E0LogY ^ 2))))) + ((q11EdgeS004G006082E0LogK : Rat) * L2.lo))) = N3.frac (1821047258698) 1099511627776 := root129_rdn_cert (1821047258698 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (856929414545832684017196500054947022025996126275603467719596011144411128070548443658014938087526010903264807558086778349607743368518891027693568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1821047258720 : Int)-1) * 856929414545832684017196500054947022025996126275603467719596011144411128070548443658014938087526010903264807558086778349607743368518891027693568000000000000000000000 < (1419274632348869388904562113124592112769479042845585588079985980279133283877065772694520035520031981062972553817567153292120088565226426268574770555226316400583956223 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 723154492923671433496120072008098541167594987530885411312012991742209047647014132233955510127276518166023586538135742244414787424635009194383057678470983700654850047 rfl
  have hInt118 : (1419274632348869388904562113124592112769479042845585588079985980279133283877065772694520035520031981062972553817567153292120088565226426268574770555226316400583956223 : Int) * 1099511627776 ≤ (1821047258720 : Int) * 856929414545832684017196500054947022025996126275603467719596011144411128070548443658014938087526010903264807558086778349607743368518891027693568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133774921622161250521076428046848480858401138744718056407583019402202080423534311424059427960249492737241221019951036105192955943883881833310510321529016299345149952 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogP6) / ((1 : Rat) - (q11EdgeS004G006082E0LogY ^ 2))))) + ((q11EdgeS004G006082E0LogUp - q11EdgeS004G006082E0LogDown) / q11EdgeS004G006082E0LogDown)) + ((q11EdgeS004G006082E0LogK : Rat) * L2.hi))) = N3.frac (1821047258720) 1099511627776 := root129_rup_cert (1821047258720 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G006082E0LogPositive.lo = N3.frac (910523629349) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G006082E0LogPositive.hi = N3.frac (56907726835) (34359738368) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1821047258698 : Int) * 549755813888 = (910523629349 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogP6) / ((1 : Rat) - (q11EdgeS004G006082E0LogY ^ 2))))) + ((q11EdgeS004G006082E0LogK : Rat) * L2.lo))) = q11EdgeS004G006082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1821047258720 : Int) * 34359738368 = (56907726835 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G006082E0LogY * q11EdgeS004G006082E0LogP6) / ((1 : Rat) - (q11EdgeS004G006082E0LogY ^ 2))))) + ((q11EdgeS004G006082E0LogUp - q11EdgeS004G006082E0LogDown) / q11EdgeS004G006082E0LogDown)) + ((q11EdgeS004G006082E0LogK : Rat) * L2.hi))) = q11EdgeS004G006082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G006082E0LogValue : QI := ⟨((910523629349 : Rat) / 549755813888), ((56907726835 : Rat) / 34359738368)⟩
theorem q11EdgeS004G006082E0LogValue_exact : logI q11EdgeS004G006082E0LogArgument = q11EdgeS004G006082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G006082E0LogArgument q11EdgeS004G006082E0LogK q11EdgeS004G006082E0LogPositive q11EdgeS004G006082E0LogValue q11EdgeS004G006082E0LogK_exact q11EdgeS004G006082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082E0LogArgument = N3.frac (9656137031630021586306325755904813783993921) (1842937639238312068403657790713748025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1842937639238312068403657790713748025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1842937639238312068403657790713748024999999 rfl
  have hInt7 : (0 : Int) * 1842937639238312068403657790713748025000000 < (9656137031630021586306325755904813783993921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9656137031630021586306325755904813783993920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G006082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082E0LogPositive.lo = N3.frac (910523629349) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G006082E0LogPositive.hi = N3.frac (56907726835) (34359738368) := rfl
  have hBridge11 : q11EdgeS004G006082E0LogValue.lo = N3.frac (910523629349) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G006082E0LogValue.hi = N3.frac (56907726835) (34359738368) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (910523629349 : Int) * 549755813888 = (910523629349 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G006082E0LogPositive.lo = q11EdgeS004G006082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (56907726835 : Int) * 34359738368 = (56907726835 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS004G006082E0LogPositive.hi = q11EdgeS004G006082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G006082E0AtanMagnitude : Rat := ((2991846231376852944161 : Rat) / 839638707675000000000)
def q11EdgeS004G006082E0AtanReduced : Rat := ((839638707675000000000 : Rat) / 2991846231376852944161)
def q11EdgeS004G006082E0AtanRatio : Rat := ((366708599323147055839 : Rat) / 12807023633182411776644)
def q11EdgeS004G006082E0AtanDown : Rat := ((15741376783 : Rat) / 549755813888)
def q11EdgeS004G006082E0AtanUp : Rat := ((31482753567 : Rat) / 1099511627776)
def q11EdgeS004G006082E0AtanIndex : Nat := 1
theorem q11EdgeS004G006082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G006082E0AtanArgument = q11EdgeS004G006082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G006082E0AtanArgument = N3.frac (2991846231376852944161) (839638707675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt5 : (0 : Int) * 839638707675000000000 ≤ (2991846231376852944161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2991846231376852944161 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G006082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G006082E0AtanMagnitude = N3.frac (2991846231376852944161) (839638707675000000000) := rfl
  have hInt8 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2991846231376852944161 : Int) * 839638707675000000000 = (2991846231376852944161 : Int) * 839638707675000000000 := rfl
  have hBridge11 : q11EdgeS004G006082E0AtanArgument = q11EdgeS004G006082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G006082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G006082E0AtanMagnitude = q11EdgeS004G006082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G006082E0AtanMagnitude = N3.frac (2991846231376852944161) (839638707675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt5 : (1 : Int) * 839638707675000000000 < (2991846231376852944161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2152207523701852944160 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G006082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (839638707675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2991846231376852944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2991846231376852944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 839638707675000000000 * (2991846231376852944161 : Int) = (839638707675000000000 : Int) * 1 * (2991846231376852944161 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G006082E0AtanMagnitude) = N3.frac (839638707675000000000) (2991846231376852944161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G006082E0AtanReduced = N3.frac (839638707675000000000) (2991846231376852944161) := rfl
  have hInt14 : (2991846231376852944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2991846231376852944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (839638707675000000000 : Int) * 2991846231376852944161 = (839638707675000000000 : Int) * 2991846231376852944161 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G006082E0AtanMagnitude) = q11EdgeS004G006082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G006082E0AtanIndex_exact : atIdx q11EdgeS004G006082E0AtanReduced = q11EdgeS004G006082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G006082E0AtanReduced = N3.frac (839638707675000000000) (2991846231376852944161) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2991846231376852944161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2991846231376852944160 rfl
  have hInt12 : (1 : Int) * 2991846231376852944161 ≤ (839638707675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3725263430023147055839 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G006082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2991846231376852944161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2991846231376852944160 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (839638707675000000000 : Int) * 8 < (3 : Int) * 2991846231376852944161 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2258429032730558832482 rfl
  have hBridge25 : q11EdgeS004G006082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G006082E0AtanIndex]
theorem q11EdgeS004G006082E0AtanRatio_exact : (q11EdgeS004G006082E0AtanReduced - (q11EdgeS004G006082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G006082E0AtanReduced * ((q11EdgeS004G006082E0AtanIndex : Rat) / 4)) = q11EdgeS004G006082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G006082E0AtanReduced = N3.frac (839638707675000000000) (2991846231376852944161) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G006082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G006082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G006082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G006082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2991846231376852944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11967384925507411776644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((839638707675000000000 : Int) * 4 - (1 : Int) * 2991846231376852944161) * (11967384925507411776644 : Int) = (366708599323147055839 : Int) * 2991846231376852944161 * 4 := rfl
  have hBridge16 : (q11EdgeS004G006082E0AtanReduced - ((q11EdgeS004G006082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (366708599323147055839) (11967384925507411776644) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2991846231376852944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2991846231376852944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (839638707675000000000 : Int) * (1 : Int) * (2991846231376852944161 : Int) = (209909676918750000000 : Int) * 2991846231376852944161 * 4 := rfl
  have hBridge22 : (q11EdgeS004G006082E0AtanReduced * ((q11EdgeS004G006082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (209909676918750000000) (2991846231376852944161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2991846231376852944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2991846231376852944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2991846231376852944161 + (209909676918750000000 : Int) * 1) * (2991846231376852944161 : Int) = (3201755908295602944161 : Int) * 1 * 2991846231376852944161 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G006082E0AtanReduced * ((q11EdgeS004G006082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3201755908295602944161) (2991846231376852944161) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (11967384925507411776644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2991846231376852944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12807023633182411776644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3201755908295602944161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (366708599323147055839 : Int) * 2991846231376852944161 * (12807023633182411776644 : Int) = (366708599323147055839 : Int) * 11967384925507411776644 * (3201755908295602944161 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G006082E0AtanReduced - ((q11EdgeS004G006082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082E0AtanReduced * ((q11EdgeS004G006082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (366708599323147055839) (12807023633182411776644) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G006082E0AtanRatio = N3.frac (366708599323147055839) (12807023633182411776644) := rfl
  have hInt35 : (12807023633182411776644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12807023633182411776644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (366708599323147055839 : Int) * 12807023633182411776644 = (366708599323147055839 : Int) * 12807023633182411776644 := rfl
  have hBridge38 : ((q11EdgeS004G006082E0AtanReduced - ((q11EdgeS004G006082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G006082E0AtanReduced * ((q11EdgeS004G006082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G006082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G006082E0AtanDown_exact : rdn q11EdgeS004G006082E0AtanRatio = q11EdgeS004G006082E0AtanDown := by
  have hBridge1 : q11EdgeS004G006082E0AtanRatio = N3.frac (366708599323147055839) (12807023633182411776644) := rfl
  have hInt2 : 0 < (12807023633182411776644 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (31482753566 : Int) * 12807023633182411776644 ≤ (366708599323147055839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3830540910941568871560 rfl
  have hInt4 : (366708599323147055839 : Int) * 1099511627776 < ((31482753566 : Int)+1) * 12807023633182411776644 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8976482722240842905083 rfl
  have hBridge5 : (rdn q11EdgeS004G006082E0AtanRatio) = N3.frac (31482753566) 1099511627776 := root129_rdn_cert (31482753566 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082E0AtanDown = N3.frac (15741376783) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31482753566 : Int) * 549755813888 = (15741376783 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G006082E0AtanRatio) = q11EdgeS004G006082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G006082E0AtanUp_exact : rup q11EdgeS004G006082E0AtanRatio = q11EdgeS004G006082E0AtanUp := by
  have hBridge1 : q11EdgeS004G006082E0AtanRatio = N3.frac (366708599323147055839) (12807023633182411776644) := rfl
  have hInt2 : 0 < (12807023633182411776644 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((31482753567 : Int)-1) * 12807023633182411776644 < (366708599323147055839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3830540910941568871559 rfl
  have hInt4 : (366708599323147055839 : Int) * 1099511627776 ≤ (31482753567 : Int) * 12807023633182411776644 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8976482722240842905084 rfl
  have hBridge5 : (rup q11EdgeS004G006082E0AtanRatio) = N3.frac (31482753567) 1099511627776 := root129_rup_cert (31482753567 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G006082E0AtanUp = N3.frac (31482753567) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31482753567 : Int) * 1099511627776 = (31482753567 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G006082E0AtanRatio) = q11EdgeS004G006082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G006082E0AtanH0 : Rat := ((794127464867854123709522335281505104909675848969148583075209281775986603894070916191668384563115612677040311519381202447 : Rat) / (315 * 2 ^ 390))
def q11EdgeS004G006082E0AtanH1 : Rat := ((875657716986194205118096162732352163617942235253656328164224357777743764551486801771623520902417 : Rat) / (315 * 2 ^ 312))
def q11EdgeS004G006082E0AtanH2 : Rat := ((1738222190385739423022602697985489935260135973094944413404751564922428367 : Rat) / (315 * 2 ^ 234))
def q11EdgeS004G006082E0AtanH3 : Rat := ((821570791134635731675731413144164160314143600605 : Rat) / (63 * 2 ^ 156))
def q11EdgeS004G006082E0AtanH4 : Rat := ((302028716859364626143653 : Rat) / (9 * 2 ^ 78))
def q11EdgeS004G006082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G006082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G006082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G006082E0AtanP1 : Rat := ((247790943024371429089 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G006082E0AtanP2 : Rat := ((61400351444907287793035848409840155369921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G006082E0AtanP3 : Rat := ((15214450986561403701087978364906631065934611181925772215031969 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G006082E0AtanP4 : Rat := ((3770003157558128463843327627249180035651720606237041513097060809656985092351546241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G006082E0AtanP5 : Rat := ((934172637616186593990613579266136976684211483964288598716213696914842124867607869157271088472036004449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G006082E0AtanP6 : Rat := ((231479518822479270383439257528996001798434914809160556727354301539988299365998916970541807015347053193815976248883692016961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G006082E0AtanH6_exact : hsum (-q11EdgeS004G006082E0AtanDown ^ 2) 6 0 = q11EdgeS004G006082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G006082E0AtanDown = N3.frac (15741376783) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15741376783 : Int) * (15741376783 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (247790943024371429089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanDown) = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E0AtanDown ^ 2) = (q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanDown) := pow_two q11EdgeS004G006082E0AtanDown
  have hBridge8 : (q11EdgeS004G006082E0AtanDown ^ 2) = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082E0AtanDown ^ 2)) = N3.frac (-247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G006082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G006082E0AtanH5_exact : hsum (-q11EdgeS004G006082E0AtanDown ^ 2) 5 1 = q11EdgeS004G006082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G006082E0AtanDown = N3.frac (15741376783) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15741376783 : Int) * (15741376783 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (247790943024371429089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanDown) = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E0AtanDown ^ 2) = (q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanDown) := pow_two q11EdgeS004G006082E0AtanDown
  have hBridge8 : (q11EdgeS004G006082E0AtanDown ^ 2) = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082E0AtanDown ^ 2)) = N3.frac (-247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-247790943024371429089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082E0AtanDown ^ 2)) * q11EdgeS004G006082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082E0AtanDown ^ 2)) * q11EdgeS004G006082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G006082E0AtanDown ^ 2)) * q11EdgeS004G006082E0AtanH6)) = q11EdgeS004G006082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082E0AtanDown ^ 2) 5 0 q11EdgeS004G006082E0AtanH6 q11EdgeS004G006082E0AtanH5 q11EdgeS004G006082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_69f1c161930b2f67 : q11EdgeS004G006082E0AtanH4 = N3.frac (302028716859364626143653) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G006082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082E0AtanH4_exact : hsum (-q11EdgeS004G006082E0AtanDown ^ 2) 4 2 = q11EdgeS004G006082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G006082E0AtanDown = N3.frac (15741376783) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15741376783 : Int) * (15741376783 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (247790943024371429089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanDown) = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E0AtanDown ^ 2) = (q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanDown) := pow_two q11EdgeS004G006082E0AtanDown
  have hBridge8 : (q11EdgeS004G006082E0AtanDown ^ 2) = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082E0AtanDown ^ 2)) = N3.frac (-247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082E0AtanH4 = N3.frac (302028716859364626143653) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_69f1c161930b2f67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-247790943024371429089 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-22526449365851948099 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G006082E0AtanDown ^ 2)) * q11EdgeS004G006082E0AtanH5) = N3.frac (-22526449365851948099) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-22526449365851948099 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (302028716859364626143653 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082E0AtanDown ^ 2)) * q11EdgeS004G006082E0AtanH5)) = N3.frac (302028716859364626143653) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (302028716859364626143653 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (302028716859364626143653 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G006082E0AtanDown ^ 2)) * q11EdgeS004G006082E0AtanH5)) = q11EdgeS004G006082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082E0AtanDown ^ 2) 4 1 q11EdgeS004G006082E0AtanH5 q11EdgeS004G006082E0AtanH4 q11EdgeS004G006082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fa88945dabfe8110 : q11EdgeS004G006082E0AtanH3 = N3.frac (821570791134635731675731413144164160314143600605) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G006082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082E0AtanH3_exact : hsum (-q11EdgeS004G006082E0AtanDown ^ 2) 3 3 = q11EdgeS004G006082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G006082E0AtanDown = N3.frac (15741376783) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15741376783 : Int) * (15741376783 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (247790943024371429089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanDown) = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E0AtanDown ^ 2) = (q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanDown) := pow_two q11EdgeS004G006082E0AtanDown
  have hBridge8 : (q11EdgeS004G006082E0AtanDown ^ 2) = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082E0AtanDown ^ 2)) = N3.frac (-247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082E0AtanH3 = N3.frac (821570791134635731675731413144164160314143600605) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fa88945dabfe8110
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082E0AtanH4 = N3.frac (302028716859364626143653) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_69f1c161930b2f67
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-247790943024371429089 : Int) * (302028716859364626143653 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-74839980571022830548757894106434034616922117 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082E0AtanDown ^ 2)) * q11EdgeS004G006082E0AtanH4) = N3.frac (-74839980571022830548757894106434034616922117) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-74839980571022830548757894106434034616922117 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (821570791134635731675731413144164160314143600605 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082E0AtanDown ^ 2)) * q11EdgeS004G006082E0AtanH4)) = N3.frac (821570791134635731675731413144164160314143600605) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (821570791134635731675731413144164160314143600605 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (821570791134635731675731413144164160314143600605 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G006082E0AtanDown ^ 2)) * q11EdgeS004G006082E0AtanH4)) = q11EdgeS004G006082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082E0AtanDown ^ 2) 3 2 q11EdgeS004G006082E0AtanH4 q11EdgeS004G006082E0AtanH3 q11EdgeS004G006082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e22b40477d29ae7b : q11EdgeS004G006082E0AtanH2 = N3.frac (1738222190385739423022602697985489935260135973094944413404751564922428367) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G006082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082E0AtanH2_exact : hsum (-q11EdgeS004G006082E0AtanDown ^ 2) 2 4 = q11EdgeS004G006082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G006082E0AtanDown = N3.frac (15741376783) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15741376783 : Int) * (15741376783 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (247790943024371429089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanDown) = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E0AtanDown ^ 2) = (q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanDown) := pow_two q11EdgeS004G006082E0AtanDown
  have hBridge8 : (q11EdgeS004G006082E0AtanDown ^ 2) = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082E0AtanDown ^ 2)) = N3.frac (-247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082E0AtanH2 = N3.frac (1738222190385739423022602697985489935260135973094944413404751564922428367) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e22b40477d29ae7b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082E0AtanH3 = N3.frac (821570791134635731675731413144164160314143600605) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fa88945dabfe8110
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-247790943024371429089 : Int) * (821570791134635731675731413144164160314143600605 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-203577801096530282191155861664095751508697578398599699240907894998845 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082E0AtanDown ^ 2)) * q11EdgeS004G006082E0AtanH3) = N3.frac (-203577801096530282191155861664095751508697578398599699240907894998845) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-203577801096530282191155861664095751508697578398599699240907894998845 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1738222190385739423022602697985489935260135973094944413404751564922428367 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082E0AtanDown ^ 2)) * q11EdgeS004G006082E0AtanH3)) = N3.frac (1738222190385739423022602697985489935260135973094944413404751564922428367) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1738222190385739423022602697985489935260135973094944413404751564922428367 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1738222190385739423022602697985489935260135973094944413404751564922428367 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G006082E0AtanDown ^ 2)) * q11EdgeS004G006082E0AtanH3)) = q11EdgeS004G006082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082E0AtanDown ^ 2) 2 3 q11EdgeS004G006082E0AtanH3 q11EdgeS004G006082E0AtanH2 q11EdgeS004G006082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_34c9a149ebc2e17a : q11EdgeS004G006082E0AtanH1 = N3.frac (875657716986194205118096162732352163617942235253656328164224357777743764551486801771623520902417) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G006082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082E0AtanH1_exact : hsum (-q11EdgeS004G006082E0AtanDown ^ 2) 1 5 = q11EdgeS004G006082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G006082E0AtanDown = N3.frac (15741376783) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15741376783 : Int) * (15741376783 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (247790943024371429089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanDown) = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E0AtanDown ^ 2) = (q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanDown) := pow_two q11EdgeS004G006082E0AtanDown
  have hBridge8 : (q11EdgeS004G006082E0AtanDown ^ 2) = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082E0AtanDown ^ 2)) = N3.frac (-247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082E0AtanH1 = N3.frac (875657716986194205118096162732352163617942235253656328164224357777743764551486801771623520902417) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_34c9a149ebc2e17a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082E0AtanH2 = N3.frac (1738222190385739423022602697985489935260135973094944413404751564922428367) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e22b40477d29ae7b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-247790943024371429089 : Int) * (1738222190385739423022602697985489935260135973094944413404751564922428367 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-430715715741570864236958938753195887073291494189534509366926680588544850729048823732022567663 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082E0AtanDown ^ 2)) * q11EdgeS004G006082E0AtanH2) = N3.frac (-430715715741570864236958938753195887073291494189534509366926680588544850729048823732022567663) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-430715715741570864236958938753195887073291494189534509366926680588544850729048823732022567663 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (875657716986194205118096162732352163617942235253656328164224357777743764551486801771623520902417 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082E0AtanDown ^ 2)) * q11EdgeS004G006082E0AtanH2)) = N3.frac (875657716986194205118096162732352163617942235253656328164224357777743764551486801771623520902417) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (875657716986194205118096162732352163617942235253656328164224357777743764551486801771623520902417 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (875657716986194205118096162732352163617942235253656328164224357777743764551486801771623520902417 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G006082E0AtanDown ^ 2)) * q11EdgeS004G006082E0AtanH2)) = q11EdgeS004G006082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082E0AtanDown ^ 2) 1 4 q11EdgeS004G006082E0AtanH2 q11EdgeS004G006082E0AtanH1 q11EdgeS004G006082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0033ab9e94debd52 : q11EdgeS004G006082E0AtanH0 = N3.frac (794127464867854123709522335281505104909675848969148583075209281775986603894070916191668384563115612677040311519381202447) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G006082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082E0AtanH0_exact : hsum (-q11EdgeS004G006082E0AtanDown ^ 2) 0 6 = q11EdgeS004G006082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G006082E0AtanDown = N3.frac (15741376783) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15741376783 : Int) * (15741376783 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (247790943024371429089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanDown) = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G006082E0AtanDown ^ 2) = (q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanDown) := pow_two q11EdgeS004G006082E0AtanDown
  have hBridge8 : (q11EdgeS004G006082E0AtanDown ^ 2) = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G006082E0AtanDown ^ 2)) = N3.frac (-247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G006082E0AtanH0 = N3.frac (794127464867854123709522335281505104909675848969148583075209281775986603894070916191668384563115612677040311519381202447) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0033ab9e94debd52
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G006082E0AtanH1 = N3.frac (875657716986194205118096162732352163617942235253656328164224357777743764551486801771623520902417) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_34c9a149ebc2e17a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-247790943024371429089 : Int) * (875657716986194205118096162732352163617942235253656328164224357777743764551486801771623520902417 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-216980051458577210023113137390149400731694723434821750628313253607147019312849734443223135364286641621308765204208113 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G006082E0AtanDown ^ 2)) * q11EdgeS004G006082E0AtanH1) = N3.frac (-216980051458577210023113137390149400731694723434821750628313253607147019312849734443223135364286641621308765204208113) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-216980051458577210023113137390149400731694723434821750628313253607147019312849734443223135364286641621308765204208113 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (794127464867854123709522335281505104909675848969148583075209281775986603894070916191668384563115612677040311519381202447 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082E0AtanDown ^ 2)) * q11EdgeS004G006082E0AtanH1)) = N3.frac (794127464867854123709522335281505104909675848969148583075209281775986603894070916191668384563115612677040311519381202447) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (794127464867854123709522335281505104909675848969148583075209281775986603894070916191668384563115612677040311519381202447 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (794127464867854123709522335281505104909675848969148583075209281775986603894070916191668384563115612677040311519381202447 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G006082E0AtanDown ^ 2)) * q11EdgeS004G006082E0AtanH1)) = q11EdgeS004G006082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G006082E0AtanDown ^ 2) 0 5 q11EdgeS004G006082E0AtanH1 q11EdgeS004G006082E0AtanH0 q11EdgeS004G006082E0AtanH1_exact hBridge33
theorem q11EdgeS004G006082E0AtanP0_exact : (q11EdgeS004G006082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G006082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G006082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G006082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_58bb33d0986cdba4 : q11EdgeS004G006082E0AtanP1 = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G006082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082E0AtanP1_exact : (q11EdgeS004G006082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G006082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G006082E0AtanP1 = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_58bb33d0986cdba4
  have hBridge2 : q11EdgeS004G006082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G006082E0AtanDown = N3.frac (15741376783) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15741376783 : Int) * (15741376783 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (247790943024371429089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanDown) = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082E0AtanDown ^ 2) = (q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanDown) := pow_two q11EdgeS004G006082E0AtanDown
  have hBridge10 : (q11EdgeS004G006082E0AtanDown ^ 2) = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (247790943024371429089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (247790943024371429089 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082E0AtanP0 * (q11EdgeS004G006082E0AtanDown ^ 2)) = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (247790943024371429089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (247790943024371429089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082E0AtanP0 * (q11EdgeS004G006082E0AtanDown ^ 2)) = q11EdgeS004G006082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082E0AtanDown ^ 2) 0 q11EdgeS004G006082E0AtanP0 q11EdgeS004G006082E0AtanP1 q11EdgeS004G006082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6669b3b73e5c7530 : q11EdgeS004G006082E0AtanP2 = N3.frac (61400351444907287793035848409840155369921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G006082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082E0AtanP2_exact : (q11EdgeS004G006082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G006082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G006082E0AtanP2 = N3.frac (61400351444907287793035848409840155369921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6669b3b73e5c7530
  have hBridge2 : q11EdgeS004G006082E0AtanP1 = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_58bb33d0986cdba4
  have hBridge3 : q11EdgeS004G006082E0AtanDown = N3.frac (15741376783) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15741376783 : Int) * (15741376783 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (247790943024371429089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanDown) = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082E0AtanDown ^ 2) = (q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanDown) := pow_two q11EdgeS004G006082E0AtanDown
  have hBridge10 : (q11EdgeS004G006082E0AtanDown ^ 2) = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (247790943024371429089 : Int) * (247790943024371429089 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (61400351444907287793035848409840155369921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082E0AtanP1 * (q11EdgeS004G006082E0AtanDown ^ 2)) = N3.frac (61400351444907287793035848409840155369921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61400351444907287793035848409840155369921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (61400351444907287793035848409840155369921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082E0AtanP1 * (q11EdgeS004G006082E0AtanDown ^ 2)) = q11EdgeS004G006082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082E0AtanDown ^ 2) 1 q11EdgeS004G006082E0AtanP1 q11EdgeS004G006082E0AtanP2 q11EdgeS004G006082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ac9c2d543782d615 : q11EdgeS004G006082E0AtanP3 = N3.frac (15214450986561403701087978364906631065934611181925772215031969) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G006082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082E0AtanP3_exact : (q11EdgeS004G006082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G006082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G006082E0AtanP3 = N3.frac (15214450986561403701087978364906631065934611181925772215031969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ac9c2d543782d615
  have hBridge2 : q11EdgeS004G006082E0AtanP2 = N3.frac (61400351444907287793035848409840155369921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6669b3b73e5c7530
  have hBridge3 : q11EdgeS004G006082E0AtanDown = N3.frac (15741376783) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15741376783 : Int) * (15741376783 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (247790943024371429089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanDown) = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082E0AtanDown ^ 2) = (q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanDown) := pow_two q11EdgeS004G006082E0AtanDown
  have hBridge10 : (q11EdgeS004G006082E0AtanDown ^ 2) = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61400351444907287793035848409840155369921 : Int) * (247790943024371429089 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (15214450986561403701087978364906631065934611181925772215031969 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082E0AtanP2 * (q11EdgeS004G006082E0AtanDown ^ 2)) = N3.frac (15214450986561403701087978364906631065934611181925772215031969) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15214450986561403701087978364906631065934611181925772215031969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (15214450986561403701087978364906631065934611181925772215031969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082E0AtanP2 * (q11EdgeS004G006082E0AtanDown ^ 2)) = q11EdgeS004G006082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082E0AtanDown ^ 2) 2 q11EdgeS004G006082E0AtanP2 q11EdgeS004G006082E0AtanP3 q11EdgeS004G006082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7de90e92b439d2af : q11EdgeS004G006082E0AtanP4 = N3.frac (3770003157558128463843327627249180035651720606237041513097060809656985092351546241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G006082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082E0AtanP4_exact : (q11EdgeS004G006082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G006082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G006082E0AtanP4 = N3.frac (3770003157558128463843327627249180035651720606237041513097060809656985092351546241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7de90e92b439d2af
  have hBridge2 : q11EdgeS004G006082E0AtanP3 = N3.frac (15214450986561403701087978364906631065934611181925772215031969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ac9c2d543782d615
  have hBridge3 : q11EdgeS004G006082E0AtanDown = N3.frac (15741376783) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15741376783 : Int) * (15741376783 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (247790943024371429089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanDown) = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082E0AtanDown ^ 2) = (q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanDown) := pow_two q11EdgeS004G006082E0AtanDown
  have hBridge10 : (q11EdgeS004G006082E0AtanDown ^ 2) = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15214450986561403701087978364906631065934611181925772215031969 : Int) * (247790943024371429089 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3770003157558128463843327627249180035651720606237041513097060809656985092351546241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082E0AtanP3 * (q11EdgeS004G006082E0AtanDown ^ 2)) = N3.frac (3770003157558128463843327627249180035651720606237041513097060809656985092351546241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3770003157558128463843327627249180035651720606237041513097060809656985092351546241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3770003157558128463843327627249180035651720606237041513097060809656985092351546241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082E0AtanP3 * (q11EdgeS004G006082E0AtanDown ^ 2)) = q11EdgeS004G006082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082E0AtanDown ^ 2) 3 q11EdgeS004G006082E0AtanP3 q11EdgeS004G006082E0AtanP4 q11EdgeS004G006082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2d5d8c0dffdbc17a : q11EdgeS004G006082E0AtanP5 = N3.frac (934172637616186593990613579266136976684211483964288598716213696914842124867607869157271088472036004449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G006082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082E0AtanP5_exact : (q11EdgeS004G006082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G006082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G006082E0AtanP5 = N3.frac (934172637616186593990613579266136976684211483964288598716213696914842124867607869157271088472036004449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2d5d8c0dffdbc17a
  have hBridge2 : q11EdgeS004G006082E0AtanP4 = N3.frac (3770003157558128463843327627249180035651720606237041513097060809656985092351546241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7de90e92b439d2af
  have hBridge3 : q11EdgeS004G006082E0AtanDown = N3.frac (15741376783) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15741376783 : Int) * (15741376783 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (247790943024371429089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanDown) = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082E0AtanDown ^ 2) = (q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanDown) := pow_two q11EdgeS004G006082E0AtanDown
  have hBridge10 : (q11EdgeS004G006082E0AtanDown ^ 2) = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3770003157558128463843327627249180035651720606237041513097060809656985092351546241 : Int) * (247790943024371429089 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (934172637616186593990613579266136976684211483964288598716213696914842124867607869157271088472036004449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082E0AtanP4 * (q11EdgeS004G006082E0AtanDown ^ 2)) = N3.frac (934172637616186593990613579266136976684211483964288598716213696914842124867607869157271088472036004449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (934172637616186593990613579266136976684211483964288598716213696914842124867607869157271088472036004449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (934172637616186593990613579266136976684211483964288598716213696914842124867607869157271088472036004449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082E0AtanP4 * (q11EdgeS004G006082E0AtanDown ^ 2)) = q11EdgeS004G006082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082E0AtanDown ^ 2) 4 q11EdgeS004G006082E0AtanP4 q11EdgeS004G006082E0AtanP5 q11EdgeS004G006082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dc9cb558f668035b : q11EdgeS004G006082E0AtanP6 = N3.frac (231479518822479270383439257528996001798434914809160556727354301539988299365998916970541807015347053193815976248883692016961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G006082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082E0AtanP6_exact : (q11EdgeS004G006082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G006082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G006082E0AtanP6 = N3.frac (231479518822479270383439257528996001798434914809160556727354301539988299365998916970541807015347053193815976248883692016961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_dc9cb558f668035b
  have hBridge2 : q11EdgeS004G006082E0AtanP5 = N3.frac (934172637616186593990613579266136976684211483964288598716213696914842124867607869157271088472036004449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2d5d8c0dffdbc17a
  have hBridge3 : q11EdgeS004G006082E0AtanDown = N3.frac (15741376783) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15741376783 : Int) * (15741376783 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (247790943024371429089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanDown) = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G006082E0AtanDown ^ 2) = (q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanDown) := pow_two q11EdgeS004G006082E0AtanDown
  have hBridge10 : (q11EdgeS004G006082E0AtanDown ^ 2) = N3.frac (247790943024371429089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (934172637616186593990613579266136976684211483964288598716213696914842124867607869157271088472036004449 : Int) * (247790943024371429089 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (231479518822479270383439257528996001798434914809160556727354301539988299365998916970541807015347053193815976248883692016961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G006082E0AtanP5 * (q11EdgeS004G006082E0AtanDown ^ 2)) = N3.frac (231479518822479270383439257528996001798434914809160556727354301539988299365998916970541807015347053193815976248883692016961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (231479518822479270383439257528996001798434914809160556727354301539988299365998916970541807015347053193815976248883692016961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (231479518822479270383439257528996001798434914809160556727354301539988299365998916970541807015347053193815976248883692016961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G006082E0AtanP5 * (q11EdgeS004G006082E0AtanDown ^ 2)) = q11EdgeS004G006082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G006082E0AtanDown ^ 2) 5 q11EdgeS004G006082E0AtanP5 q11EdgeS004G006082E0AtanP6 q11EdgeS004G006082E0AtanP5_exact hBridge19
def q11EdgeS004G006082E0AtanSeries : QI := ⟨((49115203146264949409511047132404224561402906218783110058992023574351325299688282672753824774217078764356938583622590062421990773417249228447389544736945227 : Rat) / (4095 * 2 ^ 507)), ((49115203147825442614143557736648868464165869034315450163968914173809221721501438085016975552997708025693123793936060702456304687633230822183175790667697077 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS004G006082E0AtanShifted : QI := ⟨((44769744578421457565759398424247280177189569155592971596294489721969249629793754098011343991102559639407089634772726305680258308004661034384131156152403824280168249128027 : Rat) / (390529632568359375 * 2 ^ 507)), ((44769744578570277795105108362898777765150307322260018033389048513050274000170749129298126232945552201768941795560362345991950683466295228507987593865353045437782514764709 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS004G006082E0AtanPositive : QI := ⟨((212258986095041415763721336814939894741612752136324039116466490445940949745664452093719961787516620999210692725900187796167020546333643685367009875712671458995421938938971 : Rat) / (390529632568359375 * 2 ^ 507)), ((212258986095190235993885194613658207573573979304975278578971641838251609755258614980985361454669497735293674710178703812280280363903576127219305318891648553966108733901733 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS004G006082E0AtanValue : QI := ⟨((1426277783653 : Rat) / 1099511627776), ((1426277783655 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7b3f255e16a7b3d0 : q11EdgeS004G006082E0AtanSeries.lo = N3.frac (49115203146264949409511047132404224561402906218783110058992023574351325299688282672753824774217078764356938583622590062421990773417249228447389544736945227) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G006082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_754956d2f9fea0c4 : q11EdgeS004G006082E0AtanSeries.hi = N3.frac (49115203147825442614143557736648868464165869034315450163968914173809221721501438085016975552997708025693123793936060702456304687633230822183175790667697077) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G006082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082E0AtanSeries_exact : atser q11EdgeS004G006082E0AtanRatio = q11EdgeS004G006082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G006082E0AtanRatio q11EdgeS004G006082E0AtanDown q11EdgeS004G006082E0AtanUp q11EdgeS004G006082E0AtanH0 q11EdgeS004G006082E0AtanP6 q11EdgeS004G006082E0AtanSeries
    q11EdgeS004G006082E0AtanDown_exact q11EdgeS004G006082E0AtanUp_exact q11EdgeS004G006082E0AtanH0_exact q11EdgeS004G006082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082E0AtanDown = N3.frac (15741376783) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G006082E0AtanUp = N3.frac (31482753567) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G006082E0AtanH0 = N3.frac (794127464867854123709522335281505104909675848969148583075209281775986603894070916191668384563115612677040311519381202447) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0033ab9e94debd52
  have hBridge7 : q11EdgeS004G006082E0AtanP6 = N3.frac (231479518822479270383439257528996001798434914809160556727354301539988299365998916970541807015347053193815976248883692016961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_dc9cb558f668035b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (15741376783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15741376783 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G006082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (15741376783 : Int) * (794127464867854123709522335281505104909675848969148583075209281775986603894070916191668384563115612677040311519381202447 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (12500659638213487065991884724620226227721150721018769988897446131014620533457145311495067486796943703539182836906274714725828588001 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanH0) = N3.frac (12500659638213487065991884724620226227721150721018769988897446131014620533457145311495067486796943703539182836906274714725828588001) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15741376783 : Int) * (231479518822479270383439257528996001798434914809160556727354301539988299365998916970541807015347053193815976248883692016961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3643806323332186685312650236157695612009709613713502863387329463276752961731588971203231495882250627832600807698657179183112327616463 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanP6) = N3.frac (3643806323332186685312650236157695612009709613713502863387329463276752961731588971203231495882250627832600807698657179183112327616463) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3643806323332186685312650236157695612009709613713502863387329463276752961731588971203231495882250627832600807698657179183112327616463 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3643806323332186685312650236157695612009709613713502863387329463276752961731588971203231495882250627832600807698657179183112327616463 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanP6) / (13 : Rat)) = N3.frac (3643806323332186685312650236157695612009709613713502863387329463276752961731588971203231495882250627832600807698657179183112327616463) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((12500659638213487065991884724620226227721150721018769988897446131014620533457145311495067486796943703539182836906274714725828588001 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3643806323332186685312650236157695612009709613713502863387329463276752961731588971203231495882250627832600807698657179183112327616463 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (49115203146264949409511047132404224561402906218783110058992023574351325299688282672753824774217078764356938583622590062421990773417249228447389544736945227 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanH0) - ((q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanP6) / (13 : Rat))) = N3.frac (49115203146264949409511047132404224561402906218783110058992023574351325299688282672753824774217078764356938583622590062421990773417249228447389544736945227) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((12500659638213487065991884724620226227721150721018769988897446131014620533457145311495067486796943703539182836906274714725828588001 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3643806323332186685312650236157695612009709613713502863387329463276752961731588971203231495882250627832600807698657179183112327616463 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (49115203146264949411806645116103502173149875867562458294558140630990832103622300234618179140107979816214974426028407957956529282267403251332750311135316917 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanH0) + ((q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanP6) / (13 : Rat))) = N3.frac (49115203146264949411806645116103502173149875867562458294558140630990832103622300234618179140107979816214974426028407957956529282267403251332750311135316917) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((31482753567 : Int) * 549755813888 - (15741376783 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G006082E0AtanUp - q11EdgeS004G006082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((49115203146264949411806645116103502173149875867562458294558140630990832103622300234618179140107979816214974426028407957956529282267403251332750311135316917 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (49115203147825442614143557736648868464165869034315450163968914173809221721501438085016975552997708025693123793936060702456304687633230822183175790667697077 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanH0) + ((q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G006082E0AtanUp - q11EdgeS004G006082E0AtanDown)) = N3.frac (49115203147825442614143557736648868464165869034315450163968914173809221721501438085016975552997708025693123793936060702456304687633230822183175790667697077) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G006082E0AtanSeries.lo = N3.frac (49115203146264949409511047132404224561402906218783110058992023574351325299688282672753824774217078764356938583622590062421990773417249228447389544736945227) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7b3f255e16a7b3d0
  have hBridge52 : q11EdgeS004G006082E0AtanSeries.hi = N3.frac (49115203147825442614143557736648868464165869034315450163968914173809221721501438085016975552997708025693123793936060702456304687633230822183175790667697077) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_754956d2f9fea0c4
  have hInt53 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (49115203146264949409511047132404224561402906218783110058992023574351325299688282672753824774217078764356938583622590062421990773417249228447389544736945227 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (49115203146264949409511047132404224561402906218783110058992023574351325299688282672753824774217078764356938583622590062421990773417249228447389544736945227 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanH0) - ((q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanP6) / (13 : Rat))) = q11EdgeS004G006082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (49115203147825442614143557736648868464165869034315450163968914173809221721501438085016975552997708025693123793936060702456304687633230822183175790667697077 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (49115203147825442614143557736648868464165869034315450163968914173809221721501438085016975552997708025693123793936060702456304687633230822183175790667697077 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanH0) + ((q11EdgeS004G006082E0AtanDown * q11EdgeS004G006082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G006082E0AtanUp - q11EdgeS004G006082E0AtanDown)) = q11EdgeS004G006082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_79a7ec00c5e7fd3e : q11EdgeS004G006082E0AtanShifted.lo = N3.frac (44769744578421457565759398424247280177189569155592971596294489721969249629793754098011343991102559639407089634772726305680258308004661034384131156152403824280168249128027) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G006082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ba51cc6542e823d0 : q11EdgeS004G006082E0AtanShifted.hi = N3.frac (44769744578570277795105108362898777765150307322260018033389048513050274000170749129298126232945552201768941795560362345991950683466295228507987593865353045437782514764709) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G006082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082E0AtanShifted_exact : atanS q11EdgeS004G006082E0AtanReduced = q11EdgeS004G006082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G006082E0AtanReduced q11EdgeS004G006082E0AtanRatio q11EdgeS004G006082E0AtanIndex q11EdgeS004G006082E0AtanSeries q11EdgeS004G006082E0AtanShifted
    q11EdgeS004G006082E0AtanIndex_exact q11EdgeS004G006082E0AtanRatio_exact q11EdgeS004G006082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G006082E0AtanSeries.lo = N3.frac (49115203146264949409511047132404224561402906218783110058992023574351325299688282672753824774217078764356938583622590062421990773417249228447389544736945227) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7b3f255e16a7b3d0
  have hBridge9 : q11EdgeS004G006082E0AtanSeries.hi = N3.frac (49115203147825442614143557736648868464165869034315450163968914173809221721501438085016975552997708025693123793936060702456304687633230822183175790667697077) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_754956d2f9fea0c4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (49115203146264949409511047132404224561402906218783110058992023574351325299688282672753824774217078764356938583622590062421990773417249228447389544736945227 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (44769744578421457565759398424247280177189569155592971596294489721969249629793754098011343991102559639407089634772726305680258308004661034384131156152403824280168249128027 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G006082E0AtanSeries.lo) = N3.frac (44769744578421457565759398424247280177189569155592971596294489721969249629793754098011343991102559639407089634772726305680258308004661034384131156152403824280168249128027) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (49115203147825442614143557736648868464165869034315450163968914173809221721501438085016975552997708025693123793936060702456304687633230822183175790667697077 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (44769744578570277795105108362898777765150307322260018033389048513050274000170749129298126232945552201768941795560362345991950683466295228507987593865353045437782514764709 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G006082E0AtanSeries.hi) = N3.frac (44769744578570277795105108362898777765150307322260018033389048513050274000170749129298126232945552201768941795560362345991950683466295228507987593865353045437782514764709) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G006082E0AtanShifted.lo = N3.frac (44769744578421457565759398424247280177189569155592971596294489721969249629793754098011343991102559639407089634772726305680258308004661034384131156152403824280168249128027) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_79a7ec00c5e7fd3e
  have hBridge21 : q11EdgeS004G006082E0AtanShifted.hi = N3.frac (44769744578570277795105108362898777765150307322260018033389048513050274000170749129298126232945552201768941795560362345991950683466295228507987593865353045437782514764709) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba51cc6542e823d0
  have hInt22 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (44769744578421457565759398424247280177189569155592971596294489721969249629793754098011343991102559639407089634772726305680258308004661034384131156152403824280168249128027 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (44769744578421457565759398424247280177189569155592971596294489721969249629793754098011343991102559639407089634772726305680258308004661034384131156152403824280168249128027 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G006082E0AtanSeries.lo) = q11EdgeS004G006082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (44769744578570277795105108362898777765150307322260018033389048513050274000170749129298126232945552201768941795560362345991950683466295228507987593865353045437782514764709 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (44769744578570277795105108362898777765150307322260018033389048513050274000170749129298126232945552201768941795560362345991950683466295228507987593865353045437782514764709 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G006082E0AtanSeries.hi) = q11EdgeS004G006082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G006082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4821b1a224b2adad : q11EdgeS004G006082E0AtanPositive.lo = N3.frac (212258986095041415763721336814939894741612752136324039116466490445940949745664452093719961787516620999210692725900187796167020546333643685367009875712671458995421938938971) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G006082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_945bc6d14f17ab27 : q11EdgeS004G006082E0AtanPositive.hi = N3.frac (212258986095190235993885194613658207573573979304975278578971641838251609755258614980985361454669497735293674710178703812280280363903576127219305318891648553966108733901733) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G006082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G006082E0AtanPositive_exact : atanP q11EdgeS004G006082E0AtanMagnitude = q11EdgeS004G006082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G006082E0AtanMagnitude q11EdgeS004G006082E0AtanReduced q11EdgeS004G006082E0AtanShifted q11EdgeS004G006082E0AtanPositive
    q11EdgeS004G006082E0AtanReduced_exact q11EdgeS004G006082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082E0AtanMagnitude = N3.frac (2991846231376852944161) (839638707675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt7 : (1 : Int) * 839638707675000000000 < (2991846231376852944161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2152207523701852944160 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G006082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G006082E0AtanShifted.lo = N3.frac (44769744578421457565759398424247280177189569155592971596294489721969249629793754098011343991102559639407089634772726305680258308004661034384131156152403824280168249128027) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_79a7ec00c5e7fd3e
  have hBridge24 : q11EdgeS004G006082E0AtanShifted.hi = N3.frac (44769744578570277795105108362898777765150307322260018033389048513050274000170749129298126232945552201768941795560362345991950683466295228507987593865353045437782514764709) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba51cc6542e823d0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) - (44769744578570277795105108362898777765150307322260018033389048513050274000170749129298126232945552201768941795560362345991950683466295228507987593865353045437782514764709 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (212258986095041415763721336814939894741612752136324039116466490445940949745664452093719961787516620999210692725900187796167020546333643685367009875712671458995421938938971 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082E0AtanShifted.hi) = N3.frac (212258986095041415763721336814939894741612752136324039116466490445940949745664452093719961787516620999210692725900187796167020546333643685367009875712671458995421938938971) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) - (44769744578421457565759398424247280177189569155592971596294489721969249629793754098011343991102559639407089634772726305680258308004661034384131156152403824280168249128027 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (212258986095190235993885194613658207573573979304975278578971641838251609755258614980985361454669497735293674710178703812280280363903576127219305318891648553966108733901733 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082E0AtanShifted.lo) = N3.frac (212258986095190235993885194613658207573573979304975278578971641838251609755258614980985361454669497735293674710178703812280280363903576127219305318891648553966108733901733) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G006082E0AtanPositive.lo = N3.frac (212258986095041415763721336814939894741612752136324039116466490445940949745664452093719961787516620999210692725900187796167020546333643685367009875712671458995421938938971) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4821b1a224b2adad
  have hBridge46 : q11EdgeS004G006082E0AtanPositive.hi = N3.frac (212258986095190235993885194613658207573573979304975278578971641838251609755258614980985361454669497735293674710178703812280280363903576127219305318891648553966108733901733) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_945bc6d14f17ab27
  have hInt47 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (212258986095041415763721336814939894741612752136324039116466490445940949745664452093719961787516620999210692725900187796167020546333643685367009875712671458995421938938971 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (212258986095041415763721336814939894741612752136324039116466490445940949745664452093719961787516620999210692725900187796167020546333643685367009875712671458995421938938971 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G006082E0AtanShifted.hi) = q11EdgeS004G006082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (212258986095190235993885194613658207573573979304975278578971641838251609755258614980985361454669497735293674710178703812280280363903576127219305318891648553966108733901733 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (212258986095190235993885194613658207573573979304975278578971641838251609755258614980985361454669497735293674710178703812280280363903576127219305318891648553966108733901733 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G006082E0AtanShifted.lo) = q11EdgeS004G006082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G006082E0AtanValue_exact : atanI q11EdgeS004G006082E0AtanArgument = q11EdgeS004G006082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G006082E0AtanArgument q11EdgeS004G006082E0AtanMagnitude q11EdgeS004G006082E0AtanPositive q11EdgeS004G006082E0AtanValue
    q11EdgeS004G006082E0AtanMagnitude_exact q11EdgeS004G006082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082E0AtanArgument = N3.frac (2991846231376852944161) (839638707675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (839638707675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839638707674999999999 rfl
  have hInt7 : (0 : Int) * 839638707675000000000 ≤ (2991846231376852944161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2991846231376852944161 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G006082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G006082E0AtanPositive.lo = N3.frac (212258986095041415763721336814939894741612752136324039116466490445940949745664452093719961787516620999210692725900187796167020546333643685367009875712671458995421938938971) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4821b1a224b2adad
  have hBridge10 : q11EdgeS004G006082E0AtanPositive.hi = N3.frac (212258986095190235993885194613658207573573979304975278578971641838251609755258614980985361454669497735293674710178703812280280363903576127219305318891648553966108733901733) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_945bc6d14f17ab27
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1426277783653 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) ≤ (212258986095041415763721336814939894741612752136324039116466490445940949745664452093719961787516620999210692725900187796167020546333643685367009875712671458995421938938971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 133930747054461449013969418480594906623913305264748241003212440793561718442352423366641122517835679513476004743385547770983747765255591346661217835505213814730082532458496 rfl
  have hInt13 : (212258986095041415763721336814939894741612752136324039116466490445940949745664452093719961787516620999210692725900187796167020546333643685367009875712671458995421938938971 : Int) * 1099511627776 < ((1426277783653 : Int)+1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 29698824958901599786128381916243698458205214981178886840221130402161766619624411377584842180340315646837483678274101774704053327949983415953288029710786185269917467541503 rfl
  have hBridge14 : (rdn q11EdgeS004G006082E0AtanPositive.lo) = N3.frac (1426277783653) 1099511627776 := root129_rdn_cert (1426277783653 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1426277783655 : Int)-1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) < (212258986095190235993885194613658207573573979304975278578971641838251609755258614980985361454669497735293674710178703812280280363903576127219305318891648553966108733901733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 133930748554560663686435926453833544264034764877827439304585426623624046705643157976883257351341160099316102144102845019225170527417847875831133764128794748904886457335807 rfl
  have hInt17 : (212258986095190235993885194613658207573573979304975278578971641838251609755258614980985361454669497735293674710178703812280280363903576127219305318891648553966108733901733 : Int) * 1099511627776 ≤ (1426277783655 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 29698823458802385113661873943005060818083755368099688538848144572099438356333676767342707346834835060997386277556804526462630565787726886783372101087205251095113542664192 rfl
  have hBridge18 : (rup q11EdgeS004G006082E0AtanPositive.hi) = N3.frac (1426277783655) 1099511627776 := root129_rup_cert (1426277783655 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G006082E0AtanValue.lo = N3.frac (1426277783653) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G006082E0AtanValue.hi = N3.frac (1426277783655) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1426277783653 : Int) * 1099511627776 = (1426277783653 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G006082E0AtanPositive.lo) = q11EdgeS004G006082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1426277783655 : Int) * 1099511627776 = (1426277783655 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G006082E0AtanPositive.hi) = q11EdgeS004G006082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G006082E0 : EV := ⟨⟨((465644545313 : Rat) / 1099511627776), ((116411136335 : Rat) / 274877906944)⟩, ⟨((910523629349 : Rat) / 1099511627776), ((56907726835 : Rat) / 68719476736)⟩, ⟨((1426277783653 : Rat) / 1099511627776), ((1426277783655 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G006082E0AtU_exact : edge q11EdgeS004G006082E0U q11EdgeS004G006082Y = q11EdgeS004G006082E0 := by
  refine q11Edge082_exact q11EdgeS004G006082E0U q11EdgeS004G006082Y q11EdgeS004G006082E0LogArgument q11EdgeS004G006082E0AtanArgument q11EdgeS004G006082E0LogValue q11EdgeS004G006082E0AtanValue q11EdgeS004G006082E0
    q11EdgeS004G006082E0LogArgument_exact q11EdgeS004G006082E0AtanArgument_exact q11EdgeS004G006082E0LogValue_exact q11EdgeS004G006082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G006082E0U = N3.frac (2991846231376852944161) (1357548392963695445000) := rfl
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
  have hInt18 : (0 : Int) * 1357548392963695445000 ≤ (2991846231376852944161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2991846231376852944161 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G006082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (271509678592739089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271509678592739088 rfl
  have hInt22 : (0 : Int) * 271509678592739089 ≤ (167927741535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167927741535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G006082E0LogValue.lo = N3.frac (910523629349) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G006082E0LogValue.hi = N3.frac (56907726835) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (910523629349 : Int) * (1099511627776 : Int) = (910523629349 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082E0LogValue.lo) = N3.frac (910523629349) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (56907726835 : Int) * (68719476736 : Int) = (56907726835 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082E0LogValue.hi) = N3.frac (56907726835) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G006082E0AtanValue.lo = N3.frac (1426277783653) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G006082E0AtanValue.hi = N3.frac (1426277783655) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((910523629349 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-188987998427 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082E0LogValue.lo) - (1 : Rat)) = N3.frac (-188987998427) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1492640243332205683604266680320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2991846231376852944161 : Int) * (-188987998427 : Int) * (1492640243332205683604266680320000 : Int) = (-565423030869274562255309386834747 : Int) * 1357548392963695445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082E0LogValue.lo) - (1 : Rat))) = N3.frac (-565423030869274562255309386834747) (1492640243332205683604266680320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (167927741535000000 : Int) * (1426277783653 : Int) * (4664500760413142761263333376 : Int) = (3742368859537400501989921875 : Int) * 271509678592739089 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G006082Y * q11EdgeS004G006082E0AtanValue.lo) = N3.frac (3742368859537400501989921875) (4664500760413142761263333376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1492640243332205683604266680320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1492640243332205683604266680320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-565423030869274562255309386834747 : Int) * 4664500760413142761263333376 + (3742368859537400501989921875 : Int) * 1492640243332205683604266680320000) * (1492640243332205683604266680320000 : Int) = (632135004182693598381465613165253 : Int) * 1492640243332205683604266680320000 * 4664500760413142761263333376 := rfl
  have hBridge57 : ((q11EdgeS004G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082E0AtanValue.lo)) = N3.frac (632135004182693598381465613165253) (1492640243332205683604266680320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((56907726835 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-11811749901 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082E0LogValue.hi) - (1 : Rat)) = N3.frac (-11811749901) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1357548392963695445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (93290015208262855225266667520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2991846231376852944161 : Int) * (-11811749901 : Int) * (93290015208262855225266667520000 : Int) = (-35338939427272765856885250278061 : Int) * 1357548392963695445000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS004G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082E0LogValue.hi) - (1 : Rat))) = N3.frac (-35338939427272765856885250278061) (93290015208262855225266667520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (271509678592739089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (167927741535000000 : Int) * (1426277783655 : Int) * (4664500760413142761263333376 : Int) = (3742368859542648243912890625 : Int) * 271509678592739089 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G006082Y * q11EdgeS004G006082E0AtanValue.hi) = N3.frac (3742368859542648243912890625) (4664500760413142761263333376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (93290015208262855225266667520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4664500760413142761263333376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (93290015208262855225266667520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-35338939427272765856885250278061 : Int) * 4664500760413142761263333376 + (3742368859542648243912890625 : Int) * 93290015208262855225266667520000) * (93290015208262855225266667520000 : Int) = (39508437763580199021372562221939 : Int) * 93290015208262855225266667520000 * 4664500760413142761263333376 := rfl
  have hBridge77 : ((q11EdgeS004G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082E0AtanValue.hi)) = N3.frac (39508437763580199021372562221939) (93290015208262855225266667520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1492640243332205683604266680320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (465644545313 : Int) * 1492640243332205683604266680320000 ≤ (632135004182693598381465613165253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 791411293356957935494936372707328 rfl
  have hInt80 : (632135004182693598381465613165253 : Int) * 1099511627776 < ((465644545313 : Int)+1) * 1492640243332205683604266680320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 701228949975247748109330307612671 rfl
  have hBridge81 : (rdn ((q11EdgeS004G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082E0AtanValue.lo))) = N3.frac (465644545313) 1099511627776 := root129_rdn_cert (465644545313 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (93290015208262855225266667520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((465644545340 : Int)-1) * 93290015208262855225266667520000 < (39508437763580199021372562221939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 901058140110280005914579697663 rfl
  have hInt84 : (39508437763580199021372562221939 : Int) * 1099511627776 ≤ (465644545340 : Int) * 93290015208262855225266667520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92388957068152575219352087822336 rfl
  have hBridge85 : (rup ((q11EdgeS004G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082E0AtanValue.hi))) = N3.frac (465644545340) 1099511627776 := root129_rup_cert (465644545340 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G006082E0.g.lo = N3.frac (465644545313) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (465644545313 : Int) * 1099511627776 = (465644545313 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082E0AtanValue.lo))) = q11EdgeS004G006082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G006082E0.g.hi = N3.frac (116411136335) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (465644545340 : Int) * 274877906944 = (116411136335 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G006082Y * q11EdgeS004G006082E0AtanValue.hi))) = q11EdgeS004G006082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G006082E0.l.lo = N3.frac (910523629349) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (910523629349 : Int) * 1099511627776 = (910523629349 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082E0LogValue.lo) = q11EdgeS004G006082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G006082E0.l.hi = N3.frac (56907726835) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (56907726835 : Int) * 68719476736 = (56907726835 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G006082E0LogValue.hi) = q11EdgeS004G006082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G006082E0.a.lo = N3.frac (1426277783653) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1426277783653 : Int) * 1099511627776 = (1426277783653 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G006082E0AtanValue.lo = q11EdgeS004G006082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G006082E0.a.hi = N3.frac (1426277783655) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1426277783655 : Int) * 1099511627776 = (1426277783655 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G006082E0AtanValue.hi = q11EdgeS004G006082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G006082E0_exact : edge (q11EdgeS004G006082X) q11EdgeS004G006082Y = q11EdgeS004G006082E0 := by
  rw [q11EdgeS004G006082E0U_exact]
  exact q11EdgeS004G006082E0AtU_exact

end Li2Lean.P0.Q11Data
end
