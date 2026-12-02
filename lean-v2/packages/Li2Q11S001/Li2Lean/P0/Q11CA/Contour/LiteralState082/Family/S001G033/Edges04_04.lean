/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G033.Coordinates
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
def q11EdgeS001G033082P04U : Rat := ((8267665440396638434579 : Rat) / 5015923749837104605000)
def q11EdgeS001G033082P04LogArgument : Rat := ((68771820516932742651048820547305279662907241 : Rat) / 25159491064179920738934272409712206025000000)
def q11EdgeS001G033082P04AtanArgument : Rat := ((201650376595039961819 : Rat) / 15760112050000000000)
theorem q11EdgeS001G033082P04U_exact : q11EdgeS001G033082X - pinnedEdge 4 = q11EdgeS001G033082P04U := by
  have hBridge1 : q11EdgeS001G033082X = N3.frac (12029608252774466888329) (5015923749837104605000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029608252774466888329 : Int) * 32 - (24 : Int) * 5015923749837104605000) * (5015923749837104605000 : Int) = (8267665440396638434579 : Int) * 5015923749837104605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G033082X - pinnedEdge 4) = N3.frac (8267665440396638434579) (5015923749837104605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G033082P04U = N3.frac (8267665440396638434579) (5015923749837104605000) := rfl
  have hInt9 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8267665440396638434579 : Int) * 5015923749837104605000 = (8267665440396638434579 : Int) * 5015923749837104605000 := rfl
  have hBridge12 : (q11EdgeS001G033082X - pinnedEdge 4) = q11EdgeS001G033082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G033082P04LogArgument_exact : q11EdgeS001G033082P04U ^ 2 + q11EdgeS001G033082Y ^ 2 = q11EdgeS001G033082P04LogArgument := by
  have hBridge1 : q11EdgeS001G033082P04U = N3.frac (8267665440396638434579) (5015923749837104605000) := rfl
  have hInt2 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8267665440396638434579 : Int) * (8267665440396638434579 : Int) * (25159491064179920738934272409712206025000000 : Int) = (68354291834328941355646320547305279662907241 : Int) * 5015923749837104605000 * 5015923749837104605000 := rfl
  have hBridge6 : (q11EdgeS001G033082P04U * q11EdgeS001G033082P04U) = N3.frac (68354291834328941355646320547305279662907241) (25159491064179920738934272409712206025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P04U ^ 2) = (q11EdgeS001G033082P04U * q11EdgeS001G033082P04U) := pow_two q11EdgeS001G033082P04U
  have hBridge8 : (q11EdgeS001G033082P04U ^ 2) = N3.frac (68354291834328941355646320547305279662907241) (25159491064179920738934272409712206025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082Y = N3.frac (129232918810000000) (1003184749967420921) := rfl
  have hInt10 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006379642567196829557370896388488241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (129232918810000000 : Int) * (129232918810000000 : Int) * (1006379642567196829557370896388488241 : Int) = (16701147304152051816100000000000000 : Int) * 1003184749967420921 * 1003184749967420921 := rfl
  have hBridge14 : (q11EdgeS001G033082Y * q11EdgeS001G033082Y) = N3.frac (16701147304152051816100000000000000) (1006379642567196829557370896388488241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G033082Y ^ 2) = (q11EdgeS001G033082Y * q11EdgeS001G033082Y) := pow_two q11EdgeS001G033082Y
  have hBridge16 : (q11EdgeS001G033082Y ^ 2) = N3.frac (16701147304152051816100000000000000) (1006379642567196829557370896388488241) := hBridge15.trans hBridge14
  have hInt17 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006379642567196829557370896388488241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((68354291834328941355646320547305279662907241 : Int) * 1006379642567196829557370896388488241 + (16701147304152051816100000000000000 : Int) * 25159491064179920738934272409712206025000000) * (25159491064179920738934272409712206025000000 : Int) = (68771820516932742651048820547305279662907241 : Int) * 25159491064179920738934272409712206025000000 * 1006379642567196829557370896388488241 := rfl
  have hBridge21 : ((q11EdgeS001G033082P04U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = N3.frac (68771820516932742651048820547305279662907241) (25159491064179920738934272409712206025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G033082P04LogArgument = N3.frac (68771820516932742651048820547305279662907241) (25159491064179920738934272409712206025000000) := rfl
  have hInt23 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68771820516932742651048820547305279662907241 : Int) * 25159491064179920738934272409712206025000000 = (68771820516932742651048820547305279662907241 : Int) * 25159491064179920738934272409712206025000000 := rfl
  have hBridge26 : ((q11EdgeS001G033082P04U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = q11EdgeS001G033082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G033082P04AtanArgument_exact : q11EdgeS001G033082P04U / q11EdgeS001G033082Y = q11EdgeS001G033082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G033082P04U = N3.frac (8267665440396638434579) (5015923749837104605000) := rfl
  have hBridge2 : q11EdgeS001G033082Y = N3.frac (129232918810000000) (1003184749967420921) := rfl
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15760112050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (129232918810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8267665440396638434579 : Int) * 1003184749967420921 * (15760112050000000000 : Int) = (201650376595039961819 : Int) * 5015923749837104605000 * (129232918810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G033082P04U / q11EdgeS001G033082Y) = N3.frac (201650376595039961819) (15760112050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G033082P04AtanArgument = N3.frac (201650376595039961819) (15760112050000000000) := rfl
  have hInt10 : (15760112050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15760112050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201650376595039961819 : Int) * 15760112050000000000 = (201650376595039961819 : Int) * 15760112050000000000 := rfl
  have hBridge13 : (q11EdgeS001G033082P04U / q11EdgeS001G033082Y) = q11EdgeS001G033082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G033082P04LogK : Int := 2
def q11EdgeS001G033082P04LogDown : Rat := ((751360750191 : Rat) / 1099511627776)
def q11EdgeS001G033082P04LogUp : Rat := ((46960046887 : Rat) / 68719476736)
def q11EdgeS001G033082P04LogY : Rat := ((-348150877585 : Rat) / 1850872377967)
theorem q11EdgeS001G033082P04LogK_exact : logRed q11EdgeS001G033082P04LogArgument = q11EdgeS001G033082P04LogK := by
  have hBridge1 : q11EdgeS001G033082P04LogArgument = N3.frac (68771820516932742651048820547305279662907241) (25159491064179920738934272409712206025000000) := rfl
  have hInt2 : (25159491064179920738934272409712206025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2489553393769096139872521814014034946446361 : Int) * 68771820516932742651048820547305279662907241 + (-6805031100464739467800983313875106685255877 : Int) * 25159491064179920738934272409712206025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G033082P04LogArgument.num = (68771820516932742651048820547305279662907241 : Int) ∧ q11EdgeS001G033082P04LogArgument.den = (25159491064179920738934272409712206025000000 : Nat) := N3.canonical hInt2 (2489553393769096139872521814014034946446361) (-6805031100464739467800983313875106685255877) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68771820516932742651048820547305279662907241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68771820516932742651048820547305279662907241 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68771820516932742651048820547305279662907241 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25159491064179920738934272409712206025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25159491064179920738934272409712206025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25159491064179920738934272409712206025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50318982128359841477868544819424412050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68771820516932742651048820547305279662907241 : Int) * 1 * (50318982128359841477868544819424412050000000 : Int) = (68771820516932742651048820547305279662907241 : Int) * 25159491064179920738934272409712206025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G033082P04LogArgument / pow2z (1 : Int)) = N3.frac (68771820516932742651048820547305279662907241) (50318982128359841477868544819424412050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (50318982128359841477868544819424412050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50318982128359841477868544819424412049999999 rfl
  have hInt41 : (4 : Int) * 50318982128359841477868544819424412050000000 < (68771820516932742651048820547305279662907241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5039533037358862041672282364218190788721722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G033082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G033082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G033082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68771820516932742651048820547305279662907241 : Int) - (Nat.log2 25159491064179920738934272409712206025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G033082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G033082P04LogDown_exact : rdn (q11EdgeS001G033082P04LogArgument / pow2z q11EdgeS001G033082P04LogK) = q11EdgeS001G033082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G033082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G033082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P04LogArgument = N3.frac (68771820516932742651048820547305279662907241) (25159491064179920738934272409712206025000000) := rfl
  have hInt10 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100637964256719682955737089638848824100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68771820516932742651048820547305279662907241 : Int) * 1 * (100637964256719682955737089638848824100000000 : Int) = (68771820516932742651048820547305279662907241 : Int) * 25159491064179920738934272409712206025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P04LogArgument / pow2z q11EdgeS001G033082P04LogK) = N3.frac (68771820516932742651048820547305279662907241) (100637964256719682955737089638848824100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100637964256719682955737089638848824100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (751360750191 : Int) * 100637964256719682955737089638848824100000000 ≤ (68771820516932742651048820547305279662907241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67688944548494315204077519147848717307126016 rfl
  have hInt18 : (68771820516932742651048820547305279662907241 : Int) * 1099511627776 < ((751360750191 : Int)+1) * 100637964256719682955737089638848824100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32949019708225367751659570491000106792873983 rfl
  have hBridge19 : (rdn (q11EdgeS001G033082P04LogArgument / pow2z q11EdgeS001G033082P04LogK)) = N3.frac (751360750191) 1099511627776 := root129_rdn_cert (751360750191 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082P04LogDown = N3.frac (751360750191) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751360750191 : Int) * 1099511627776 = (751360750191 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G033082P04LogArgument / pow2z q11EdgeS001G033082P04LogK)) = q11EdgeS001G033082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082P04LogUp_exact : rup (q11EdgeS001G033082P04LogArgument / pow2z q11EdgeS001G033082P04LogK) = q11EdgeS001G033082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G033082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G033082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P04LogArgument = N3.frac (68771820516932742651048820547305279662907241) (25159491064179920738934272409712206025000000) := rfl
  have hInt10 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100637964256719682955737089638848824100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68771820516932742651048820547305279662907241 : Int) * 1 * (100637964256719682955737089638848824100000000 : Int) = (68771820516932742651048820547305279662907241 : Int) * 25159491064179920738934272409712206025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P04LogArgument / pow2z q11EdgeS001G033082P04LogK) = N3.frac (68771820516932742651048820547305279662907241) (100637964256719682955737089638848824100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100637964256719682955737089638848824100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((751360750192 : Int)-1) * 100637964256719682955737089638848824100000000 < (68771820516932742651048820547305279662907241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67688944548494315204077519147848717307126015 rfl
  have hInt18 : (68771820516932742651048820547305279662907241 : Int) * 1099511627776 ≤ (751360750192 : Int) * 100637964256719682955737089638848824100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32949019708225367751659570491000106792873984 rfl
  have hBridge19 : (rup (q11EdgeS001G033082P04LogArgument / pow2z q11EdgeS001G033082P04LogK)) = N3.frac (751360750192) 1099511627776 := root129_rup_cert (751360750192 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082P04LogUp = N3.frac (46960046887) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751360750192 : Int) * 68719476736 = (46960046887 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G033082P04LogArgument / pow2z q11EdgeS001G033082P04LogK)) = q11EdgeS001G033082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082P04LogY_exact : logCoordinate q11EdgeS001G033082P04LogDown = q11EdgeS001G033082P04LogY := by
  have hBridge1 : q11EdgeS001G033082P04LogDown = N3.frac (751360750191) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751360750191 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-348150877585 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G033082P04LogDown - (1 : Rat)) = N3.frac (-348150877585) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((751360750191 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1850872377967 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G033082P04LogDown + (1 : Rat)) = N3.frac (1850872377967) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-348150877585 : Int) * 1099511627776 * (1850872377967 : Int) = (-348150877585 : Int) * 1099511627776 * (1850872377967 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G033082P04LogDown - (1 : Rat)) / (q11EdgeS001G033082P04LogDown + (1 : Rat))) = N3.frac (-348150877585) (1850872377967) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G033082P04LogDown = ((q11EdgeS001G033082P04LogDown - (1 : Rat)) / (q11EdgeS001G033082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G033082P04LogDown = N3.frac (-348150877585) (1850872377967) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G033082P04LogY = N3.frac (-348150877585) (1850872377967) := rfl
  have hInt23 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-348150877585 : Int) * 1850872377967 = (-348150877585 : Int) * 1850872377967 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G033082P04LogDown = q11EdgeS001G033082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G033082P04LogH0 : Rat := ((47271815355286194958711355715749604535622401241019520846942329337788827840286310882958744143546708891900135284825289733027876 : Rat) / 46708931878053918571398469645769569141558863982446118569734061686456159573412006856144195868173340334036999788169455869520451)
def q11EdgeS001G033082P04LogH1 : Rat := ((4643906981889721963307795538803592018054218557564284247516726918039228979419144954454850540142823873 : Rat) / 13634743987008123613605837223379539753542365392311086134588244891012870166419573242271984050234853859)
def q11EdgeS001G033082P04LogH2 : Rat := ((4083537201955340634995830315077569564203124205163736056150766127413593457056 : Rat) / 19900502550198733279092668550938229227955144626889629004676602448209551264655)
def q11EdgeS001G033082P04LogH3 : Rat := ((1194724224959010527453170065689961837705437154402479 : Rat) / 8132782001318884955225804579877659009736246858251253)
def q11EdgeS001G033082P04LogH4 : Rat := ((38773895456802241276474004 : Rat) / 339147127392600513398255811)
def q11EdgeS001G033082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082P04LogP1 : Rat := ((121209033563205655432225 : Rat) / 3425728559521217307053089)
def q11EdgeS001G033082P04LogP2 : Rat := ((14691629817326315067342988887692153651568450625 : Rat) / 11735616163519314509705345714109176060225464441921)
def q11EdgeS001G033082P04LogP3 : Rat := ((1780758251626498295400860886440055241926735041239487748637457946390625 : Rat) / 40203035454946935917358926365531776218091201266443694958942631208504143969)
def q11EdgeS001G033082P04LogP4 : Rat := ((215843986689351653835331718539810477181509638602936579282214107795745948902337099863062890625 : Rat) / 137724686737455794076826638619995351045882478710212991258467120111241112792116901437090747982170241)
def q11EdgeS001G033082P04LogP5 : Rat := ((26162241027045739352812045708904881203905204197985687133083190708133217391718387421579875514330414233958842275390625 : Rat) / 471807392707615339105035046926965344864230949317637561310445067539961207812242493496406018870437781151888886749186422924449)
def q11EdgeS001G033082P04LogP6 : Rat := ((3171099950735863018937536866202789126848125032179417051834761341174966728589932579872085893802502078946871563239193652541552936465087890625 : Rat) / 1616284059791720382633390549065283117142318648987878955415194827048930612921554933615003257356657528796089137470260153905548799545262930245479072961)
theorem q11EdgeS001G033082P04LogH6_exact : hsum (q11EdgeS001G033082P04LogY ^ 2) 6 0 = q11EdgeS001G033082P04LogH6 := by
  have hBridge1 : q11EdgeS001G033082P04LogY = N3.frac (-348150877585) (1850872377967) := rfl
  have hInt2 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348150877585 : Int) * (-348150877585 : Int) * (3425728559521217307053089 : Int) = (121209033563205655432225 : Int) * 1850872377967 * 1850872377967 := rfl
  have hBridge6 : (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogY) = N3.frac (121209033563205655432225) (3425728559521217307053089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P04LogY ^ 2) = (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogY) := pow_two q11EdgeS001G033082P04LogY
  have hBridge8 : (q11EdgeS001G033082P04LogY ^ 2) = N3.frac (121209033563205655432225) (3425728559521217307053089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G033082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G033082P04LogH5_exact : hsum (q11EdgeS001G033082P04LogY ^ 2) 5 1 = q11EdgeS001G033082P04LogH5 := by
  have hBridge1 : q11EdgeS001G033082P04LogY = N3.frac (-348150877585) (1850872377967) := rfl
  have hInt2 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348150877585 : Int) * (-348150877585 : Int) * (3425728559521217307053089 : Int) = (121209033563205655432225 : Int) * 1850872377967 * 1850872377967 := rfl
  have hBridge6 : (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogY) = N3.frac (121209033563205655432225) (3425728559521217307053089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P04LogY ^ 2) = (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogY) := pow_two q11EdgeS001G033082P04LogY
  have hBridge8 : (q11EdgeS001G033082P04LogY ^ 2) = N3.frac (121209033563205655432225) (3425728559521217307053089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121209033563205655432225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3425728559521217307053089 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G033082P04LogY ^ 2) * q11EdgeS001G033082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082P04LogY ^ 2) * q11EdgeS001G033082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082P04LogY ^ 2) * q11EdgeS001G033082P04LogH6)) = q11EdgeS001G033082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P04LogY ^ 2) 5 0 q11EdgeS001G033082P04LogH6 q11EdgeS001G033082P04LogH5 q11EdgeS001G033082P04LogH6_exact hBridge32
theorem q11EdgeS001G033082P04LogH4_exact : hsum (q11EdgeS001G033082P04LogY ^ 2) 4 2 = q11EdgeS001G033082P04LogH4 := by
  have hBridge1 : q11EdgeS001G033082P04LogY = N3.frac (-348150877585) (1850872377967) := rfl
  have hInt2 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348150877585 : Int) * (-348150877585 : Int) * (3425728559521217307053089 : Int) = (121209033563205655432225 : Int) * 1850872377967 * 1850872377967 := rfl
  have hBridge6 : (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogY) = N3.frac (121209033563205655432225) (3425728559521217307053089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P04LogY ^ 2) = (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogY) := pow_two q11EdgeS001G033082P04LogY
  have hBridge8 : (q11EdgeS001G033082P04LogY ^ 2) = N3.frac (121209033563205655432225) (3425728559521217307053089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P04LogH4 = N3.frac (38773895456802241276474004) (339147127392600513398255811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37683014154733390377583979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121209033563205655432225 : Int) * (1 : Int) * (37683014154733390377583979 : Int) = (121209033563205655432225 : Int) * 3425728559521217307053089 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G033082P04LogY ^ 2) * q11EdgeS001G033082P04LogH5) = N3.frac (121209033563205655432225) (37683014154733390377583979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37683014154733390377583979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (339147127392600513398255811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37683014154733390377583979 + (121209033563205655432225 : Int) * 9) * (339147127392600513398255811 : Int) = (38773895456802241276474004 : Int) * 9 * 37683014154733390377583979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082P04LogY ^ 2) * q11EdgeS001G033082P04LogH5)) = N3.frac (38773895456802241276474004) (339147127392600513398255811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (339147127392600513398255811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (339147127392600513398255811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38773895456802241276474004 : Int) * 339147127392600513398255811 = (38773895456802241276474004 : Int) * 339147127392600513398255811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082P04LogY ^ 2) * q11EdgeS001G033082P04LogH5)) = q11EdgeS001G033082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P04LogY ^ 2) 4 1 q11EdgeS001G033082P04LogH5 q11EdgeS001G033082P04LogH4 q11EdgeS001G033082P04LogH5_exact hBridge32
theorem q11EdgeS001G033082P04LogH3_exact : hsum (q11EdgeS001G033082P04LogY ^ 2) 3 3 = q11EdgeS001G033082P04LogH3 := by
  have hBridge1 : q11EdgeS001G033082P04LogY = N3.frac (-348150877585) (1850872377967) := rfl
  have hInt2 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348150877585 : Int) * (-348150877585 : Int) * (3425728559521217307053089 : Int) = (121209033563205655432225 : Int) * 1850872377967 * 1850872377967 := rfl
  have hBridge6 : (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogY) = N3.frac (121209033563205655432225) (3425728559521217307053089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P04LogY ^ 2) = (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogY) := pow_two q11EdgeS001G033082P04LogY
  have hBridge8 : (q11EdgeS001G033082P04LogY ^ 2) = N3.frac (121209033563205655432225) (3425728559521217307053089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P04LogH3 = N3.frac (1194724224959010527453170065689961837705437154402479) (8132782001318884955225804579877659009736246858251253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P04LogH4 = N3.frac (38773895456802241276474004) (339147127392600513398255811) := rfl
  have hInt19 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (339147127392600513398255811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1161826000188412136460829225696808429962320979750179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121209033563205655432225 : Int) * (38773895456802241276474004 : Int) * (1161826000188412136460829225696808429962320979750179 : Int) = (4699746395799770141762977141879058249016596378900 : Int) * 3425728559521217307053089 * 339147127392600513398255811 := rfl
  have hBridge23 : ((q11EdgeS001G033082P04LogY ^ 2) * q11EdgeS001G033082P04LogH4) = N3.frac (4699746395799770141762977141879058249016596378900) (1161826000188412136460829225696808429962320979750179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1161826000188412136460829225696808429962320979750179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8132782001318884955225804579877659009736246858251253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1161826000188412136460829225696808429962320979750179 + (4699746395799770141762977141879058249016596378900 : Int) * 7) * (8132782001318884955225804579877659009736246858251253 : Int) = (1194724224959010527453170065689961837705437154402479 : Int) * 7 * 1161826000188412136460829225696808429962320979750179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082P04LogY ^ 2) * q11EdgeS001G033082P04LogH4)) = N3.frac (1194724224959010527453170065689961837705437154402479) (8132782001318884955225804579877659009736246858251253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8132782001318884955225804579877659009736246858251253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8132782001318884955225804579877659009736246858251253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1194724224959010527453170065689961837705437154402479 : Int) * 8132782001318884955225804579877659009736246858251253 = (1194724224959010527453170065689961837705437154402479 : Int) * 8132782001318884955225804579877659009736246858251253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082P04LogY ^ 2) * q11EdgeS001G033082P04LogH4)) = q11EdgeS001G033082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P04LogY ^ 2) 3 2 q11EdgeS001G033082P04LogH4 q11EdgeS001G033082P04LogH3 q11EdgeS001G033082P04LogH4_exact hBridge32
theorem q11EdgeS001G033082P04LogH2_exact : hsum (q11EdgeS001G033082P04LogY ^ 2) 2 4 = q11EdgeS001G033082P04LogH2 := by
  have hBridge1 : q11EdgeS001G033082P04LogY = N3.frac (-348150877585) (1850872377967) := rfl
  have hInt2 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348150877585 : Int) * (-348150877585 : Int) * (3425728559521217307053089 : Int) = (121209033563205655432225 : Int) * 1850872377967 * 1850872377967 := rfl
  have hBridge6 : (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogY) = N3.frac (121209033563205655432225) (3425728559521217307053089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P04LogY ^ 2) = (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogY) := pow_two q11EdgeS001G033082P04LogY
  have hBridge8 : (q11EdgeS001G033082P04LogY ^ 2) = N3.frac (121209033563205655432225) (3425728559521217307053089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P04LogH2 = N3.frac (4083537201955340634995830315077569564203124205163736056150766127413593457056) (19900502550198733279092668550938229227955144626889629004676602448209551264655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P04LogH3 = N3.frac (1194724224959010527453170065689961837705437154402479) (8132782001318884955225804579877659009736246858251253) := rfl
  have hInt19 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8132782001318884955225804579877659009736246858251253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3980100510039746655818533710187645845591028925377925800935320489641910252931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121209033563205655432225 : Int) * (1194724224959010527453170065689961837705437154402479 : Int) * (3980100510039746655818533710187645845591028925377925800935320489641910252931 : Int) = (20687338383118795835459320977984743722419055957162051043089127554336640825 : Int) * 3425728559521217307053089 * 8132782001318884955225804579877659009736246858251253 := rfl
  have hBridge23 : ((q11EdgeS001G033082P04LogY ^ 2) * q11EdgeS001G033082P04LogH3) = N3.frac (20687338383118795835459320977984743722419055957162051043089127554336640825) (3980100510039746655818533710187645845591028925377925800935320489641910252931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3980100510039746655818533710187645845591028925377925800935320489641910252931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19900502550198733279092668550938229227955144626889629004676602448209551264655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3980100510039746655818533710187645845591028925377925800935320489641910252931 + (20687338383118795835459320977984743722419055957162051043089127554336640825 : Int) * 5) * (19900502550198733279092668550938229227955144626889629004676602448209551264655 : Int) = (4083537201955340634995830315077569564203124205163736056150766127413593457056 : Int) * 5 * 3980100510039746655818533710187645845591028925377925800935320489641910252931 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082P04LogY ^ 2) * q11EdgeS001G033082P04LogH3)) = N3.frac (4083537201955340634995830315077569564203124205163736056150766127413593457056) (19900502550198733279092668550938229227955144626889629004676602448209551264655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19900502550198733279092668550938229227955144626889629004676602448209551264655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19900502550198733279092668550938229227955144626889629004676602448209551264655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4083537201955340634995830315077569564203124205163736056150766127413593457056 : Int) * 19900502550198733279092668550938229227955144626889629004676602448209551264655 = (4083537201955340634995830315077569564203124205163736056150766127413593457056 : Int) * 19900502550198733279092668550938229227955144626889629004676602448209551264655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082P04LogY ^ 2) * q11EdgeS001G033082P04LogH3)) = q11EdgeS001G033082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P04LogY ^ 2) 2 3 q11EdgeS001G033082P04LogH3 q11EdgeS001G033082P04LogH2 q11EdgeS001G033082P04LogH3_exact hBridge32
theorem q11EdgeS001G033082P04LogH1_exact : hsum (q11EdgeS001G033082P04LogY ^ 2) 1 5 = q11EdgeS001G033082P04LogH1 := by
  have hBridge1 : q11EdgeS001G033082P04LogY = N3.frac (-348150877585) (1850872377967) := rfl
  have hInt2 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348150877585 : Int) * (-348150877585 : Int) * (3425728559521217307053089 : Int) = (121209033563205655432225 : Int) * 1850872377967 * 1850872377967 := rfl
  have hBridge6 : (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogY) = N3.frac (121209033563205655432225) (3425728559521217307053089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P04LogY ^ 2) = (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogY) := pow_two q11EdgeS001G033082P04LogY
  have hBridge8 : (q11EdgeS001G033082P04LogY ^ 2) = N3.frac (121209033563205655432225) (3425728559521217307053089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P04LogH1 = N3.frac (4643906981889721963307795538803592018054218557564284247516726918039228979419144954454850540142823873) (13634743987008123613605837223379539753542365392311086134588244891012870166419573242271984050234853859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P04LogH2 = N3.frac (4083537201955340634995830315077569564203124205163736056150766127413593457056) (19900502550198733279092668550938229227955144626889629004676602448209551264655) := rfl
  have hInt19 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19900502550198733279092668550938229227955144626889629004676602448209551264655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13634743987008123613605837223379539753542365392311086134588244891012870166419573242271984050234853859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121209033563205655432225 : Int) * (4083537201955340634995830315077569564203124205163736056150766127413593457056 : Int) * (13634743987008123613605837223379539753542365392311086134588244891012870166419573242271984050234853859 : Int) = (98992319553680758772516464343745433540096760127255535987311954368272257279287207030855856731205920 : Int) * 3425728559521217307053089 * 19900502550198733279092668550938229227955144626889629004676602448209551264655 := rfl
  have hBridge23 : ((q11EdgeS001G033082P04LogY ^ 2) * q11EdgeS001G033082P04LogH2) = N3.frac (98992319553680758772516464343745433540096760127255535987311954368272257279287207030855856731205920) (13634743987008123613605837223379539753542365392311086134588244891012870166419573242271984050234853859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13634743987008123613605837223379539753542365392311086134588244891012870166419573242271984050234853859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13634743987008123613605837223379539753542365392311086134588244891012870166419573242271984050234853859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13634743987008123613605837223379539753542365392311086134588244891012870166419573242271984050234853859 + (98992319553680758772516464343745433540096760127255535987311954368272257279287207030855856731205920 : Int) * 3) * (13634743987008123613605837223379539753542365392311086134588244891012870166419573242271984050234853859 : Int) = (4643906981889721963307795538803592018054218557564284247516726918039228979419144954454850540142823873 : Int) * 3 * 13634743987008123613605837223379539753542365392311086134588244891012870166419573242271984050234853859 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082P04LogY ^ 2) * q11EdgeS001G033082P04LogH2)) = N3.frac (4643906981889721963307795538803592018054218557564284247516726918039228979419144954454850540142823873) (13634743987008123613605837223379539753542365392311086134588244891012870166419573242271984050234853859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13634743987008123613605837223379539753542365392311086134588244891012870166419573242271984050234853859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13634743987008123613605837223379539753542365392311086134588244891012870166419573242271984050234853859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4643906981889721963307795538803592018054218557564284247516726918039228979419144954454850540142823873 : Int) * 13634743987008123613605837223379539753542365392311086134588244891012870166419573242271984050234853859 = (4643906981889721963307795538803592018054218557564284247516726918039228979419144954454850540142823873 : Int) * 13634743987008123613605837223379539753542365392311086134588244891012870166419573242271984050234853859 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082P04LogY ^ 2) * q11EdgeS001G033082P04LogH2)) = q11EdgeS001G033082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P04LogY ^ 2) 1 4 q11EdgeS001G033082P04LogH2 q11EdgeS001G033082P04LogH1 q11EdgeS001G033082P04LogH2_exact hBridge32
theorem q11EdgeS001G033082P04LogH0_exact : hsum (q11EdgeS001G033082P04LogY ^ 2) 0 6 = q11EdgeS001G033082P04LogH0 := by
  have hBridge1 : q11EdgeS001G033082P04LogY = N3.frac (-348150877585) (1850872377967) := rfl
  have hInt2 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348150877585 : Int) * (-348150877585 : Int) * (3425728559521217307053089 : Int) = (121209033563205655432225 : Int) * 1850872377967 * 1850872377967 := rfl
  have hBridge6 : (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogY) = N3.frac (121209033563205655432225) (3425728559521217307053089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P04LogY ^ 2) = (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogY) := pow_two q11EdgeS001G033082P04LogY
  have hBridge8 : (q11EdgeS001G033082P04LogY ^ 2) = N3.frac (121209033563205655432225) (3425728559521217307053089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P04LogH0 = N3.frac (47271815355286194958711355715749604535622401241019520846942329337788827840286310882958744143546708891900135284825289733027876) (46708931878053918571398469645769569141558863982446118569734061686456159573412006856144195868173340334036999788169455869520451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P04LogH1 = N3.frac (4643906981889721963307795538803592018054218557564284247516726918039228979419144954454850540142823873) (13634743987008123613605837223379539753542365392311086134588244891012870166419573242271984050234853859) := rfl
  have hInt19 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13634743987008123613605837223379539753542365392311086134588244891012870166419573242271984050234853859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46708931878053918571398469645769569141558863982446118569734061686456159573412006856144195868173340334036999788169455869520451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121209033563205655432225 : Int) * (4643906981889721963307795538803592018054218557564284247516726918039228979419144954454850540142823873 : Int) * (46708931878053918571398469645769569141558863982446118569734061686456159573412006856144195868173340334036999788169455869520451 : Int) = (562883477232276387312886069980035394063537258573402277208267651332668266874304026814548275373368557863135496655833863507425 : Int) * 3425728559521217307053089 * 13634743987008123613605837223379539753542365392311086134588244891012870166419573242271984050234853859 := rfl
  have hBridge23 : ((q11EdgeS001G033082P04LogY ^ 2) * q11EdgeS001G033082P04LogH1) = N3.frac (562883477232276387312886069980035394063537258573402277208267651332668266874304026814548275373368557863135496655833863507425) (46708931878053918571398469645769569141558863982446118569734061686456159573412006856144195868173340334036999788169455869520451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46708931878053918571398469645769569141558863982446118569734061686456159573412006856144195868173340334036999788169455869520451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46708931878053918571398469645769569141558863982446118569734061686456159573412006856144195868173340334036999788169455869520451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46708931878053918571398469645769569141558863982446118569734061686456159573412006856144195868173340334036999788169455869520451 + (562883477232276387312886069980035394063537258573402277208267651332668266874304026814548275373368557863135496655833863507425 : Int) * 1) * (46708931878053918571398469645769569141558863982446118569734061686456159573412006856144195868173340334036999788169455869520451 : Int) = (47271815355286194958711355715749604535622401241019520846942329337788827840286310882958744143546708891900135284825289733027876 : Int) * 1 * 46708931878053918571398469645769569141558863982446118569734061686456159573412006856144195868173340334036999788169455869520451 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082P04LogY ^ 2) * q11EdgeS001G033082P04LogH1)) = N3.frac (47271815355286194958711355715749604535622401241019520846942329337788827840286310882958744143546708891900135284825289733027876) (46708931878053918571398469645769569141558863982446118569734061686456159573412006856144195868173340334036999788169455869520451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46708931878053918571398469645769569141558863982446118569734061686456159573412006856144195868173340334036999788169455869520451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46708931878053918571398469645769569141558863982446118569734061686456159573412006856144195868173340334036999788169455869520451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47271815355286194958711355715749604535622401241019520846942329337788827840286310882958744143546708891900135284825289733027876 : Int) * 46708931878053918571398469645769569141558863982446118569734061686456159573412006856144195868173340334036999788169455869520451 = (47271815355286194958711355715749604535622401241019520846942329337788827840286310882958744143546708891900135284825289733027876 : Int) * 46708931878053918571398469645769569141558863982446118569734061686456159573412006856144195868173340334036999788169455869520451 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082P04LogY ^ 2) * q11EdgeS001G033082P04LogH1)) = q11EdgeS001G033082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P04LogY ^ 2) 0 5 q11EdgeS001G033082P04LogH1 q11EdgeS001G033082P04LogH0 q11EdgeS001G033082P04LogH1_exact hBridge32
theorem q11EdgeS001G033082P04LogP0_exact : (q11EdgeS001G033082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G033082P04LogP0 := by
  have hBridge1 : q11EdgeS001G033082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G033082P04LogP1_exact : (q11EdgeS001G033082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G033082P04LogP1 := by
  have hBridge1 : q11EdgeS001G033082P04LogP1 = N3.frac (121209033563205655432225) (3425728559521217307053089) := rfl
  have hBridge2 : q11EdgeS001G033082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082P04LogY = N3.frac (-348150877585) (1850872377967) := rfl
  have hInt4 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348150877585 : Int) * (-348150877585 : Int) * (3425728559521217307053089 : Int) = (121209033563205655432225 : Int) * 1850872377967 * 1850872377967 := rfl
  have hBridge8 : (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogY) = N3.frac (121209033563205655432225) (3425728559521217307053089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P04LogY ^ 2) = (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogY) := pow_two q11EdgeS001G033082P04LogY
  have hBridge10 : (q11EdgeS001G033082P04LogY ^ 2) = N3.frac (121209033563205655432225) (3425728559521217307053089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (121209033563205655432225 : Int) * (3425728559521217307053089 : Int) = (121209033563205655432225 : Int) * 1 * 3425728559521217307053089 := rfl
  have hBridge15 : (q11EdgeS001G033082P04LogP0 * (q11EdgeS001G033082P04LogY ^ 2)) = N3.frac (121209033563205655432225) (3425728559521217307053089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121209033563205655432225 : Int) * 3425728559521217307053089 = (121209033563205655432225 : Int) * 3425728559521217307053089 := rfl
  have hBridge19 : (q11EdgeS001G033082P04LogP0 * (q11EdgeS001G033082P04LogY ^ 2)) = q11EdgeS001G033082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P04LogY ^ 2) 0 q11EdgeS001G033082P04LogP0 q11EdgeS001G033082P04LogP1 q11EdgeS001G033082P04LogP0_exact hBridge19
theorem q11EdgeS001G033082P04LogP2_exact : (q11EdgeS001G033082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G033082P04LogP2 := by
  have hBridge1 : q11EdgeS001G033082P04LogP2 = N3.frac (14691629817326315067342988887692153651568450625) (11735616163519314509705345714109176060225464441921) := rfl
  have hBridge2 : q11EdgeS001G033082P04LogP1 = N3.frac (121209033563205655432225) (3425728559521217307053089) := rfl
  have hBridge3 : q11EdgeS001G033082P04LogY = N3.frac (-348150877585) (1850872377967) := rfl
  have hInt4 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348150877585 : Int) * (-348150877585 : Int) * (3425728559521217307053089 : Int) = (121209033563205655432225 : Int) * 1850872377967 * 1850872377967 := rfl
  have hBridge8 : (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogY) = N3.frac (121209033563205655432225) (3425728559521217307053089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P04LogY ^ 2) = (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogY) := pow_two q11EdgeS001G033082P04LogY
  have hBridge10 : (q11EdgeS001G033082P04LogY ^ 2) = N3.frac (121209033563205655432225) (3425728559521217307053089) := hBridge9.trans hBridge8
  have hInt11 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11735616163519314509705345714109176060225464441921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121209033563205655432225 : Int) * (121209033563205655432225 : Int) * (11735616163519314509705345714109176060225464441921 : Int) = (14691629817326315067342988887692153651568450625 : Int) * 3425728559521217307053089 * 3425728559521217307053089 := rfl
  have hBridge15 : (q11EdgeS001G033082P04LogP1 * (q11EdgeS001G033082P04LogY ^ 2)) = N3.frac (14691629817326315067342988887692153651568450625) (11735616163519314509705345714109176060225464441921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11735616163519314509705345714109176060225464441921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11735616163519314509705345714109176060225464441921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14691629817326315067342988887692153651568450625 : Int) * 11735616163519314509705345714109176060225464441921 = (14691629817326315067342988887692153651568450625 : Int) * 11735616163519314509705345714109176060225464441921 := rfl
  have hBridge19 : (q11EdgeS001G033082P04LogP1 * (q11EdgeS001G033082P04LogY ^ 2)) = q11EdgeS001G033082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P04LogY ^ 2) 1 q11EdgeS001G033082P04LogP1 q11EdgeS001G033082P04LogP2 q11EdgeS001G033082P04LogP1_exact hBridge19
theorem q11EdgeS001G033082P04LogP3_exact : (q11EdgeS001G033082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G033082P04LogP3 := by
  have hBridge1 : q11EdgeS001G033082P04LogP3 = N3.frac (1780758251626498295400860886440055241926735041239487748637457946390625) (40203035454946935917358926365531776218091201266443694958942631208504143969) := rfl
  have hBridge2 : q11EdgeS001G033082P04LogP2 = N3.frac (14691629817326315067342988887692153651568450625) (11735616163519314509705345714109176060225464441921) := rfl
  have hBridge3 : q11EdgeS001G033082P04LogY = N3.frac (-348150877585) (1850872377967) := rfl
  have hInt4 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348150877585 : Int) * (-348150877585 : Int) * (3425728559521217307053089 : Int) = (121209033563205655432225 : Int) * 1850872377967 * 1850872377967 := rfl
  have hBridge8 : (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogY) = N3.frac (121209033563205655432225) (3425728559521217307053089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P04LogY ^ 2) = (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogY) := pow_two q11EdgeS001G033082P04LogY
  have hBridge10 : (q11EdgeS001G033082P04LogY ^ 2) = N3.frac (121209033563205655432225) (3425728559521217307053089) := hBridge9.trans hBridge8
  have hInt11 : (11735616163519314509705345714109176060225464441921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40203035454946935917358926365531776218091201266443694958942631208504143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14691629817326315067342988887692153651568450625 : Int) * (121209033563205655432225 : Int) * (40203035454946935917358926365531776218091201266443694958942631208504143969 : Int) = (1780758251626498295400860886440055241926735041239487748637457946390625 : Int) * 11735616163519314509705345714109176060225464441921 * 3425728559521217307053089 := rfl
  have hBridge15 : (q11EdgeS001G033082P04LogP2 * (q11EdgeS001G033082P04LogY ^ 2)) = N3.frac (1780758251626498295400860886440055241926735041239487748637457946390625) (40203035454946935917358926365531776218091201266443694958942631208504143969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40203035454946935917358926365531776218091201266443694958942631208504143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40203035454946935917358926365531776218091201266443694958942631208504143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1780758251626498295400860886440055241926735041239487748637457946390625 : Int) * 40203035454946935917358926365531776218091201266443694958942631208504143969 = (1780758251626498295400860886440055241926735041239487748637457946390625 : Int) * 40203035454946935917358926365531776218091201266443694958942631208504143969 := rfl
  have hBridge19 : (q11EdgeS001G033082P04LogP2 * (q11EdgeS001G033082P04LogY ^ 2)) = q11EdgeS001G033082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P04LogY ^ 2) 2 q11EdgeS001G033082P04LogP2 q11EdgeS001G033082P04LogP3 q11EdgeS001G033082P04LogP2_exact hBridge19
theorem q11EdgeS001G033082P04LogP4_exact : (q11EdgeS001G033082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G033082P04LogP4 := by
  have hBridge1 : q11EdgeS001G033082P04LogP4 = N3.frac (215843986689351653835331718539810477181509638602936579282214107795745948902337099863062890625) (137724686737455794076826638619995351045882478710212991258467120111241112792116901437090747982170241) := rfl
  have hBridge2 : q11EdgeS001G033082P04LogP3 = N3.frac (1780758251626498295400860886440055241926735041239487748637457946390625) (40203035454946935917358926365531776218091201266443694958942631208504143969) := rfl
  have hBridge3 : q11EdgeS001G033082P04LogY = N3.frac (-348150877585) (1850872377967) := rfl
  have hInt4 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348150877585 : Int) * (-348150877585 : Int) * (3425728559521217307053089 : Int) = (121209033563205655432225 : Int) * 1850872377967 * 1850872377967 := rfl
  have hBridge8 : (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogY) = N3.frac (121209033563205655432225) (3425728559521217307053089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P04LogY ^ 2) = (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogY) := pow_two q11EdgeS001G033082P04LogY
  have hBridge10 : (q11EdgeS001G033082P04LogY ^ 2) = N3.frac (121209033563205655432225) (3425728559521217307053089) := hBridge9.trans hBridge8
  have hInt11 : (40203035454946935917358926365531776218091201266443694958942631208504143969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (137724686737455794076826638619995351045882478710212991258467120111241112792116901437090747982170241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1780758251626498295400860886440055241926735041239487748637457946390625 : Int) * (121209033563205655432225 : Int) * (137724686737455794076826638619995351045882478710212991258467120111241112792116901437090747982170241 : Int) = (215843986689351653835331718539810477181509638602936579282214107795745948902337099863062890625 : Int) * 40203035454946935917358926365531776218091201266443694958942631208504143969 * 3425728559521217307053089 := rfl
  have hBridge15 : (q11EdgeS001G033082P04LogP3 * (q11EdgeS001G033082P04LogY ^ 2)) = N3.frac (215843986689351653835331718539810477181509638602936579282214107795745948902337099863062890625) (137724686737455794076826638619995351045882478710212991258467120111241112792116901437090747982170241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (137724686737455794076826638619995351045882478710212991258467120111241112792116901437090747982170241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (137724686737455794076826638619995351045882478710212991258467120111241112792116901437090747982170241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (215843986689351653835331718539810477181509638602936579282214107795745948902337099863062890625 : Int) * 137724686737455794076826638619995351045882478710212991258467120111241112792116901437090747982170241 = (215843986689351653835331718539810477181509638602936579282214107795745948902337099863062890625 : Int) * 137724686737455794076826638619995351045882478710212991258467120111241112792116901437090747982170241 := rfl
  have hBridge19 : (q11EdgeS001G033082P04LogP3 * (q11EdgeS001G033082P04LogY ^ 2)) = q11EdgeS001G033082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P04LogY ^ 2) 3 q11EdgeS001G033082P04LogP3 q11EdgeS001G033082P04LogP4 q11EdgeS001G033082P04LogP3_exact hBridge19
theorem q11EdgeS001G033082P04LogP5_exact : (q11EdgeS001G033082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G033082P04LogP5 := by
  have hBridge1 : q11EdgeS001G033082P04LogP5 = N3.frac (26162241027045739352812045708904881203905204197985687133083190708133217391718387421579875514330414233958842275390625) (471807392707615339105035046926965344864230949317637561310445067539961207812242493496406018870437781151888886749186422924449) := rfl
  have hBridge2 : q11EdgeS001G033082P04LogP4 = N3.frac (215843986689351653835331718539810477181509638602936579282214107795745948902337099863062890625) (137724686737455794076826638619995351045882478710212991258467120111241112792116901437090747982170241) := rfl
  have hBridge3 : q11EdgeS001G033082P04LogY = N3.frac (-348150877585) (1850872377967) := rfl
  have hInt4 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348150877585 : Int) * (-348150877585 : Int) * (3425728559521217307053089 : Int) = (121209033563205655432225 : Int) * 1850872377967 * 1850872377967 := rfl
  have hBridge8 : (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogY) = N3.frac (121209033563205655432225) (3425728559521217307053089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P04LogY ^ 2) = (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogY) := pow_two q11EdgeS001G033082P04LogY
  have hBridge10 : (q11EdgeS001G033082P04LogY ^ 2) = N3.frac (121209033563205655432225) (3425728559521217307053089) := hBridge9.trans hBridge8
  have hInt11 : (137724686737455794076826638619995351045882478710212991258467120111241112792116901437090747982170241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (471807392707615339105035046926965344864230949317637561310445067539961207812242493496406018870437781151888886749186422924449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (215843986689351653835331718539810477181509638602936579282214107795745948902337099863062890625 : Int) * (121209033563205655432225 : Int) * (471807392707615339105035046926965344864230949317637561310445067539961207812242493496406018870437781151888886749186422924449 : Int) = (26162241027045739352812045708904881203905204197985687133083190708133217391718387421579875514330414233958842275390625 : Int) * 137724686737455794076826638619995351045882478710212991258467120111241112792116901437090747982170241 * 3425728559521217307053089 := rfl
  have hBridge15 : (q11EdgeS001G033082P04LogP4 * (q11EdgeS001G033082P04LogY ^ 2)) = N3.frac (26162241027045739352812045708904881203905204197985687133083190708133217391718387421579875514330414233958842275390625) (471807392707615339105035046926965344864230949317637561310445067539961207812242493496406018870437781151888886749186422924449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (471807392707615339105035046926965344864230949317637561310445067539961207812242493496406018870437781151888886749186422924449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (471807392707615339105035046926965344864230949317637561310445067539961207812242493496406018870437781151888886749186422924449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26162241027045739352812045708904881203905204197985687133083190708133217391718387421579875514330414233958842275390625 : Int) * 471807392707615339105035046926965344864230949317637561310445067539961207812242493496406018870437781151888886749186422924449 = (26162241027045739352812045708904881203905204197985687133083190708133217391718387421579875514330414233958842275390625 : Int) * 471807392707615339105035046926965344864230949317637561310445067539961207812242493496406018870437781151888886749186422924449 := rfl
  have hBridge19 : (q11EdgeS001G033082P04LogP4 * (q11EdgeS001G033082P04LogY ^ 2)) = q11EdgeS001G033082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P04LogY ^ 2) 4 q11EdgeS001G033082P04LogP4 q11EdgeS001G033082P04LogP5 q11EdgeS001G033082P04LogP4_exact hBridge19
theorem q11EdgeS001G033082P04LogP6_exact : (q11EdgeS001G033082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G033082P04LogP6 := by
  have hBridge1 : q11EdgeS001G033082P04LogP6 = N3.frac (3171099950735863018937536866202789126848125032179417051834761341174966728589932579872085893802502078946871563239193652541552936465087890625) (1616284059791720382633390549065283117142318648987878955415194827048930612921554933615003257356657528796089137470260153905548799545262930245479072961) := rfl
  have hBridge2 : q11EdgeS001G033082P04LogP5 = N3.frac (26162241027045739352812045708904881203905204197985687133083190708133217391718387421579875514330414233958842275390625) (471807392707615339105035046926965344864230949317637561310445067539961207812242493496406018870437781151888886749186422924449) := rfl
  have hBridge3 : q11EdgeS001G033082P04LogY = N3.frac (-348150877585) (1850872377967) := rfl
  have hInt4 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348150877585 : Int) * (-348150877585 : Int) * (3425728559521217307053089 : Int) = (121209033563205655432225 : Int) * 1850872377967 * 1850872377967 := rfl
  have hBridge8 : (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogY) = N3.frac (121209033563205655432225) (3425728559521217307053089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P04LogY ^ 2) = (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogY) := pow_two q11EdgeS001G033082P04LogY
  have hBridge10 : (q11EdgeS001G033082P04LogY ^ 2) = N3.frac (121209033563205655432225) (3425728559521217307053089) := hBridge9.trans hBridge8
  have hInt11 : (471807392707615339105035046926965344864230949317637561310445067539961207812242493496406018870437781151888886749186422924449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1616284059791720382633390549065283117142318648987878955415194827048930612921554933615003257356657528796089137470260153905548799545262930245479072961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26162241027045739352812045708904881203905204197985687133083190708133217391718387421579875514330414233958842275390625 : Int) * (121209033563205655432225 : Int) * (1616284059791720382633390549065283117142318648987878955415194827048930612921554933615003257356657528796089137470260153905548799545262930245479072961 : Int) = (3171099950735863018937536866202789126848125032179417051834761341174966728589932579872085893802502078946871563239193652541552936465087890625 : Int) * 471807392707615339105035046926965344864230949317637561310445067539961207812242493496406018870437781151888886749186422924449 * 3425728559521217307053089 := rfl
  have hBridge15 : (q11EdgeS001G033082P04LogP5 * (q11EdgeS001G033082P04LogY ^ 2)) = N3.frac (3171099950735863018937536866202789126848125032179417051834761341174966728589932579872085893802502078946871563239193652541552936465087890625) (1616284059791720382633390549065283117142318648987878955415194827048930612921554933615003257356657528796089137470260153905548799545262930245479072961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1616284059791720382633390549065283117142318648987878955415194827048930612921554933615003257356657528796089137470260153905548799545262930245479072961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1616284059791720382633390549065283117142318648987878955415194827048930612921554933615003257356657528796089137470260153905548799545262930245479072961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3171099950735863018937536866202789126848125032179417051834761341174966728589932579872085893802502078946871563239193652541552936465087890625 : Int) * 1616284059791720382633390549065283117142318648987878955415194827048930612921554933615003257356657528796089137470260153905548799545262930245479072961 = (3171099950735863018937536866202789126848125032179417051834761341174966728589932579872085893802502078946871563239193652541552936465087890625 : Int) * 1616284059791720382633390549065283117142318648987878955415194827048930612921554933615003257356657528796089137470260153905548799545262930245479072961 := rfl
  have hBridge19 : (q11EdgeS001G033082P04LogP5 * (q11EdgeS001G033082P04LogY ^ 2)) = q11EdgeS001G033082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P04LogY ^ 2) 5 q11EdgeS001G033082P04LogP5 q11EdgeS001G033082P04LogP6 q11EdgeS001G033082P04LogP5_exact hBridge19
def q11EdgeS001G033082P04LogPositive : QI := ⟨((1105623671259 : Rat) / 1099511627776), ((69101479559 : Rat) / 68719476736)⟩
theorem q11EdgeS001G033082P04LogPositive_exact : logPos q11EdgeS001G033082P04LogArgument q11EdgeS001G033082P04LogK = q11EdgeS001G033082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G033082P04LogArgument q11EdgeS001G033082P04LogK q11EdgeS001G033082P04LogDown q11EdgeS001G033082P04LogUp q11EdgeS001G033082P04LogY q11EdgeS001G033082P04LogH0 q11EdgeS001G033082P04LogP6 q11EdgeS001G033082P04LogPositive
    q11EdgeS001G033082P04LogDown_exact q11EdgeS001G033082P04LogUp_exact q11EdgeS001G033082P04LogY_exact q11EdgeS001G033082P04LogH0_exact q11EdgeS001G033082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P04LogDown = N3.frac (751360750191) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G033082P04LogUp = N3.frac (46960046887) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G033082P04LogY = N3.frac (-348150877585) (1850872377967) := rfl
  have hBridge7 : q11EdgeS001G033082P04LogH0 = N3.frac (47271815355286194958711355715749604535622401241019520846942329337788827840286310882958744143546708891900135284825289733027876) (46708931878053918571398469645769569141558863982446118569734061686456159573412006856144195868173340334036999788169455869520451) := rfl
  have hBridge8 : q11EdgeS001G033082P04LogP6 = N3.frac (3171099950735863018937536866202789126848125032179417051834761341174966728589932579872085893802502078946871563239193652541552936465087890625) (1616284059791720382633390549065283117142318648987878955415194827048930612921554933615003257356657528796089137470260153905548799545262930245479072961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (751360750191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751360750190 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G033082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1850872377967 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1850872377966 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-348150877585 : Int) * 1 < (0 : Int) * 1850872377967 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348150877584 rfl
  have hBridge16 : q11EdgeS001G033082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G033082P04LogY) = N3.frac (348150877585) (1850872377967) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-348150877585) (1850872377967))
  have hInt18 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46708931878053918571398469645769569141558863982446118569734061686456159573412006856144195868173340334036999788169455869520451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86452271817432267526486868985970190578762077424497155222612919668408578426735493437661315491171006476612655906891476059175782818308303117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-348150877585 : Int) * (47271815355286194958711355715749604535622401241019520846942329337788827840286310882958744143546708891900135284825289733027876 : Int) * (86452271817432267526486868985970190578762077424497155222612919668408578426735493437661315491171006476612655906891476059175782818308303117 : Int) = (-16457724000978967343710761333143330625193635386245939282979174422835272316004159351564222994925265915153554997592148553955545388668559460 : Int) * 1850872377967 * 46708931878053918571398469645769569141558863982446118569734061686456159573412006856144195868173340334036999788169455869520451 := rfl
  have hBridge22 : (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogH0) = N3.frac (-16457724000978967343710761333143330625193635386245939282979174422835272316004159351564222994925265915153554997592148553955545388668559460) (86452271817432267526486868985970190578762077424497155222612919668408578426735493437661315491171006476612655906891476059175782818308303117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (86452271817432267526486868985970190578762077424497155222612919668408578426735493437661315491171006476612655906891476059175782818308303117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86452271817432267526486868985970190578762077424497155222612919668408578426735493437661315491171006476612655906891476059175782818308303117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-16457724000978967343710761333143330625193635386245939282979174422835272316004159351564222994925265915153554997592148553955545388668559460 : Int) * (86452271817432267526486868985970190578762077424497155222612919668408578426735493437661315491171006476612655906891476059175782818308303117 : Int) = (-32915448001957934687421522666286661250387270772491878565958348845670544632008318703128445989850531830307109995184297107911090777337118920 : Int) * 1 * 86452271817432267526486868985970190578762077424497155222612919668408578426735493437661315491171006476612655906891476059175782818308303117 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogH0)) = N3.frac (-32915448001957934687421522666286661250387270772491878565958348845670544632008318703128445989850531830307109995184297107911090777337118920) (86452271817432267526486868985970190578762077424497155222612919668408578426735493437661315491171006476612655906891476059175782818308303117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1616284059791720382633390549065283117142318648987878955415194827048930612921554933615003257356657528796089137470260153905548799545262930245479072961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2991535521216858315342606695124284352149301539420246299968877621344651496602501197211221902612167606961651280519278373801290508930503007953704298822460761850287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (348150877585 : Int) * (3171099950735863018937536866202789126848125032179417051834761341174966728589932579872085893802502078946871563239193652541552936465087890625 : Int) * (2991535521216858315342606695124284352149301539420246299968877621344651496602501197211221902612167606961651280519278373801290508930503007953704298822460761850287 : Int) = (1104021230758440976575450934266791761086870614965070411769985595339096261591761537278449810971840211454140287332006095400103220509054096835250244140625 : Int) * 1850872377967 * 1616284059791720382633390549065283117142318648987878955415194827048930612921554933615003257356657528796089137470260153905548799545262930245479072961 := rfl
  have hBridge32 : ((-q11EdgeS001G033082P04LogY) * q11EdgeS001G033082P04LogP6) = N3.frac (1104021230758440976575450934266791761086870614965070411769985595339096261591761537278449810971840211454140287332006095400103220509054096835250244140625) (2991535521216858315342606695124284352149301539420246299968877621344651496602501197211221902612167606961651280519278373801290508930503007953704298822460761850287) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1850872377967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-348150877585 : Int) * (-348150877585 : Int) * (3425728559521217307053089 : Int) = (121209033563205655432225 : Int) * 1850872377967 * 1850872377967 := rfl
  have hBridge37 : (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogY) = N3.frac (121209033563205655432225) (3425728559521217307053089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G033082P04LogY ^ 2) = (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogY) := pow_two q11EdgeS001G033082P04LogY
  have hBridge39 : (q11EdgeS001G033082P04LogY ^ 2) = N3.frac (121209033563205655432225) (3425728559521217307053089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3425728559521217307053089 - (121209033563205655432225 : Int) * 1) * (3425728559521217307053089 : Int) = (3304519525958011651620864 : Int) * 1 * 3425728559521217307053089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G033082P04LogY ^ 2)) = N3.frac (3304519525958011651620864) (3425728559521217307053089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2991535521216858315342606695124284352149301539420246299968877621344651496602501197211221902612167606961651280519278373801290508930503007953704298822460761850287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3425728559521217307053089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2885689093779135829459530037410475603718435118364267297709141419386003541153899420135634986086968119657340849752840846783515908934480302108423668129613964378112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3304519525958011651620864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1104021230758440976575450934266791761086870614965070411769985595339096261591761537278449810971840211454140287332006095400103220509054096835250244140625 : Int) * 3425728559521217307053089 * (2885689093779135829459530037410475603718435118364267297709141419386003541153899420135634986086968119657340849752840846783515908934480302108423668129613964378112 : Int) = (1104021230758440976575450934266791761086870614965070411769985595339096261591761537278449810971840211454140287332006095400103220509054096835250244140625 : Int) * 2991535521216858315342606695124284352149301539420246299968877621344651496602501197211221902612167606961651280519278373801290508930503007953704298822460761850287 * (3304519525958011651620864 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G033082P04LogY) * q11EdgeS001G033082P04LogP6) / ((1 : Rat) - (q11EdgeS001G033082P04LogY ^ 2))) = N3.frac (1104021230758440976575450934266791761086870614965070411769985595339096261591761537278449810971840211454140287332006095400103220509054096835250244140625) (2885689093779135829459530037410475603718435118364267297709141419386003541153899420135634986086968119657340849752840846783515908934480302108423668129613964378112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2885689093779135829459530037410475603718435118364267297709141419386003541153899420135634986086968119657340849752840846783515908934480302108423668129613964378112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1442844546889567914729765018705237801859217559182133648854570709693001770576949710067817493043484059828670424876420423391757954467240151054211834064806982189056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1104021230758440976575450934266791761086870614965070411769985595339096261591761537278449810971840211454140287332006095400103220509054096835250244140625 : Int) * (1442844546889567914729765018705237801859217559182133648854570709693001770576949710067817493043484059828670424876420423391757954467240151054211834064806982189056 : Int) = (1104021230758440976575450934266791761086870614965070411769985595339096261591761537278449810971840211454140287332006095400103220509054096835250244140625 : Int) * 1 * 2885689093779135829459530037410475603718435118364267297709141419386003541153899420135634986086968119657340849752840846783515908934480302108423668129613964378112 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G033082P04LogY) * q11EdgeS001G033082P04LogP6) / ((1 : Rat) - (q11EdgeS001G033082P04LogY ^ 2)))) = N3.frac (1104021230758440976575450934266791761086870614965070411769985595339096261591761537278449810971840211454140287332006095400103220509054096835250244140625) (1442844546889567914729765018705237801859217559182133648854570709693001770576949710067817493043484059828670424876420423391757954467240151054211834064806982189056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G033082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G033082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G033082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G033082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((46960046887 : Int) * 1099511627776 - (751360750191 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G033082P04LogUp - q11EdgeS001G033082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (751360750191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (751360750191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (751360750191 : Int) = (1 : Int) * 1099511627776 * (751360750191 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G033082P04LogUp - q11EdgeS001G033082P04LogDown) / q11EdgeS001G033082P04LogDown) = N3.frac (1) (751360750191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (86452271817432267526486868985970190578762077424497155222612919668408578426735493437661315491171006476612655906891476059175782818308303117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1442844546889567914729765018705237801859217559182133648854570709693001770576949710067817493043484059828670424876420423391757954467240151054211834064806982189056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (15871290015785247062027415205757615820451393151003470137400277806623019476346446810745992423478324658115374673640624657309337499139641661596330174712876804079616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-32915448001957934687421522666286661250387270772491878565958348845670544632008318703128445989850531830307109995184297107911090777337118920 : Int) * 1442844546889567914729765018705237801859217559182133648854570709693001770576949710067817493043484059828670424876420423391757954467240151054211834064806982189056 - (1104021230758440976575450934266791761086870614965070411769985595339096261591761537278449810971840211454140287332006095400103220509054096835250244140625 : Int) * 86452271817432267526486868985970190578762077424497155222612919668408578426735493437661315491171006476612655906891476059175782818308303117) * (15871290015785247062027415205757615820451393151003470137400277806623019476346446810745992423478324658115374673640624657309337499139641661596330174712876804079616 : Int) = (-6042763380373434433201494214924893853223605633711347927828985448760796788880357548598738144801531723800465018130670529780407910480717073088519017660706570055035 : Int) * 86452271817432267526486868985970190578762077424497155222612919668408578426735493437661315491171006476612655906891476059175782818308303117 * 1442844546889567914729765018705237801859217559182133648854570709693001770576949710067817493043484059828670424876420423391757954467240151054211834064806982189056 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082P04LogY) * q11EdgeS001G033082P04LogP6) / ((1 : Rat) - (q11EdgeS001G033082P04LogY ^ 2))))) = N3.frac (-6042763380373434433201494214924893853223605633711347927828985448760796788880357548598738144801531723800465018130670529780407910480717073088519017660706570055035) (15871290015785247062027415205757615820451393151003470137400277806623019476346446810745992423478324658115374673640624657309337499139641661596330174712876804079616) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G033082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15871290015785247062027415205757615820451393151003470137400277806623019476346446810745992423478324658115374673640624657309337499139641661596330174712876804079616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7568020828144668131841380694273765478349396300794348782253397849380025613949988751767154895533716515596091591663658455519360303468533354566731536251486208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6042763380373434433201494214924893853223605633711347927828985448760796788880357548598738144801531723800465018130670529780407910480717073088519017660706570055035 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 15871290015785247062027415205757615820451393151003470137400277806623019476346446810745992423478324658115374673640624657309337499139641661596330174712876804079616) * (7568020828144668131841380694273765478349396300794348782253397849380025613949988751767154895533716515596091591663658455519360303468533354566731536251486208000000000000000000000 : Int) = (7610090480903660458357480817287726823408265670128407656274867113708735407911035793444478744856165155557834393208769093970122039370320400276926681150289237250305459096377057097 : Int) * 15871290015785247062027415205757615820451393151003470137400277806623019476346446810745992423478324658115374673640624657309337499139641661596330174712876804079616 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082P04LogY) * q11EdgeS001G033082P04LogP6) / ((1 : Rat) - (q11EdgeS001G033082P04LogY ^ 2))))) + ((q11EdgeS001G033082P04LogK : Rat) * L2.lo)) = N3.frac (7610090480903660458357480817287726823408265670128407656274867113708735407911035793444478744856165155557834393208769093970122039370320400276926681150289237250305459096377057097) (7568020828144668131841380694273765478349396300794348782253397849380025613949988751767154895533716515596091591663658455519360303468533354566731536251486208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (86452271817432267526486868985970190578762077424497155222612919668408578426735493437661315491171006476612655906891476059175782818308303117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1442844546889567914729765018705237801859217559182133648854570709693001770576949710067817493043484059828670424876420423391757954467240151054211834064806982189056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (15871290015785247062027415205757615820451393151003470137400277806623019476346446810745992423478324658115374673640624657309337499139641661596330174712876804079616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-32915448001957934687421522666286661250387270772491878565958348845670544632008318703128445989850531830307109995184297107911090777337118920 : Int) * 1442844546889567914729765018705237801859217559182133648854570709693001770576949710067817493043484059828670424876420423391757954467240151054211834064806982189056 + (1104021230758440976575450934266791761086870614965070411769985595339096261591761537278449810971840211454140287332006095400103220509054096835250244140625 : Int) * 86452271817432267526486868985970190578762077424497155222612919668408578426735493437661315491171006476612655906891476059175782818308303117) * (15871290015785247062027415205757615820451393151003470137400277806623019476346446810745992423478324658115374673640624657309337499139641661596330174712876804079616 : Int) = (-6042763356084967356515792730264973299354186889800194398597436389821113691420239793579984324675635882419980366139584208476273811678446221889328887285201198961285 : Int) * 86452271817432267526486868985970190578762077424497155222612919668408578426735493437661315491171006476612655906891476059175782818308303117 * 1442844546889567914729765018705237801859217559182133648854570709693001770576949710067817493043484059828670424876420423391757954467240151054211834064806982189056 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P04LogY) * q11EdgeS001G033082P04LogP6) / ((1 : Rat) - (q11EdgeS001G033082P04LogY ^ 2))))) = N3.frac (-6042763356084967356515792730264973299354186889800194398597436389821113691420239793579984324675635882419980366139584208476273811678446221889328887285201198961285) (15871290015785247062027415205757615820451393151003470137400277806623019476346446810745992423478324658115374673640624657309337499139641661596330174712876804079616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (15871290015785247062027415205757615820451393151003470137400277806623019476346446810745992423478324658115374673640624657309337499139641661596330174712876804079616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (751360750191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5290430005261749020675805068585871940150464383667823379133425935541006492115482270248664141159441552705124891213541552436445833046547220532110058237625601359872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6042763356084967356515792730264973299354186889800194398597436389821113691420239793579984324675635882419980366139584208476273811678446221889328887285201198961285 : Int) * 751360750191 + (1 : Int) * 15871290015785247062027415205757615820451393151003470137400277806623019476346446810745992423478324658115374673640624657309337499139641661596330174712876804079616) * (5290430005261749020675805068585871940150464383667823379133425935541006492115482270248664141159441552705124891213541552436445833046547220532110058237625601359872 : Int) = (-2014254452021281320460011046209755967746695353285259789807735966319845565958703646583741286036512882363824350321529801360918764756666985172926131671749356351703 : Int) * 15871290015785247062027415205757615820451393151003470137400277806623019476346446810745992423478324658115374673640624657309337499139641661596330174712876804079616 * 751360750191 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P04LogY) * q11EdgeS001G033082P04LogP6) / ((1 : Rat) - (q11EdgeS001G033082P04LogY ^ 2))))) + ((q11EdgeS001G033082P04LogUp - q11EdgeS001G033082P04LogDown) / q11EdgeS001G033082P04LogDown)) = N3.frac (-2014254452021281320460011046209755967746695353285259789807735966319845565958703646583741286036512882363824350321529801360918764756666985172926131671749356351703) (5290430005261749020675805068585871940150464383667823379133425935541006492115482270248664141159441552705124891213541552436445833046547220532110058237625601359872) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G033082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5290430005261749020675805068585871940150464383667823379133425935541006492115482270248664141159441552705124891213541552436445833046547220532110058237625601359872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2522673609381556043947126898091255159449798766931449594084465949793341871316662917255718298511238838532030530554552818506453434489511118188910512083828736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2014254452021281320460011046209755967746695353285259789807735966319845565958703646583741286036512882363824350321529801360918764756666985172926131671749356351703 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 5290430005261749020675805068585871940150464383667823379133425935541006492115482270248664141159441552705124891213541552436445833046547220532110058237625601359872) * (2522673609381556043947126898091255159449798766931449594084465949793341871316662917255718298511238838532030530554552818506453434489511118188910512083828736000000000000000000000 : Int) = (2536696830831792165345909002187059295538563024347339338178448749121311332297403288007487585445607890866423839791551319435677805053002601459172032812663580386014184078265999421 : Int) * 5290430005261749020675805068585871940150464383667823379133425935541006492115482270248664141159441552705124891213541552436445833046547220532110058237625601359872 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P04LogY) * q11EdgeS001G033082P04LogP6) / ((1 : Rat) - (q11EdgeS001G033082P04LogY ^ 2))))) + ((q11EdgeS001G033082P04LogUp - q11EdgeS001G033082P04LogDown) / q11EdgeS001G033082P04LogDown)) + ((q11EdgeS001G033082P04LogK : Rat) * L2.hi)) = N3.frac (2536696830831792165345909002187059295538563024347339338178448749121311332297403288007487585445607890866423839791551319435677805053002601459172032812663580386014184078265999421) (2522673609381556043947126898091255159449798766931449594084465949793341871316662917255718298511238838532030530554552818506453434489511118188910512083828736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7568020828144668131841380694273765478349396300794348782253397849380025613949988751767154895533716515596091591663658455519360303468533354566731536251486208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1105623671259 : Int) * 7568020828144668131841380694273765478349396300794348782253397849380025613949988751767154895533716515596091591663658455519360303468533354566731536251486208000000000000000000000 ≤ (7610090480903660458357480817287726823408265670128407656274867113708735407911035793444478744856165155557834393208769093970122039370320400276926681150289237250305459096377057097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3140860512791637664316493969804069565383202494562523613303516343908304893781915103333260986574630619616165186016699545365542310779061951538626958332313812276524112982963126272 rfl
  have hInt115 : (7610090480903660458357480817287726823408265670128407656274867113708735407911035793444478744856165155557834393208769093970122039370320400276926681150289237250305459096377057097 : Int) * 1099511627776 < ((1105623671259 : Int)+1) * 7568020828144668131841380694273765478349396300794348782253397849380025613949988751767154895533716515596091591663658455519360303468533354566731536251486208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4427160315353030467524886724469695912966193806231825168949881505471720720168073648433893908959085895979926405646958910153817992689471403028104577919172395723475887017036873727 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082P04LogY) * q11EdgeS001G033082P04LogP6) / ((1 : Rat) - (q11EdgeS001G033082P04LogY ^ 2))))) + ((q11EdgeS001G033082P04LogK : Rat) * L2.lo))) = N3.frac (1105623671259) 1099511627776 := root129_rdn_cert (1105623671259 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2522673609381556043947126898091255159449798766931449594084465949793341871316662917255718298511238838532030530554552818506453434489511118188910512083828736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1105623672944 : Int)-1) * 2522673609381556043947126898091255159449798766931449594084465949793341871316662917255718298511238838532030530554552818506453434489511118188910512083828736000000000000000000000 < (2536696830831792165345909002187059295538563024347339338178448749121311332297403288007487585445607890866423839791551319435677805053002601459172032812663580386014184078265999421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273451741380980737301524700351657763126886024291038117830401094391416920934655579681844973474929529603157936964739374811371586278620101400905126009591912518751206899183517695 rfl
  have hInt119 : (2536696830831792165345909002187059295538563024347339338178448749121311332297403288007487585445607890866423839791551319435677805053002601459172032812663580386014184078265999421 : Int) * 1099511627776 ≤ (1105623672944 : Int) * 2522673609381556043947126898091255159449798766931449594084465949793341871316662917255718298511238838532030530554552818506453434489511118188910512083828736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1249221868000575306645602197739597396322912742640411476254064855401924950382007337573873325036309308928872593589813443695081848210891016788005386074236823481248793100816482304 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P04LogY) * q11EdgeS001G033082P04LogP6) / ((1 : Rat) - (q11EdgeS001G033082P04LogY ^ 2))))) + ((q11EdgeS001G033082P04LogUp - q11EdgeS001G033082P04LogDown) / q11EdgeS001G033082P04LogDown)) + ((q11EdgeS001G033082P04LogK : Rat) * L2.hi))) = N3.frac (1105623672944) 1099511627776 := root129_rup_cert (1105623672944 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G033082P04LogPositive.lo = N3.frac (1105623671259) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G033082P04LogPositive.hi = N3.frac (69101479559) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1105623671259 : Int) * 1099511627776 = (1105623671259 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082P04LogY) * q11EdgeS001G033082P04LogP6) / ((1 : Rat) - (q11EdgeS001G033082P04LogY ^ 2))))) + ((q11EdgeS001G033082P04LogK : Rat) * L2.lo))) = q11EdgeS001G033082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1105623672944 : Int) * 68719476736 = (69101479559 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G033082P04LogY * q11EdgeS001G033082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P04LogY) * q11EdgeS001G033082P04LogP6) / ((1 : Rat) - (q11EdgeS001G033082P04LogY ^ 2))))) + ((q11EdgeS001G033082P04LogUp - q11EdgeS001G033082P04LogDown) / q11EdgeS001G033082P04LogDown)) + ((q11EdgeS001G033082P04LogK : Rat) * L2.hi))) = q11EdgeS001G033082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G033082P04LogValue : QI := ⟨((1105623671259 : Rat) / 1099511627776), ((69101479559 : Rat) / 68719476736)⟩
theorem q11EdgeS001G033082P04LogValue_exact : logI q11EdgeS001G033082P04LogArgument = q11EdgeS001G033082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G033082P04LogArgument q11EdgeS001G033082P04LogK q11EdgeS001G033082P04LogPositive q11EdgeS001G033082P04LogValue q11EdgeS001G033082P04LogK_exact q11EdgeS001G033082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P04LogArgument = N3.frac (68771820516932742651048820547305279662907241) (25159491064179920738934272409712206025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25159491064179920738934272409712206025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25159491064179920738934272409712206024999999 rfl
  have hInt7 : (0 : Int) * 25159491064179920738934272409712206025000000 < (68771820516932742651048820547305279662907241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68771820516932742651048820547305279662907240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G033082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082P04LogPositive.lo = N3.frac (1105623671259) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G033082P04LogPositive.hi = N3.frac (69101479559) (68719476736) := rfl
  have hBridge11 : q11EdgeS001G033082P04LogValue.lo = N3.frac (1105623671259) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G033082P04LogValue.hi = N3.frac (69101479559) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1105623671259 : Int) * 1099511627776 = (1105623671259 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G033082P04LogPositive.lo = q11EdgeS001G033082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (69101479559 : Int) * 68719476736 = (69101479559 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS001G033082P04LogPositive.hi = q11EdgeS001G033082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G033082P04AtanMagnitude : Rat := ((201650376595039961819 : Rat) / 15760112050000000000)
def q11EdgeS001G033082P04AtanReduced : Rat := ((15760112050000000000 : Rat) / 201650376595039961819)
def q11EdgeS001G033082P04AtanRatio : Rat := ((15760112050000000000 : Rat) / 201650376595039961819)
def q11EdgeS001G033082P04AtanDown : Rat := ((21483255755 : Rat) / 274877906944)
def q11EdgeS001G033082P04AtanUp : Rat := ((85933023021 : Rat) / 1099511627776)
def q11EdgeS001G033082P04AtanIndex : Nat := 0
theorem q11EdgeS001G033082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G033082P04AtanArgument = q11EdgeS001G033082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G033082P04AtanArgument = N3.frac (201650376595039961819) (15760112050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15760112050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15760112049999999999 rfl
  have hInt5 : (0 : Int) * 15760112050000000000 ≤ (201650376595039961819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201650376595039961819 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G033082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G033082P04AtanMagnitude = N3.frac (201650376595039961819) (15760112050000000000) := rfl
  have hInt8 : (15760112050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15760112050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (201650376595039961819 : Int) * 15760112050000000000 = (201650376595039961819 : Int) * 15760112050000000000 := rfl
  have hBridge11 : q11EdgeS001G033082P04AtanArgument = q11EdgeS001G033082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G033082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G033082P04AtanMagnitude = q11EdgeS001G033082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G033082P04AtanMagnitude = N3.frac (201650376595039961819) (15760112050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15760112050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15760112049999999999 rfl
  have hInt5 : (1 : Int) * 15760112050000000000 < (201650376595039961819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185890264545039961818 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G033082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (15760112050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (201650376595039961819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (201650376595039961819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 15760112050000000000 * (201650376595039961819 : Int) = (15760112050000000000 : Int) * 1 * (201650376595039961819 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G033082P04AtanMagnitude) = N3.frac (15760112050000000000) (201650376595039961819) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G033082P04AtanReduced = N3.frac (15760112050000000000) (201650376595039961819) := rfl
  have hInt14 : (201650376595039961819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (201650376595039961819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (15760112050000000000 : Int) * 201650376595039961819 = (15760112050000000000 : Int) * 201650376595039961819 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G033082P04AtanMagnitude) = q11EdgeS001G033082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G033082P04AtanIndex_exact : atIdx q11EdgeS001G033082P04AtanReduced = q11EdgeS001G033082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G033082P04AtanReduced = N3.frac (15760112050000000000) (201650376595039961819) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (201650376595039961819 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201650376595039961818 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (15760112050000000000 : Int) * 8 < (1 : Int) * 201650376595039961819 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75569480195039961818 rfl
  have hBridge13 : q11EdgeS001G033082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G033082P04AtanIndex]
theorem q11EdgeS001G033082P04AtanRatio_exact : (q11EdgeS001G033082P04AtanReduced - (q11EdgeS001G033082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G033082P04AtanReduced * ((q11EdgeS001G033082P04AtanIndex : Rat) / 4)) = q11EdgeS001G033082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G033082P04AtanReduced = N3.frac (15760112050000000000) (201650376595039961819) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G033082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G033082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G033082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G033082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (201650376595039961819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (201650376595039961819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((15760112050000000000 : Int) * 1 - (0 : Int) * 201650376595039961819) * (201650376595039961819 : Int) = (15760112050000000000 : Int) * 201650376595039961819 * 1 := rfl
  have hBridge16 : (q11EdgeS001G033082P04AtanReduced - ((q11EdgeS001G033082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (15760112050000000000) (201650376595039961819) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (201650376595039961819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15760112050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 201650376595039961819 * 1 := rfl
  have hBridge22 : (q11EdgeS001G033082P04AtanReduced * ((q11EdgeS001G033082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G033082P04AtanReduced * ((q11EdgeS001G033082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (201650376595039961819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (201650376595039961819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (15760112050000000000 : Int) * 1 * (201650376595039961819 : Int) = (15760112050000000000 : Int) * 201650376595039961819 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082P04AtanReduced - ((q11EdgeS001G033082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082P04AtanReduced * ((q11EdgeS001G033082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (15760112050000000000) (201650376595039961819) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G033082P04AtanRatio = N3.frac (15760112050000000000) (201650376595039961819) := rfl
  have hInt35 : (201650376595039961819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (201650376595039961819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (15760112050000000000 : Int) * 201650376595039961819 = (15760112050000000000 : Int) * 201650376595039961819 := rfl
  have hBridge38 : ((q11EdgeS001G033082P04AtanReduced - ((q11EdgeS001G033082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082P04AtanReduced * ((q11EdgeS001G033082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G033082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G033082P04AtanDown_exact : rdn q11EdgeS001G033082P04AtanRatio = q11EdgeS001G033082P04AtanDown := by
  have hBridge1 : q11EdgeS001G033082P04AtanRatio = N3.frac (15760112050000000000) (201650376595039961819) := rfl
  have hInt2 : 0 < (201650376595039961819 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (85933023020 : Int) * 201650376595039961819 ≤ (15760112050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94414043987951926620 rfl
  have hInt4 : (15760112050000000000 : Int) * 1099511627776 < ((85933023020 : Int)+1) * 201650376595039961819 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107236332607088035198 rfl
  have hBridge5 : (rdn q11EdgeS001G033082P04AtanRatio) = N3.frac (85933023020) 1099511627776 := root129_rdn_cert (85933023020 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082P04AtanDown = N3.frac (21483255755) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (85933023020 : Int) * 274877906944 = (21483255755 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G033082P04AtanRatio) = q11EdgeS001G033082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G033082P04AtanUp_exact : rup q11EdgeS001G033082P04AtanRatio = q11EdgeS001G033082P04AtanUp := by
  have hBridge1 : q11EdgeS001G033082P04AtanRatio = N3.frac (15760112050000000000) (201650376595039961819) := rfl
  have hInt2 : 0 < (201650376595039961819 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((85933023021 : Int)-1) * 201650376595039961819 < (15760112050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94414043987951926619 rfl
  have hInt4 : (15760112050000000000 : Int) * 1099511627776 ≤ (85933023021 : Int) * 201650376595039961819 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107236332607088035199 rfl
  have hBridge5 : (rup q11EdgeS001G033082P04AtanRatio) = N3.frac (85933023021) 1099511627776 := root129_rup_cert (85933023021 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082P04AtanUp = N3.frac (85933023021) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (85933023021 : Int) * 1099511627776 = (85933023021 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G033082P04AtanRatio) = q11EdgeS001G033082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G033082P04AtanH0 : Rat := ((1703137264816595684578366381596160888744919894030336940551288246991830764840262739503993022516863103121782258810343193 : Rat) / (693 * 2 ^ 380))
def q11EdgeS001G033082P04AtanH1 : Rat := ((7501411567151559508289296986282640551868665005344082020630408425396926705472413780628007224031 : Rat) / (693 * 2 ^ 304))
def q11EdgeS001G033082P04AtanH2 : Rat := ((297633792408939438611437284000588055428393926089458256169778800260197133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G033082P04AtanH3 : Rat := ((562518343332466085810741494810271539338306225679 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G033082P04AtanH4 : Rat := ((826982728484544892030271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G033082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082P04AtanP1 : Rat := ((461530277834740620025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G033082P04AtanP2 : Rat := ((213010197358212868863371896569721431000625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G033082P04AtanP3 : Rat := ((98310655568368917805918933758783955817324281378116968662515625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G033082P04AtanP4 : Rat := ((45373344178584796657360486964487243692219660052243742559268075811399912788750390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G033082P04AtanP5 : Rat := ((20941172145033552121499857126378327112908654404604598275400349502842315420164478433526881040273447265625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G033082P04AtanP6 : Rat := ((9664984998282466505325333237326758189839301100006068676407335171317359572294177990620902608546421699311073194176953369140625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G033082P04AtanH6_exact : hsum (-q11EdgeS001G033082P04AtanDown ^ 2) 6 0 = q11EdgeS001G033082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G033082P04AtanDown = N3.frac (21483255755) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21483255755 : Int) * (21483255755 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (461530277834740620025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanDown) = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P04AtanDown ^ 2) = (q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanDown) := pow_two q11EdgeS001G033082P04AtanDown
  have hBridge8 : (q11EdgeS001G033082P04AtanDown ^ 2) = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P04AtanDown ^ 2)) = N3.frac (-461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G033082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G033082P04AtanH5_exact : hsum (-q11EdgeS001G033082P04AtanDown ^ 2) 5 1 = q11EdgeS001G033082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G033082P04AtanDown = N3.frac (21483255755) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21483255755 : Int) * (21483255755 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (461530277834740620025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanDown) = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P04AtanDown ^ 2) = (q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanDown) := pow_two q11EdgeS001G033082P04AtanDown
  have hBridge8 : (q11EdgeS001G033082P04AtanDown ^ 2) = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P04AtanDown ^ 2)) = N3.frac (-461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-461530277834740620025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P04AtanDown ^ 2)) * q11EdgeS001G033082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082P04AtanDown ^ 2)) * q11EdgeS001G033082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082P04AtanDown ^ 2)) * q11EdgeS001G033082P04AtanH6)) = q11EdgeS001G033082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P04AtanDown ^ 2) 5 0 q11EdgeS001G033082P04AtanH6 q11EdgeS001G033082P04AtanH5 q11EdgeS001G033082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_76a6b6bc6ff15168 : q11EdgeS001G033082P04AtanH4 = N3.frac (826982728484544892030271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G033082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P04AtanH4_exact : hsum (-q11EdgeS001G033082P04AtanDown ^ 2) 4 2 = q11EdgeS001G033082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G033082P04AtanDown = N3.frac (21483255755) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21483255755 : Int) * (21483255755 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (461530277834740620025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanDown) = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P04AtanDown ^ 2) = (q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanDown) := pow_two q11EdgeS001G033082P04AtanDown
  have hBridge8 : (q11EdgeS001G033082P04AtanDown ^ 2) = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P04AtanDown ^ 2)) = N3.frac (-461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P04AtanH4 = N3.frac (826982728484544892030271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_76a6b6bc6ff15168
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-461530277834740620025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-461530277834740620025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P04AtanDown ^ 2)) * q11EdgeS001G033082P04AtanH5) = N3.frac (-461530277834740620025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-461530277834740620025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826982728484544892030271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082P04AtanDown ^ 2)) * q11EdgeS001G033082P04AtanH5)) = N3.frac (826982728484544892030271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826982728484544892030271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826982728484544892030271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082P04AtanDown ^ 2)) * q11EdgeS001G033082P04AtanH5)) = q11EdgeS001G033082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P04AtanDown ^ 2) 4 1 q11EdgeS001G033082P04AtanH5 q11EdgeS001G033082P04AtanH4 q11EdgeS001G033082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b2092b21cd741ec5 : q11EdgeS001G033082P04AtanH3 = N3.frac (562518343332466085810741494810271539338306225679) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G033082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P04AtanH3_exact : hsum (-q11EdgeS001G033082P04AtanDown ^ 2) 3 3 = q11EdgeS001G033082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G033082P04AtanDown = N3.frac (21483255755) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21483255755 : Int) * (21483255755 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (461530277834740620025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanDown) = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P04AtanDown ^ 2) = (q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanDown) := pow_two q11EdgeS001G033082P04AtanDown
  have hBridge8 : (q11EdgeS001G033082P04AtanDown ^ 2) = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P04AtanDown ^ 2)) = N3.frac (-461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P04AtanH3 = N3.frac (562518343332466085810741494810271539338306225679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b2092b21cd741ec5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P04AtanH4 = N3.frac (826982728484544892030271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_76a6b6bc6ff15168
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-461530277834740620025 : Int) * (826982728484544892030271 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-381677568442003869762821298818362095608776775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P04AtanDown ^ 2)) * q11EdgeS001G033082P04AtanH4) = N3.frac (-381677568442003869762821298818362095608776775) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-381677568442003869762821298818362095608776775 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562518343332466085810741494810271539338306225679 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082P04AtanDown ^ 2)) * q11EdgeS001G033082P04AtanH4)) = N3.frac (562518343332466085810741494810271539338306225679) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562518343332466085810741494810271539338306225679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562518343332466085810741494810271539338306225679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082P04AtanDown ^ 2)) * q11EdgeS001G033082P04AtanH4)) = q11EdgeS001G033082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P04AtanDown ^ 2) 3 2 q11EdgeS001G033082P04AtanH4 q11EdgeS001G033082P04AtanH3 q11EdgeS001G033082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fecdba2de0ab3da7 : q11EdgeS001G033082P04AtanH2 = N3.frac (297633792408939438611437284000588055428393926089458256169778800260197133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G033082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P04AtanH2_exact : hsum (-q11EdgeS001G033082P04AtanDown ^ 2) 2 4 = q11EdgeS001G033082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G033082P04AtanDown = N3.frac (21483255755) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21483255755 : Int) * (21483255755 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (461530277834740620025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanDown) = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P04AtanDown ^ 2) = (q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanDown) := pow_two q11EdgeS001G033082P04AtanDown
  have hBridge8 : (q11EdgeS001G033082P04AtanDown ^ 2) = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P04AtanDown ^ 2)) = N3.frac (-461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P04AtanH2 = N3.frac (297633792408939438611437284000588055428393926089458256169778800260197133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fecdba2de0ab3da7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P04AtanH3 = N3.frac (562518343332466085810741494810271539338306225679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b2092b21cd741ec5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-461530277834740620025 : Int) * (562518343332466085810741494810271539338306225679 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-259619247285371086366115856857121896178946253534322300139606036621975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P04AtanDown ^ 2)) * q11EdgeS001G033082P04AtanH3) = N3.frac (-259619247285371086366115856857121896178946253534322300139606036621975) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-259619247285371086366115856857121896178946253534322300139606036621975 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297633792408939438611437284000588055428393926089458256169778800260197133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082P04AtanDown ^ 2)) * q11EdgeS001G033082P04AtanH3)) = N3.frac (297633792408939438611437284000588055428393926089458256169778800260197133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297633792408939438611437284000588055428393926089458256169778800260197133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297633792408939438611437284000588055428393926089458256169778800260197133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082P04AtanDown ^ 2)) * q11EdgeS001G033082P04AtanH3)) = q11EdgeS001G033082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P04AtanDown ^ 2) 2 3 q11EdgeS001G033082P04AtanH3 q11EdgeS001G033082P04AtanH2 q11EdgeS001G033082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0a2efa6320bc9914 : q11EdgeS001G033082P04AtanH1 = N3.frac (7501411567151559508289296986282640551868665005344082020630408425396926705472413780628007224031) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G033082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P04AtanH1_exact : hsum (-q11EdgeS001G033082P04AtanDown ^ 2) 1 5 = q11EdgeS001G033082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G033082P04AtanDown = N3.frac (21483255755) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21483255755 : Int) * (21483255755 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (461530277834740620025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanDown) = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P04AtanDown ^ 2) = (q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanDown) := pow_two q11EdgeS001G033082P04AtanDown
  have hBridge8 : (q11EdgeS001G033082P04AtanDown ^ 2) = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P04AtanDown ^ 2)) = N3.frac (-461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P04AtanH1 = N3.frac (7501411567151559508289296986282640551868665005344082020630408425396926705472413780628007224031) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0a2efa6320bc9914
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P04AtanH2 = N3.frac (297633792408939438611437284000588055428393926089458256169778800260197133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fecdba2de0ab3da7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-461530277834740620025 : Int) * (297633792408939438611437284000588055428393926089458256169778800260197133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-27473401380701066558878278078421131377562177645218361720766675416866578452878685425829477665 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P04AtanDown ^ 2)) * q11EdgeS001G033082P04AtanH2) = N3.frac (-27473401380701066558878278078421131377562177645218361720766675416866578452878685425829477665) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-27473401380701066558878278078421131377562177645218361720766675416866578452878685425829477665 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7501411567151559508289296986282640551868665005344082020630408425396926705472413780628007224031 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082P04AtanDown ^ 2)) * q11EdgeS001G033082P04AtanH2)) = N3.frac (7501411567151559508289296986282640551868665005344082020630408425396926705472413780628007224031) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7501411567151559508289296986282640551868665005344082020630408425396926705472413780628007224031 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7501411567151559508289296986282640551868665005344082020630408425396926705472413780628007224031 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082P04AtanDown ^ 2)) * q11EdgeS001G033082P04AtanH2)) = q11EdgeS001G033082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P04AtanDown ^ 2) 1 4 q11EdgeS001G033082P04AtanH2 q11EdgeS001G033082P04AtanH1 q11EdgeS001G033082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_da074e02602ba031 : q11EdgeS001G033082P04AtanH0 = N3.frac (1703137264816595684578366381596160888744919894030336940551288246991830764840262739503993022516863103121782258810343193) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G033082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P04AtanH0_exact : hsum (-q11EdgeS001G033082P04AtanDown ^ 2) 0 6 = q11EdgeS001G033082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G033082P04AtanDown = N3.frac (21483255755) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21483255755 : Int) * (21483255755 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (461530277834740620025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanDown) = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P04AtanDown ^ 2) = (q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanDown) := pow_two q11EdgeS001G033082P04AtanDown
  have hBridge8 : (q11EdgeS001G033082P04AtanDown ^ 2) = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P04AtanDown ^ 2)) = N3.frac (-461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P04AtanH0 = N3.frac (1703137264816595684578366381596160888744919894030336940551288246991830764840262739503993022516863103121782258810343193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_da074e02602ba031
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P04AtanH1 = N3.frac (7501411567151559508289296986282640551868665005344082020630408425396926705472413780628007224031) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0a2efa6320bc9914
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-461530277834740620025 : Int) * (7501411567151559508289296986282640551868665005344082020630408425396926705472413780628007224031 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-3462128564740196303469542741309384187596313121697718254222211079562059387710195102887384647839805570654816019820775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P04AtanDown ^ 2)) * q11EdgeS001G033082P04AtanH1) = N3.frac (-3462128564740196303469542741309384187596313121697718254222211079562059387710195102887384647839805570654816019820775) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-3462128564740196303469542741309384187596313121697718254222211079562059387710195102887384647839805570654816019820775 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1703137264816595684578366381596160888744919894030336940551288246991830764840262739503993022516863103121782258810343193 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082P04AtanDown ^ 2)) * q11EdgeS001G033082P04AtanH1)) = N3.frac (1703137264816595684578366381596160888744919894030336940551288246991830764840262739503993022516863103121782258810343193) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1703137264816595684578366381596160888744919894030336940551288246991830764840262739503993022516863103121782258810343193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1703137264816595684578366381596160888744919894030336940551288246991830764840262739503993022516863103121782258810343193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082P04AtanDown ^ 2)) * q11EdgeS001G033082P04AtanH1)) = q11EdgeS001G033082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P04AtanDown ^ 2) 0 5 q11EdgeS001G033082P04AtanH1 q11EdgeS001G033082P04AtanH0 q11EdgeS001G033082P04AtanH1_exact hBridge33
theorem q11EdgeS001G033082P04AtanP0_exact : (q11EdgeS001G033082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G033082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G033082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_17cb40e2ac87287d : q11EdgeS001G033082P04AtanP1 = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G033082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P04AtanP1_exact : (q11EdgeS001G033082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G033082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G033082P04AtanP1 = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_17cb40e2ac87287d
  have hBridge2 : q11EdgeS001G033082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082P04AtanDown = N3.frac (21483255755) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21483255755 : Int) * (21483255755 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (461530277834740620025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanDown) = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P04AtanDown ^ 2) = (q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanDown) := pow_two q11EdgeS001G033082P04AtanDown
  have hBridge10 : (q11EdgeS001G033082P04AtanDown ^ 2) = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (461530277834740620025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (461530277834740620025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P04AtanP0 * (q11EdgeS001G033082P04AtanDown ^ 2)) = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (461530277834740620025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (461530277834740620025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P04AtanP0 * (q11EdgeS001G033082P04AtanDown ^ 2)) = q11EdgeS001G033082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P04AtanDown ^ 2) 0 q11EdgeS001G033082P04AtanP0 q11EdgeS001G033082P04AtanP1 q11EdgeS001G033082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0784acd4ca1174dc : q11EdgeS001G033082P04AtanP2 = N3.frac (213010197358212868863371896569721431000625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G033082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P04AtanP2_exact : (q11EdgeS001G033082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G033082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G033082P04AtanP2 = N3.frac (213010197358212868863371896569721431000625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0784acd4ca1174dc
  have hBridge2 : q11EdgeS001G033082P04AtanP1 = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_17cb40e2ac87287d
  have hBridge3 : q11EdgeS001G033082P04AtanDown = N3.frac (21483255755) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21483255755 : Int) * (21483255755 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (461530277834740620025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanDown) = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P04AtanDown ^ 2) = (q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanDown) := pow_two q11EdgeS001G033082P04AtanDown
  have hBridge10 : (q11EdgeS001G033082P04AtanDown ^ 2) = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (461530277834740620025 : Int) * (461530277834740620025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (213010197358212868863371896569721431000625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P04AtanP1 * (q11EdgeS001G033082P04AtanDown ^ 2)) = N3.frac (213010197358212868863371896569721431000625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (213010197358212868863371896569721431000625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (213010197358212868863371896569721431000625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P04AtanP1 * (q11EdgeS001G033082P04AtanDown ^ 2)) = q11EdgeS001G033082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P04AtanDown ^ 2) 1 q11EdgeS001G033082P04AtanP1 q11EdgeS001G033082P04AtanP2 q11EdgeS001G033082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1dd8a52fd71e12ba : q11EdgeS001G033082P04AtanP3 = N3.frac (98310655568368917805918933758783955817324281378116968662515625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G033082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P04AtanP3_exact : (q11EdgeS001G033082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G033082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G033082P04AtanP3 = N3.frac (98310655568368917805918933758783955817324281378116968662515625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1dd8a52fd71e12ba
  have hBridge2 : q11EdgeS001G033082P04AtanP2 = N3.frac (213010197358212868863371896569721431000625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0784acd4ca1174dc
  have hBridge3 : q11EdgeS001G033082P04AtanDown = N3.frac (21483255755) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21483255755 : Int) * (21483255755 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (461530277834740620025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanDown) = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P04AtanDown ^ 2) = (q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanDown) := pow_two q11EdgeS001G033082P04AtanDown
  have hBridge10 : (q11EdgeS001G033082P04AtanDown ^ 2) = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (213010197358212868863371896569721431000625 : Int) * (461530277834740620025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (98310655568368917805918933758783955817324281378116968662515625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P04AtanP2 * (q11EdgeS001G033082P04AtanDown ^ 2)) = N3.frac (98310655568368917805918933758783955817324281378116968662515625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (98310655568368917805918933758783955817324281378116968662515625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (98310655568368917805918933758783955817324281378116968662515625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P04AtanP2 * (q11EdgeS001G033082P04AtanDown ^ 2)) = q11EdgeS001G033082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P04AtanDown ^ 2) 2 q11EdgeS001G033082P04AtanP2 q11EdgeS001G033082P04AtanP3 q11EdgeS001G033082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5c33afe893a86704 : q11EdgeS001G033082P04AtanP4 = N3.frac (45373344178584796657360486964487243692219660052243742559268075811399912788750390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G033082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P04AtanP4_exact : (q11EdgeS001G033082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G033082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G033082P04AtanP4 = N3.frac (45373344178584796657360486964487243692219660052243742559268075811399912788750390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5c33afe893a86704
  have hBridge2 : q11EdgeS001G033082P04AtanP3 = N3.frac (98310655568368917805918933758783955817324281378116968662515625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1dd8a52fd71e12ba
  have hBridge3 : q11EdgeS001G033082P04AtanDown = N3.frac (21483255755) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21483255755 : Int) * (21483255755 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (461530277834740620025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanDown) = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P04AtanDown ^ 2) = (q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanDown) := pow_two q11EdgeS001G033082P04AtanDown
  have hBridge10 : (q11EdgeS001G033082P04AtanDown ^ 2) = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (98310655568368917805918933758783955817324281378116968662515625 : Int) * (461530277834740620025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (45373344178584796657360486964487243692219660052243742559268075811399912788750390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P04AtanP3 * (q11EdgeS001G033082P04AtanDown ^ 2)) = N3.frac (45373344178584796657360486964487243692219660052243742559268075811399912788750390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45373344178584796657360486964487243692219660052243742559268075811399912788750390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (45373344178584796657360486964487243692219660052243742559268075811399912788750390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P04AtanP3 * (q11EdgeS001G033082P04AtanDown ^ 2)) = q11EdgeS001G033082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P04AtanDown ^ 2) 3 q11EdgeS001G033082P04AtanP3 q11EdgeS001G033082P04AtanP4 q11EdgeS001G033082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_615f5af4c1e6371c : q11EdgeS001G033082P04AtanP5 = N3.frac (20941172145033552121499857126378327112908654404604598275400349502842315420164478433526881040273447265625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G033082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P04AtanP5_exact : (q11EdgeS001G033082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G033082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G033082P04AtanP5 = N3.frac (20941172145033552121499857126378327112908654404604598275400349502842315420164478433526881040273447265625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_615f5af4c1e6371c
  have hBridge2 : q11EdgeS001G033082P04AtanP4 = N3.frac (45373344178584796657360486964487243692219660052243742559268075811399912788750390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5c33afe893a86704
  have hBridge3 : q11EdgeS001G033082P04AtanDown = N3.frac (21483255755) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21483255755 : Int) * (21483255755 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (461530277834740620025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanDown) = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P04AtanDown ^ 2) = (q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanDown) := pow_two q11EdgeS001G033082P04AtanDown
  have hBridge10 : (q11EdgeS001G033082P04AtanDown ^ 2) = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45373344178584796657360486964487243692219660052243742559268075811399912788750390625 : Int) * (461530277834740620025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (20941172145033552121499857126378327112908654404604598275400349502842315420164478433526881040273447265625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P04AtanP4 * (q11EdgeS001G033082P04AtanDown ^ 2)) = N3.frac (20941172145033552121499857126378327112908654404604598275400349502842315420164478433526881040273447265625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20941172145033552121499857126378327112908654404604598275400349502842315420164478433526881040273447265625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (20941172145033552121499857126378327112908654404604598275400349502842315420164478433526881040273447265625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P04AtanP4 * (q11EdgeS001G033082P04AtanDown ^ 2)) = q11EdgeS001G033082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P04AtanDown ^ 2) 4 q11EdgeS001G033082P04AtanP4 q11EdgeS001G033082P04AtanP5 q11EdgeS001G033082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_61a2dbf1f7aca97a : q11EdgeS001G033082P04AtanP6 = N3.frac (9664984998282466505325333237326758189839301100006068676407335171317359572294177990620902608546421699311073194176953369140625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G033082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P04AtanP6_exact : (q11EdgeS001G033082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G033082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G033082P04AtanP6 = N3.frac (9664984998282466505325333237326758189839301100006068676407335171317359572294177990620902608546421699311073194176953369140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_61a2dbf1f7aca97a
  have hBridge2 : q11EdgeS001G033082P04AtanP5 = N3.frac (20941172145033552121499857126378327112908654404604598275400349502842315420164478433526881040273447265625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_615f5af4c1e6371c
  have hBridge3 : q11EdgeS001G033082P04AtanDown = N3.frac (21483255755) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21483255755 : Int) * (21483255755 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (461530277834740620025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanDown) = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P04AtanDown ^ 2) = (q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanDown) := pow_two q11EdgeS001G033082P04AtanDown
  have hBridge10 : (q11EdgeS001G033082P04AtanDown ^ 2) = N3.frac (461530277834740620025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20941172145033552121499857126378327112908654404604598275400349502842315420164478433526881040273447265625 : Int) * (461530277834740620025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (9664984998282466505325333237326758189839301100006068676407335171317359572294177990620902608546421699311073194176953369140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P04AtanP5 * (q11EdgeS001G033082P04AtanDown ^ 2)) = N3.frac (9664984998282466505325333237326758189839301100006068676407335171317359572294177990620902608546421699311073194176953369140625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9664984998282466505325333237326758189839301100006068676407335171317359572294177990620902608546421699311073194176953369140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (9664984998282466505325333237326758189839301100006068676407335171317359572294177990620902608546421699311073194176953369140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P04AtanP5 * (q11EdgeS001G033082P04AtanDown ^ 2)) = q11EdgeS001G033082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P04AtanDown ^ 2) 5 q11EdgeS001G033082P04AtanP5 q11EdgeS001G033082P04AtanP6 q11EdgeS001G033082P04AtanP5_exact hBridge19
def q11EdgeS001G033082P04AtanSeries : QI := ⟨((2764581647183821083358262494341023401469052136493270588564484859969815095847691333619687817388112910180037203340059800075096318170675792687690880960365 : Rat) / (693 * 2 ^ 494)), ((2764581647216079971580344071757024030191265334885704408574255274435013773117046137846115132085605968058755264407860950567910463631046608290077788027027 : Rat) / (693 * 2 ^ 494))⟩
def q11EdgeS001G033082P04AtanShifted : QI := ⟨((2764581647183821083358262494341023401469052136493270588564484859969815095847691333619687817388112910180037203340059800075096318170675792687690880960365 : Rat) / (693 * 2 ^ 494)), ((2764581647216079971580344071757024030191265334885704408574255274435013773117046137846115132085605968058755264407860950567910463631046608290077788027027 : Rat) / (693 * 2 ^ 494))⟩
def q11EdgeS001G033082P04AtanPositive : QI := ⟨((5046062059865228868859443640253744781102094841603928695257097971555739967769845279194901093325311236375624087224598788062879319967952303326687311245700880230272027101 : Rat) / (66089630126953125 * 2 ^ 494)), ((5046062059868305316193666909792302566580056958496003333181316106458622446663838049003885569273498577226615823246607045475891001509701732797881608091789439987340457507 : Rat) / (66089630126953125 * 2 ^ 494))⟩
def q11EdgeS001G033082P04AtanValue : QI := ⟨((820675066491 : Rat) / 549755813888), ((205168766623 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_64706fc79d359107 : q11EdgeS001G033082P04AtanSeries.lo = N3.frac (2764581647183821083358262494341023401469052136493270588564484859969815095847691333619687817388112910180037203340059800075096318170675792687690880960365) (((693 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G033082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7dd4f1a9d4e897f8 : q11EdgeS001G033082P04AtanSeries.hi = N3.frac (2764581647216079971580344071757024030191265334885704408574255274435013773117046137846115132085605968058755264407860950567910463631046608290077788027027) (((693 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G033082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P04AtanSeries_exact : atser q11EdgeS001G033082P04AtanRatio = q11EdgeS001G033082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G033082P04AtanRatio q11EdgeS001G033082P04AtanDown q11EdgeS001G033082P04AtanUp q11EdgeS001G033082P04AtanH0 q11EdgeS001G033082P04AtanP6 q11EdgeS001G033082P04AtanSeries
    q11EdgeS001G033082P04AtanDown_exact q11EdgeS001G033082P04AtanUp_exact q11EdgeS001G033082P04AtanH0_exact q11EdgeS001G033082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P04AtanDown = N3.frac (21483255755) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G033082P04AtanUp = N3.frac (85933023021) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G033082P04AtanH0 = N3.frac (1703137264816595684578366381596160888744919894030336940551288246991830764840262739503993022516863103121782258810343193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_da074e02602ba031
  have hBridge7 : q11EdgeS001G033082P04AtanP6 = N3.frac (9664984998282466505325333237326758189839301100006068676407335171317359572294177990620902608546421699311073194176953369140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_61a2dbf1f7aca97a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (21483255755 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21483255755 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G033082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (21483255755 : Int) * (1703137264816595684578366381596160888744919894030336940551288246991830764840262739503993022516863103121782258810343193 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (36588933445926088260226354315924249499035215040441226222687556104851109716740626154161223946465243844688187177444204854542325715 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanH0) = N3.frac (36588933445926088260226354315924249499035215040441226222687556104851109716740626154161223946465243844688187177444204854542325715) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21483255755 : Int) * (9664984998282466505325333237326758189839301100006068676407335171317359572294177990620902608546421699311073194176953369140625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (207635344586340463666125203418092858697358547881883205427353116043417575962893237870000841988349426156381492734028265955956971435546875 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanP6) = N3.frac (207635344586340463666125203418092858697358547881883205427353116043417575962893237870000841988349426156381492734028265955956971435546875) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (207635344586340463666125203418092858697358547881883205427353116043417575962893237870000841988349426156381492734028265955956971435546875 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (15971949583564651051240400262930219899796811375529477340565624311032121227914864451538526306796109704337037902617558919688997802734375 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanP6) / (13 : Rat)) = N3.frac (15971949583564651051240400262930219899796811375529477340565624311032121227914864451538526306796109704337037902617558919688997802734375) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : ((36588933445926088260226354315924249499035215040441226222687556104851109716740626154161223946465243844688187177444204854542325715 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (15971949583564651051240400262930219899796811375529477340565624311032121227914864451538526306796109704337037902617558919688997802734375 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((693 * 2 ^ 494 : Nat) : Int) : Int) = (2764581647183821083358262494341023401469052136493270588564484859969815095847691333619687817388112910180037203340059800075096318170675792687690880960365 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanH0) - ((q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanP6) / (13 : Rat))) = N3.frac (2764581647183821083358262494341023401469052136493270588564484859969815095847691333619687817388112910180037203340059800075096318170675792687690880960365) (((693 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt37 : ((36588933445926088260226354315924249499035215040441226222687556104851109716740626154161223946465243844688187177444204854542325715 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (15971949583564651051240400262930219899796811375529477340565624311032121227914864451538526306796109704337037902617558919688997802734375 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((693 * 2 ^ 494 : Nat) : Int) : Int) = (2764581647183843220480385314947380420663816557778051706945051343825409119802986424139709707390242742577498422748110011209629346107338481638645470804115 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanH0) + ((q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanP6) / (13 : Rat))) = N3.frac (2764581647183843220480385314947380420663816557778051706945051343825409119802986424139709707390242742577498422748110011209629346107338481638645470804115) (((693 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((85933023021 : Int) * 274877906944 - (21483255755 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G033082P04AtanUp - q11EdgeS001G033082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt47 : ((2764581647183843220480385314947380420663816557778051706945051343825409119802986424139709707390242742577498422748110011209629346107338481638645470804115 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 494 : Nat) : Int)) * (((693 * 2 ^ 494 : Nat) : Int) : Int) = (2764581647216079971580344071757024030191265334885704408574255274435013773117046137846115132085605968058755264407860950567910463631046608290077788027027 : Int) * ((693 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanH0) + ((q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G033082P04AtanUp - q11EdgeS001G033082P04AtanDown)) = N3.frac (2764581647216079971580344071757024030191265334885704408574255274435013773117046137846115132085605968058755264407860950567910463631046608290077788027027) (((693 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G033082P04AtanSeries.lo = N3.frac (2764581647183821083358262494341023401469052136493270588564484859969815095847691333619687817388112910180037203340059800075096318170675792687690880960365) (((693 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_64706fc79d359107
  have hBridge52 : q11EdgeS001G033082P04AtanSeries.hi = N3.frac (2764581647216079971580344071757024030191265334885704408574255274435013773117046137846115132085605968058755264407860950567910463631046608290077788027027) (((693 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7dd4f1a9d4e897f8
  have hInt53 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt54 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (2764581647183821083358262494341023401469052136493270588564484859969815095847691333619687817388112910180037203340059800075096318170675792687690880960365 : Int) * ((693 * 2 ^ 494 : Nat) : Int) = (2764581647183821083358262494341023401469052136493270588564484859969815095847691333619687817388112910180037203340059800075096318170675792687690880960365 : Int) * ((693 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanH0) - ((q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanP6) / (13 : Rat))) = q11EdgeS001G033082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt58 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (2764581647216079971580344071757024030191265334885704408574255274435013773117046137846115132085605968058755264407860950567910463631046608290077788027027 : Int) * ((693 * 2 ^ 494 : Nat) : Int) = (2764581647216079971580344071757024030191265334885704408574255274435013773117046137846115132085605968058755264407860950567910463631046608290077788027027 : Int) * ((693 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanH0) + ((q11EdgeS001G033082P04AtanDown * q11EdgeS001G033082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G033082P04AtanUp - q11EdgeS001G033082P04AtanDown)) = q11EdgeS001G033082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_da7a0509846e48a6 : q11EdgeS001G033082P04AtanShifted.lo = N3.frac (2764581647183821083358262494341023401469052136493270588564484859969815095847691333619687817388112910180037203340059800075096318170675792687690880960365) (((693 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G033082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d6b3f41781ac6a9f : q11EdgeS001G033082P04AtanShifted.hi = N3.frac (2764581647216079971580344071757024030191265334885704408574255274435013773117046137846115132085605968058755264407860950567910463631046608290077788027027) (((693 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G033082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P04AtanShifted_exact : atanS q11EdgeS001G033082P04AtanReduced = q11EdgeS001G033082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G033082P04AtanReduced q11EdgeS001G033082P04AtanRatio q11EdgeS001G033082P04AtanIndex q11EdgeS001G033082P04AtanSeries q11EdgeS001G033082P04AtanShifted
    q11EdgeS001G033082P04AtanIndex_exact q11EdgeS001G033082P04AtanRatio_exact q11EdgeS001G033082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P04AtanSeries.lo = N3.frac (2764581647183821083358262494341023401469052136493270588564484859969815095847691333619687817388112910180037203340059800075096318170675792687690880960365) (((693 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_64706fc79d359107
  have hBridge5 : q11EdgeS001G033082P04AtanSeries.hi = N3.frac (2764581647216079971580344071757024030191265334885704408574255274435013773117046137846115132085605968058755264407860950567910463631046608290077788027027) (((693 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7dd4f1a9d4e897f8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt8 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt9 : ((0 : Int) * ((693 * 2 ^ 494 : Nat) : Int) + (2764581647183821083358262494341023401469052136493270588564484859969815095847691333619687817388112910180037203340059800075096318170675792687690880960365 : Int) * 1) * (((693 * 2 ^ 494 : Nat) : Int) : Int) = (2764581647183821083358262494341023401469052136493270588564484859969815095847691333619687817388112910180037203340059800075096318170675792687690880960365 : Int) * 1 * ((693 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G033082P04AtanSeries.lo) = N3.frac (2764581647183821083358262494341023401469052136493270588564484859969815095847691333619687817388112910180037203340059800075096318170675792687690880960365) (((693 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : ((0 : Int) * ((693 * 2 ^ 494 : Nat) : Int) + (2764581647216079971580344071757024030191265334885704408574255274435013773117046137846115132085605968058755264407860950567910463631046608290077788027027 : Int) * 1) * (((693 * 2 ^ 494 : Nat) : Int) : Int) = (2764581647216079971580344071757024030191265334885704408574255274435013773117046137846115132085605968058755264407860950567910463631046608290077788027027 : Int) * 1 * ((693 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G033082P04AtanSeries.hi) = N3.frac (2764581647216079971580344071757024030191265334885704408574255274435013773117046137846115132085605968058755264407860950567910463631046608290077788027027) (((693 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G033082P04AtanShifted.lo = N3.frac (2764581647183821083358262494341023401469052136493270588564484859969815095847691333619687817388112910180037203340059800075096318170675792687690880960365) (((693 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_da7a0509846e48a6
  have hBridge17 : q11EdgeS001G033082P04AtanShifted.hi = N3.frac (2764581647216079971580344071757024030191265334885704408574255274435013773117046137846115132085605968058755264407860950567910463631046608290077788027027) (((693 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d6b3f41781ac6a9f
  have hInt18 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : (2764581647183821083358262494341023401469052136493270588564484859969815095847691333619687817388112910180037203340059800075096318170675792687690880960365 : Int) * ((693 * 2 ^ 494 : Nat) : Int) = (2764581647183821083358262494341023401469052136493270588564484859969815095847691333619687817388112910180037203340059800075096318170675792687690880960365 : Int) * ((693 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G033082P04AtanSeries.lo) = q11EdgeS001G033082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (2764581647216079971580344071757024030191265334885704408574255274435013773117046137846115132085605968058755264407860950567910463631046608290077788027027 : Int) * ((693 * 2 ^ 494 : Nat) : Int) = (2764581647216079971580344071757024030191265334885704408574255274435013773117046137846115132085605968058755264407860950567910463631046608290077788027027 : Int) * ((693 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G033082P04AtanSeries.hi) = q11EdgeS001G033082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G033082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_719b6685076be5d6 : q11EdgeS001G033082P04AtanPositive.lo = N3.frac (5046062059865228868859443640253744781102094841603928695257097971555739967769845279194901093325311236375624087224598788062879319967952303326687311245700880230272027101) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G033082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19dc956a2d0c11c5 : q11EdgeS001G033082P04AtanPositive.hi = N3.frac (5046062059868305316193666909792302566580056958496003333181316106458622446663838049003885569273498577226615823246607045475891001509701732797881608091789439987340457507) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G033082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P04AtanPositive_exact : atanP q11EdgeS001G033082P04AtanMagnitude = q11EdgeS001G033082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G033082P04AtanMagnitude q11EdgeS001G033082P04AtanReduced q11EdgeS001G033082P04AtanShifted q11EdgeS001G033082P04AtanPositive
    q11EdgeS001G033082P04AtanReduced_exact q11EdgeS001G033082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P04AtanMagnitude = N3.frac (201650376595039961819) (15760112050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15760112050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15760112049999999999 rfl
  have hInt7 : (1 : Int) * 15760112050000000000 < (201650376595039961819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185890264545039961818 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G033082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G033082P04AtanShifted.lo = N3.frac (2764581647183821083358262494341023401469052136493270588564484859969815095847691333619687817388112910180037203340059800075096318170675792687690880960365) (((693 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_da7a0509846e48a6
  have hBridge24 : q11EdgeS001G033082P04AtanShifted.hi = N3.frac (2764581647216079971580344071757024030191265334885704408574255274435013773117046137846115132085605968058755264407860950567910463631046608290077788027027) (((693 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d6b3f41781ac6a9f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((693 * 2 ^ 494 : Nat) : Int) - (2764581647216079971580344071757024030191265334885704408574255274435013773117046137846115132085605968058755264407860950567910463631046608290077788027027 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (5046062059865228868859443640253744781102094841603928695257097971555739967769845279194901093325311236375624087224598788062879319967952303326687311245700880230272027101 : Int) * 100000000000000000000 * ((693 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082P04AtanShifted.hi) = N3.frac (5046062059865228868859443640253744781102094841603928695257097971555739967769845279194901093325311236375624087224598788062879319967952303326687311245700880230272027101) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((693 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt42 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((693 * 2 ^ 494 : Nat) : Int) - (2764581647183821083358262494341023401469052136493270588564484859969815095847691333619687817388112910180037203340059800075096318170675792687690880960365 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (5046062059868305316193666909792302566580056958496003333181316106458622446663838049003885569273498577226615823246607045475891001509701732797881608091789439987340457507 : Int) * 200000000000000000000 * ((693 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082P04AtanShifted.lo) = N3.frac (5046062059868305316193666909792302566580056958496003333181316106458622446663838049003885569273498577226615823246607045475891001509701732797881608091789439987340457507) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G033082P04AtanPositive.lo = N3.frac (5046062059865228868859443640253744781102094841603928695257097971555739967769845279194901093325311236375624087224598788062879319967952303326687311245700880230272027101) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_719b6685076be5d6
  have hBridge46 : q11EdgeS001G033082P04AtanPositive.hi = N3.frac (5046062059868305316193666909792302566580056958496003333181316106458622446663838049003885569273498577226615823246607045475891001509701732797881608091789439987340457507) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_19dc956a2d0c11c5
  have hInt47 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (5046062059865228868859443640253744781102094841603928695257097971555739967769845279194901093325311236375624087224598788062879319967952303326687311245700880230272027101 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (5046062059865228868859443640253744781102094841603928695257097971555739967769845279194901093325311236375624087224598788062879319967952303326687311245700880230272027101 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082P04AtanShifted.hi) = q11EdgeS001G033082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (5046062059868305316193666909792302566580056958496003333181316106458622446663838049003885569273498577226615823246607045475891001509701732797881608091789439987340457507 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (5046062059868305316193666909792302566580056958496003333181316106458622446663838049003885569273498577226615823246607045475891001509701732797881608091789439987340457507 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082P04AtanShifted.lo) = q11EdgeS001G033082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G033082P04AtanValue_exact : atanI q11EdgeS001G033082P04AtanArgument = q11EdgeS001G033082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G033082P04AtanArgument q11EdgeS001G033082P04AtanMagnitude q11EdgeS001G033082P04AtanPositive q11EdgeS001G033082P04AtanValue
    q11EdgeS001G033082P04AtanMagnitude_exact q11EdgeS001G033082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P04AtanArgument = N3.frac (201650376595039961819) (15760112050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15760112050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15760112049999999999 rfl
  have hInt7 : (0 : Int) * 15760112050000000000 ≤ (201650376595039961819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201650376595039961819 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G033082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082P04AtanPositive.lo = N3.frac (5046062059865228868859443640253744781102094841603928695257097971555739967769845279194901093325311236375624087224598788062879319967952303326687311245700880230272027101) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_719b6685076be5d6
  have hBridge10 : q11EdgeS001G033082P04AtanPositive.hi = N3.frac (5046062059868305316193666909792302566580056958496003333181316106458622446663838049003885569273498577226615823246607045475891001509701732797881608091789439987340457507) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_19dc956a2d0c11c5
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1641350132982 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) ≤ (5046062059865228868859443640253744781102094841603928695257097971555739967769845279194901093325311236375624087224598788062879319967952303326687311245700880230272027101 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2881696532546263430995576466971071068910051100707476759369253875345355527171248582132765106744025797579662681997389706257845141564251542298187465582414229099696357376 rfl
  have hInt13 : (5046062059865228868859443640253744781102094841603928695257097971555739967769845279194901093325311236375624087224598788062879319967952303326687311245700880230272027101 : Int) * 1099511627776 < ((1641350132982 : Int)+1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 498571819592771907047309283414341821533352825646937314920427019998992308769528878403753845479411602441837416857508402596132119600977804135029865617585770900303642623 rfl
  have hBridge14 : (rdn q11EdgeS001G033082P04AtanPositive.lo) = N3.frac (1641350132982) 1099511627776 := root129_rdn_cert (1641350132982 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1641350132984 : Int)-1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) < (5046062059868305316193666909792302566580056958496003333181316106458622446663838049003885569273498577226615823246607045475891001509701732797881608091789439987340457507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2884017796626191095909157822897599497734418432095965924246647023164962171881860860902030330191453135040556651836184291875716380991170423875545411528171266622128914431 rfl
  have hInt17 : (5046062059868305316193666909792302566580056958496003333181316106458622446663838049003885569273498577226615823246607045475891001509701732797881608091789439987340457507 : Int) * 1099511627776 ≤ (1641350132984 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 496250555512844242133727927487813392708985494258448150043033872179385664058916599634488622031984264980943447018713816978260880174058922557671919671828733377871085568 rfl
  have hBridge18 : (rup q11EdgeS001G033082P04AtanPositive.hi) = N3.frac (1641350132984) 1099511627776 := root129_rup_cert (1641350132984 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G033082P04AtanValue.lo = N3.frac (820675066491) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G033082P04AtanValue.hi = N3.frac (205168766623) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1641350132982 : Int) * 549755813888 = (820675066491 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G033082P04AtanPositive.lo) = q11EdgeS001G033082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1641350132984 : Int) * 137438953472 = (205168766623 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G033082P04AtanPositive.hi) = q11EdgeS001G033082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G033082P04 : EV := ⟨⟨((-344836645049 : Rat) / 549755813888), ((-172418322177 : Rat) / 274877906944)⟩, ⟨((1105623671259 : Rat) / 2199023255552), ((69101479559 : Rat) / 137438953472)⟩, ⟨((820675066491 : Rat) / 549755813888), ((205168766623 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G033082P04AtU_exact : edge q11EdgeS001G033082P04U q11EdgeS001G033082Y = q11EdgeS001G033082P04 := by
  refine q11Edge082_exact q11EdgeS001G033082P04U q11EdgeS001G033082Y q11EdgeS001G033082P04LogArgument q11EdgeS001G033082P04AtanArgument q11EdgeS001G033082P04LogValue q11EdgeS001G033082P04AtanValue q11EdgeS001G033082P04
    q11EdgeS001G033082P04LogArgument_exact q11EdgeS001G033082P04AtanArgument_exact q11EdgeS001G033082P04LogValue_exact q11EdgeS001G033082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P04U = N3.frac (8267665440396638434579) (5015923749837104605000) := rfl
  have hBridge5 : q11EdgeS001G033082Y = N3.frac (129232918810000000) (1003184749967420921) := rfl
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
  have hInt17 : 0 < (5015923749837104605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5015923749837104604999 rfl
  have hInt18 : (0 : Int) * 5015923749837104605000 ≤ (8267665440396638434579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8267665440396638434579 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G033082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003184749967420921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003184749967420920 rfl
  have hInt22 : (0 : Int) * 1003184749967420921 ≤ (129232918810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129232918810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G033082P04LogValue.lo = N3.frac (1105623671259) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G033082P04LogValue.hi = N3.frac (69101479559) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1105623671259 : Int) * (2199023255552 : Int) = (1105623671259 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P04LogValue.lo) = N3.frac (1105623671259) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (69101479559 : Int) * (137438953472 : Int) = (69101479559 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P04LogValue.hi) = N3.frac (69101479559) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G033082P04AtanValue.lo = N3.frac (820675066491) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G033082P04AtanValue.hi = N3.frac (205168766623) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1105623671259 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1093399584293 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1093399584293) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8267665440396638434579 : Int) * (-1093399584293 : Int) * (11030132973967385398172671016960000 : Int) = (-9039861955603287233403304876467647 : Int) * 5015923749837104605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9039861955603287233403304876467647) (11030132973967385398172671016960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4308645692956009921161199616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (129232918810000000 : Int) * (820675066491 : Int) * (4308645692956009921161199616 : Int) = (828579954978302770278984375 : Int) * 1003184749967420921 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G033082Y * q11EdgeS001G033082P04AtanValue.lo) = N3.frac (828579954978302770278984375) (4308645692956009921161199616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4308645692956009921161199616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9039861955603287233403304876467647 : Int) * 4308645692956009921161199616 + (828579954978302770278984375 : Int) * 11030132973967385398172671016960000) * (11030132973967385398172671016960000 : Int) = (-6918697270858832141489104876467647 : Int) * 11030132973967385398172671016960000 * 4308645692956009921161199616 := rfl
  have hBridge57 : ((q11EdgeS001G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P04AtanValue.lo)) = N3.frac (-6918697270858832141489104876467647) (11030132973967385398172671016960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((69101479559 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-68337473913 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P04LogValue.hi) - (1 : Rat)) = N3.frac (-68337473913) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (689383310872961587385791938560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8267665440396638434579 : Int) * (-68337473913 : Int) * (689383310872961587385791938560000 : Int) = (-564991371354516935395935569637627 : Int) * 5015923749837104605000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS001G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P04LogValue.hi) - (1 : Rat))) = N3.frac (-564991371354516935395935569637627) (689383310872961587385791938560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1077161423239002480290299904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (129232918810000000 : Int) * (205168766623 : Int) * (1077161423239002480290299904 : Int) = (207144988744828100614296875 : Int) * 1003184749967420921 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G033082Y * q11EdgeS001G033082P04AtanValue.hi) = N3.frac (207144988744828100614296875) (1077161423239002480290299904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (689383310872961587385791938560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077161423239002480290299904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (689383310872961587385791938560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-564991371354516935395935569637627 : Int) * 1077161423239002480290299904 + (207144988744828100614296875 : Int) * 689383310872961587385791938560000) * (689383310872961587385791938560000 : Int) = (-432418578557826951002785569637627 : Int) * 689383310872961587385791938560000 * 1077161423239002480290299904 := rfl
  have hBridge77 : ((q11EdgeS001G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P04AtanValue.hi)) = N3.frac (-432418578557826951002785569637627) (689383310872961587385791938560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11030132973967385398172671016960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-689673290098 : Int) * 11030132973967385398172671016960000 ≤ (-6918697270858832141489104876467647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3160774309476130081248808091516928 rfl
  have hInt80 : (-6918697270858832141489104876467647 : Int) * 1099511627776 < ((-689673290098 : Int)+1) * 11030132973967385398172671016960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7869358664491255316923862925443071 rfl
  have hBridge81 : (rdn ((q11EdgeS001G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P04AtanValue.lo))) = N3.frac (-689673290098) 1099511627776 := root129_rdn_cert (-689673290098 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (689383310872961587385791938560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-689673288708 : Int)-1) * 689383310872961587385791938560000 < (-432418578557826951002785569637627 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153894236592459024545004491112447 rfl
  have hInt84 : (-432418578557826951002785569637627 : Int) * 1099511627776 ≤ (-689673288708 : Int) * 689383310872961587385791938560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 535489074280502562840787447447552 rfl
  have hBridge85 : (rup ((q11EdgeS001G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P04AtanValue.hi))) = N3.frac (-689673288708) 1099511627776 := root129_rup_cert (-689673288708 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G033082P04.g.lo = N3.frac (-344836645049) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-689673290098 : Int) * 549755813888 = (-344836645049 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P04AtanValue.lo))) = q11EdgeS001G033082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G033082P04.g.hi = N3.frac (-172418322177) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-689673288708 : Int) * 274877906944 = (-172418322177 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G033082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P04AtanValue.hi))) = q11EdgeS001G033082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G033082P04.l.lo = N3.frac (1105623671259) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1105623671259 : Int) * 2199023255552 = (1105623671259 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P04LogValue.lo) = q11EdgeS001G033082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G033082P04.l.hi = N3.frac (69101479559) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (69101479559 : Int) * 137438953472 = (69101479559 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P04LogValue.hi) = q11EdgeS001G033082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G033082P04.a.lo = N3.frac (820675066491) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (820675066491 : Int) * 549755813888 = (820675066491 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G033082P04AtanValue.lo = q11EdgeS001G033082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G033082P04.a.hi = N3.frac (205168766623) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (205168766623 : Int) * 137438953472 = (205168766623 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G033082P04AtanValue.hi = q11EdgeS001G033082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G033082P04_exact : edge (q11EdgeS001G033082X - pinnedEdge 4) q11EdgeS001G033082Y = q11EdgeS001G033082P04 := by
  rw [q11EdgeS001G033082P04U_exact]
  exact q11EdgeS001G033082P04AtU_exact

end Li2Lean.P0.Q11Data
end
