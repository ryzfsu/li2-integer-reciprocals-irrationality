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
def q11EdgeS001G033082P06U : Rat := ((7013684502937362283329 : Rat) / 5015923749837104605000)
def q11EdgeS001G033082P06LogArgument : Rat := ((49609298989347515938969028584523756471322241 : Rat) / 25159491064179920738934272409712206025000000)
def q11EdgeS001G033082P06AtanArgument : Rat := ((7013684502937362283329 : Rat) / 646164594050000000000)
theorem q11EdgeS001G033082P06U_exact : q11EdgeS001G033082X - pinnedEdge 6 = q11EdgeS001G033082P06U := by
  have hBridge1 : q11EdgeS001G033082X = N3.frac (12029608252774466888329) (5015923749837104605000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029608252774466888329 : Int) * 32 - (32 : Int) * 5015923749837104605000) * (5015923749837104605000 : Int) = (7013684502937362283329 : Int) * 5015923749837104605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G033082X - pinnedEdge 6) = N3.frac (7013684502937362283329) (5015923749837104605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G033082P06U = N3.frac (7013684502937362283329) (5015923749837104605000) := rfl
  have hInt9 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7013684502937362283329 : Int) * 5015923749837104605000 = (7013684502937362283329 : Int) * 5015923749837104605000 := rfl
  have hBridge12 : (q11EdgeS001G033082X - pinnedEdge 6) = q11EdgeS001G033082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G033082P06LogArgument_exact : q11EdgeS001G033082P06U ^ 2 + q11EdgeS001G033082Y ^ 2 = q11EdgeS001G033082P06LogArgument := by
  have hBridge1 : q11EdgeS001G033082P06U = N3.frac (7013684502937362283329) (5015923749837104605000) := rfl
  have hInt2 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7013684502937362283329 : Int) * (7013684502937362283329 : Int) * (25159491064179920738934272409712206025000000 : Int) = (49191770306743714643566528584523756471322241 : Int) * 5015923749837104605000 * 5015923749837104605000 := rfl
  have hBridge6 : (q11EdgeS001G033082P06U * q11EdgeS001G033082P06U) = N3.frac (49191770306743714643566528584523756471322241) (25159491064179920738934272409712206025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P06U ^ 2) = (q11EdgeS001G033082P06U * q11EdgeS001G033082P06U) := pow_two q11EdgeS001G033082P06U
  have hBridge8 : (q11EdgeS001G033082P06U ^ 2) = N3.frac (49191770306743714643566528584523756471322241) (25159491064179920738934272409712206025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((49191770306743714643566528584523756471322241 : Int) * 1006379642567196829557370896388488241 + (16701147304152051816100000000000000 : Int) * 25159491064179920738934272409712206025000000) * (25159491064179920738934272409712206025000000 : Int) = (49609298989347515938969028584523756471322241 : Int) * 25159491064179920738934272409712206025000000 * 1006379642567196829557370896388488241 := rfl
  have hBridge21 : ((q11EdgeS001G033082P06U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = N3.frac (49609298989347515938969028584523756471322241) (25159491064179920738934272409712206025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G033082P06LogArgument = N3.frac (49609298989347515938969028584523756471322241) (25159491064179920738934272409712206025000000) := rfl
  have hInt23 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49609298989347515938969028584523756471322241 : Int) * 25159491064179920738934272409712206025000000 = (49609298989347515938969028584523756471322241 : Int) * 25159491064179920738934272409712206025000000 := rfl
  have hBridge26 : ((q11EdgeS001G033082P06U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = q11EdgeS001G033082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G033082P06AtanArgument_exact : q11EdgeS001G033082P06U / q11EdgeS001G033082Y = q11EdgeS001G033082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G033082P06U = N3.frac (7013684502937362283329) (5015923749837104605000) := rfl
  have hBridge2 : q11EdgeS001G033082Y = N3.frac (129232918810000000) (1003184749967420921) := rfl
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (129232918810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7013684502937362283329 : Int) * 1003184749967420921 * (646164594050000000000 : Int) = (7013684502937362283329 : Int) * 5015923749837104605000 * (129232918810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G033082P06U / q11EdgeS001G033082Y) = N3.frac (7013684502937362283329) (646164594050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G033082P06AtanArgument = N3.frac (7013684502937362283329) (646164594050000000000) := rfl
  have hInt10 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7013684502937362283329 : Int) * 646164594050000000000 = (7013684502937362283329 : Int) * 646164594050000000000 := rfl
  have hBridge13 : (q11EdgeS001G033082P06U / q11EdgeS001G033082Y) = q11EdgeS001G033082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G033082P06LogK : Int := 1
def q11EdgeS001G033082P06LogDown : Rat := ((1084004460691 : Rat) / 1099511627776)
def q11EdgeS001G033082P06LogUp : Rat := ((271001115173 : Rat) / 274877906944)
def q11EdgeS001G033082P06LogY : Rat := ((-15507167085 : Rat) / 2183516088467)
theorem q11EdgeS001G033082P06LogK_exact : logRed q11EdgeS001G033082P06LogArgument = q11EdgeS001G033082P06LogK := by
  have hBridge1 : q11EdgeS001G033082P06LogArgument = N3.frac (49609298989347515938969028584523756471322241) (25159491064179920738934272409712206025000000) := rfl
  have hInt2 : (25159491064179920738934272409712206025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11455916988032125921810792630379192515231361 : Int) * 49609298989347515938969028584523756471322241 + (-22588692657045036364843749597787982510610388 : Int) * 25159491064179920738934272409712206025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G033082P06LogArgument.num = (49609298989347515938969028584523756471322241 : Int) ∧ q11EdgeS001G033082P06LogArgument.den = (25159491064179920738934272409712206025000000 : Nat) := N3.canonical hInt2 (11455916988032125921810792630379192515231361) (-22588692657045036364843749597787982510610388) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49609298989347515938969028584523756471322241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49609298989347515938969028584523756471322241 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49609298989347515938969028584523756471322241 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (49609298989347515938969028584523756471322241 : Int) * 1 * (50318982128359841477868544819424412050000000 : Int) = (49609298989347515938969028584523756471322241 : Int) * 25159491064179920738934272409712206025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G033082P06LogArgument / pow2z (1 : Int)) = N3.frac (49609298989347515938969028584523756471322241) (50318982128359841477868544819424412050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50318982128359841477868544819424412050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50318982128359841477868544819424412049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49609298989347515938969028584523756471322241 : Int) * 3 ≤ (4 : Int) * 50318982128359841477868544819424412050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52448031545396818094567093524126378786033277 rfl
  have hBridge42 : (q11EdgeS001G033082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50318982128359841477868544819424412050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50318982128359841477868544819424412049999999 rfl
  have hInt45 : (2 : Int) * 50318982128359841477868544819424412050000000 ≤ (49609298989347515938969028584523756471322241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48189932711322864861169996114722445313966723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G033082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G033082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G033082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49609298989347515938969028584523756471322241 : Int) - (Nat.log2 25159491064179920738934272409712206025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G033082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G033082P06LogDown_exact : rdn (q11EdgeS001G033082P06LogArgument / pow2z q11EdgeS001G033082P06LogK) = q11EdgeS001G033082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G033082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G033082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P06LogArgument = N3.frac (49609298989347515938969028584523756471322241) (25159491064179920738934272409712206025000000) := rfl
  have hInt10 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50318982128359841477868544819424412050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49609298989347515938969028584523756471322241 : Int) * 1 * (50318982128359841477868544819424412050000000 : Int) = (49609298989347515938969028584523756471322241 : Int) * 25159491064179920738934272409712206025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P06LogArgument / pow2z q11EdgeS001G033082P06LogK) = N3.frac (49609298989347515938969028584523756471322241) (50318982128359841477868544819424412050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50318982128359841477868544819424412050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1084004460691 : Int) * 50318982128359841477868544819424412050000000 ≤ (49609298989347515938969028584523756471322241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30981636598797351046066914225719338392166016 rfl
  have hInt18 : (49609298989347515938969028584523756471322241 : Int) * 1099511627776 < ((1084004460691 : Int)+1) * 50318982128359841477868544819424412050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19337345529562490431801630593705073657833983 rfl
  have hBridge19 : (rdn (q11EdgeS001G033082P06LogArgument / pow2z q11EdgeS001G033082P06LogK)) = N3.frac (1084004460691) 1099511627776 := root129_rdn_cert (1084004460691 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082P06LogDown = N3.frac (1084004460691) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1084004460691 : Int) * 1099511627776 = (1084004460691 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G033082P06LogArgument / pow2z q11EdgeS001G033082P06LogK)) = q11EdgeS001G033082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082P06LogUp_exact : rup (q11EdgeS001G033082P06LogArgument / pow2z q11EdgeS001G033082P06LogK) = q11EdgeS001G033082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G033082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G033082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P06LogArgument = N3.frac (49609298989347515938969028584523756471322241) (25159491064179920738934272409712206025000000) := rfl
  have hInt10 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50318982128359841477868544819424412050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49609298989347515938969028584523756471322241 : Int) * 1 * (50318982128359841477868544819424412050000000 : Int) = (49609298989347515938969028584523756471322241 : Int) * 25159491064179920738934272409712206025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P06LogArgument / pow2z q11EdgeS001G033082P06LogK) = N3.frac (49609298989347515938969028584523756471322241) (50318982128359841477868544819424412050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50318982128359841477868544819424412050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1084004460692 : Int)-1) * 50318982128359841477868544819424412050000000 < (49609298989347515938969028584523756471322241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30981636598797351046066914225719338392166015 rfl
  have hInt18 : (49609298989347515938969028584523756471322241 : Int) * 1099511627776 ≤ (1084004460692 : Int) * 50318982128359841477868544819424412050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19337345529562490431801630593705073657833984 rfl
  have hBridge19 : (rup (q11EdgeS001G033082P06LogArgument / pow2z q11EdgeS001G033082P06LogK)) = N3.frac (1084004460692) 1099511627776 := root129_rup_cert (1084004460692 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082P06LogUp = N3.frac (271001115173) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1084004460692 : Int) * 274877906944 = (271001115173 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G033082P06LogArgument / pow2z q11EdgeS001G033082P06LogK)) = q11EdgeS001G033082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082P06LogY_exact : logCoordinate q11EdgeS001G033082P06LogDown = q11EdgeS001G033082P06LogY := by
  have hBridge1 : q11EdgeS001G033082P06LogDown = N3.frac (1084004460691) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1084004460691 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-15507167085 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G033082P06LogDown - (1 : Rat)) = N3.frac (-15507167085) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1084004460691 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2183516088467 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G033082P06LogDown + (1 : Rat)) = N3.frac (2183516088467) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-15507167085 : Int) * 1099511627776 * (2183516088467 : Int) = (-15507167085 : Int) * 1099511627776 * (2183516088467 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G033082P06LogDown - (1 : Rat)) / (q11EdgeS001G033082P06LogDown + (1 : Rat))) = N3.frac (-15507167085) (2183516088467) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G033082P06LogDown = ((q11EdgeS001G033082P06LogDown - (1 : Rat)) / (q11EdgeS001G033082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G033082P06LogDown = N3.frac (-15507167085) (2183516088467) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G033082P06LogY = N3.frac (-15507167085) (2183516088467) := rfl
  have hInt23 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-15507167085 : Int) * 2183516088467 = (-15507167085 : Int) * 2183516088467 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G033082P06LogDown = q11EdgeS001G033082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G033082P06LogH0 : Rat := ((27099666669807666124343638324563506519589079959206370108460644332524372130615215624497118636505599513013335815730890284409764 : Rat) / 27099211052014854426977592263779875932081197416975973830542928773164972635053612328430854562190517955311240291515469309203939)
def q11EdgeS001G033082P06LogH1 : Rat := ((5684038330492777652708300603673041305218232450028321449149292595057021311472558273739556295275289291 : Rat) / 17051598950551385283540067739299592350873029002768862069300104911601205797676184951331844499952773953)
def q11EdgeS001G033082P06LogH2 : Rat := ((1192193388255739136709855777916590616454796408207588584898925672914744826784 : Rat) / 5960752186810476201154079042736313965237676660720167343342827530502444423295)
def q11EdgeS001G033082P06LogH3 : Rat := ((35722123477550366736965054700663000839448536148833 : Rat) / 250045054910820180717085583256382663885223562867131)
def q11EdgeS001G033082P06LogH4 : Rat := ((52447331844615524441086004 : Rat) / 472006508350828549270598811)
def q11EdgeS001G033082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082P06LogP1 : Rat := ((240472231002107397225 : Rat) / 4767742508594227770410089)
def q11EdgeS001G033082P06LogP2 : Rat := ((57826893883130902024602359073063937700625 : Rat) / 22731368628256380065189598477852969444111232987921)
def q11EdgeS001G033082P06LogP3 : Rat := ((13905762183998605510598225711401170997753332358932870005765625 : Rat) / 108377312487463203657346891686114799367957757467639406242596864190953534969)
def q11EdgeS001G033082P06LogP4 : Rat := ((3343949656170882132660518082119106134796370298659495883367160541070811212125390625 : Rat) / 516715119713678341925456598160593707602213000083904911190912270048521387808369240949449833331902241)
def q11EdgeS001G033082P06LogP5 : Rat := ((804127034178141973904866969955193517633590022808735631116084330290971978939989061417166309555166015625 : Rat) / 2463564641092259493361599296707261448371017946997815802776629888469542966823055666220986778380956177755567299228679028109449)
def q11EdgeS001G033082P06LogP6 : Rat := ((193370221917925666980021638574798494288564966517556559684532635063983570704705362505552895546328280200844657220742431640625 : Rat) / 11745641862005247660204025264876591396757238828392241653427795406460642937740186818719093143838721561992120293122210914290730370850726949157105830961)
theorem q11EdgeS001G033082P06LogH6_exact : hsum (q11EdgeS001G033082P06LogY ^ 2) 6 0 = q11EdgeS001G033082P06LogH6 := by
  have hBridge1 : q11EdgeS001G033082P06LogY = N3.frac (-15507167085) (2183516088467) := rfl
  have hInt2 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15507167085 : Int) * (-15507167085 : Int) * (4767742508594227770410089 : Int) = (240472231002107397225 : Int) * 2183516088467 * 2183516088467 := rfl
  have hBridge6 : (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogY) = N3.frac (240472231002107397225) (4767742508594227770410089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P06LogY ^ 2) = (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogY) := pow_two q11EdgeS001G033082P06LogY
  have hBridge8 : (q11EdgeS001G033082P06LogY ^ 2) = N3.frac (240472231002107397225) (4767742508594227770410089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G033082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G033082P06LogH5_exact : hsum (q11EdgeS001G033082P06LogY ^ 2) 5 1 = q11EdgeS001G033082P06LogH5 := by
  have hBridge1 : q11EdgeS001G033082P06LogY = N3.frac (-15507167085) (2183516088467) := rfl
  have hInt2 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15507167085 : Int) * (-15507167085 : Int) * (4767742508594227770410089 : Int) = (240472231002107397225 : Int) * 2183516088467 * 2183516088467 := rfl
  have hBridge6 : (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogY) = N3.frac (240472231002107397225) (4767742508594227770410089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P06LogY ^ 2) = (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogY) := pow_two q11EdgeS001G033082P06LogY
  have hBridge8 : (q11EdgeS001G033082P06LogY ^ 2) = N3.frac (240472231002107397225) (4767742508594227770410089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (240472231002107397225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4767742508594227770410089 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G033082P06LogY ^ 2) * q11EdgeS001G033082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082P06LogY ^ 2) * q11EdgeS001G033082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082P06LogY ^ 2) * q11EdgeS001G033082P06LogH6)) = q11EdgeS001G033082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P06LogY ^ 2) 5 0 q11EdgeS001G033082P06LogH6 q11EdgeS001G033082P06LogH5 q11EdgeS001G033082P06LogH6_exact hBridge32
theorem q11EdgeS001G033082P06LogH4_exact : hsum (q11EdgeS001G033082P06LogY ^ 2) 4 2 = q11EdgeS001G033082P06LogH4 := by
  have hBridge1 : q11EdgeS001G033082P06LogY = N3.frac (-15507167085) (2183516088467) := rfl
  have hInt2 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15507167085 : Int) * (-15507167085 : Int) * (4767742508594227770410089 : Int) = (240472231002107397225 : Int) * 2183516088467 * 2183516088467 := rfl
  have hBridge6 : (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogY) = N3.frac (240472231002107397225) (4767742508594227770410089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P06LogY ^ 2) = (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogY) := pow_two q11EdgeS001G033082P06LogY
  have hBridge8 : (q11EdgeS001G033082P06LogY ^ 2) = N3.frac (240472231002107397225) (4767742508594227770410089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P06LogH4 = N3.frac (52447331844615524441086004) (472006508350828549270598811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52445167594536505474510979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (240472231002107397225 : Int) * (1 : Int) * (52445167594536505474510979 : Int) = (240472231002107397225 : Int) * 4767742508594227770410089 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G033082P06LogY ^ 2) * q11EdgeS001G033082P06LogH5) = N3.frac (240472231002107397225) (52445167594536505474510979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52445167594536505474510979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (472006508350828549270598811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52445167594536505474510979 + (240472231002107397225 : Int) * 9) * (472006508350828549270598811 : Int) = (52447331844615524441086004 : Int) * 9 * 52445167594536505474510979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082P06LogY ^ 2) * q11EdgeS001G033082P06LogH5)) = N3.frac (52447331844615524441086004) (472006508350828549270598811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (472006508350828549270598811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (472006508350828549270598811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52447331844615524441086004 : Int) * 472006508350828549270598811 = (52447331844615524441086004 : Int) * 472006508350828549270598811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082P06LogY ^ 2) * q11EdgeS001G033082P06LogH5)) = q11EdgeS001G033082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P06LogY ^ 2) 4 1 q11EdgeS001G033082P06LogH5 q11EdgeS001G033082P06LogH4 q11EdgeS001G033082P06LogH5_exact hBridge32
theorem q11EdgeS001G033082P06LogH3_exact : hsum (q11EdgeS001G033082P06LogY ^ 2) 3 3 = q11EdgeS001G033082P06LogH3 := by
  have hBridge1 : q11EdgeS001G033082P06LogY = N3.frac (-15507167085) (2183516088467) := rfl
  have hInt2 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15507167085 : Int) * (-15507167085 : Int) * (4767742508594227770410089 : Int) = (240472231002107397225 : Int) * 2183516088467 * 2183516088467 := rfl
  have hBridge6 : (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogY) = N3.frac (240472231002107397225) (4767742508594227770410089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P06LogY ^ 2) = (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogY) := pow_two q11EdgeS001G033082P06LogY
  have hBridge8 : (q11EdgeS001G033082P06LogY ^ 2) = N3.frac (240472231002107397225) (4767742508594227770410089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P06LogH3 = N3.frac (35722123477550366736965054700663000839448536148833) (250045054910820180717085583256382663885223562867131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P06LogH4 = N3.frac (52447331844615524441086004) (472006508350828549270598811) := rfl
  have hInt19 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (472006508350828549270598811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (250045054910820180717085583256382663885223562867131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (240472231002107397225 : Int) * (52447331844615524441086004 : Int) * (250045054910820180717085583256382663885223562867131 : Int) = (1401347433198063095685664036905998702312882100 : Int) * 4767742508594227770410089 * 472006508350828549270598811 := rfl
  have hBridge23 : ((q11EdgeS001G033082P06LogY ^ 2) * q11EdgeS001G033082P06LogH4) = N3.frac (1401347433198063095685664036905998702312882100) (250045054910820180717085583256382663885223562867131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (250045054910820180717085583256382663885223562867131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (250045054910820180717085583256382663885223562867131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 250045054910820180717085583256382663885223562867131 + (1401347433198063095685664036905998702312882100 : Int) * 7) * (250045054910820180717085583256382663885223562867131 : Int) = (35722123477550366736965054700663000839448536148833 : Int) * 7 * 250045054910820180717085583256382663885223562867131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082P06LogY ^ 2) * q11EdgeS001G033082P06LogH4)) = N3.frac (35722123477550366736965054700663000839448536148833) (250045054910820180717085583256382663885223562867131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (250045054910820180717085583256382663885223562867131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (250045054910820180717085583256382663885223562867131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35722123477550366736965054700663000839448536148833 : Int) * 250045054910820180717085583256382663885223562867131 = (35722123477550366736965054700663000839448536148833 : Int) * 250045054910820180717085583256382663885223562867131 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082P06LogY ^ 2) * q11EdgeS001G033082P06LogH4)) = q11EdgeS001G033082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P06LogY ^ 2) 3 2 q11EdgeS001G033082P06LogH4 q11EdgeS001G033082P06LogH3 q11EdgeS001G033082P06LogH4_exact hBridge32
theorem q11EdgeS001G033082P06LogH2_exact : hsum (q11EdgeS001G033082P06LogY ^ 2) 2 4 = q11EdgeS001G033082P06LogH2 := by
  have hBridge1 : q11EdgeS001G033082P06LogY = N3.frac (-15507167085) (2183516088467) := rfl
  have hInt2 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15507167085 : Int) * (-15507167085 : Int) * (4767742508594227770410089 : Int) = (240472231002107397225 : Int) * 2183516088467 * 2183516088467 := rfl
  have hBridge6 : (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogY) = N3.frac (240472231002107397225) (4767742508594227770410089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P06LogY ^ 2) = (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogY) := pow_two q11EdgeS001G033082P06LogY
  have hBridge8 : (q11EdgeS001G033082P06LogY ^ 2) = N3.frac (240472231002107397225) (4767742508594227770410089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P06LogH2 = N3.frac (1192193388255739136709855777916590616454796408207588584898925672914744826784) (5960752186810476201154079042736313965237676660720167343342827530502444423295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P06LogH3 = N3.frac (35722123477550366736965054700663000839448536148833) (250045054910820180717085583256382663885223562867131) := rfl
  have hInt19 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (250045054910820180717085583256382663885223562867131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1192150437362095240230815808547262793047535332144033468668565506100488884659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (240472231002107397225 : Int) * (35722123477550366736965054700663000839448536148833 : Int) * (1192150437362095240230815808547262793047535332144033468668565506100488884659 : Int) = (8590178728779295807993873865564681452215212711023246072033362851188425 : Int) * 4767742508594227770410089 * 250045054910820180717085583256382663885223562867131 := rfl
  have hBridge23 : ((q11EdgeS001G033082P06LogY ^ 2) * q11EdgeS001G033082P06LogH3) = N3.frac (8590178728779295807993873865564681452215212711023246072033362851188425) (1192150437362095240230815808547262793047535332144033468668565506100488884659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1192150437362095240230815808547262793047535332144033468668565506100488884659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5960752186810476201154079042736313965237676660720167343342827530502444423295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1192150437362095240230815808547262793047535332144033468668565506100488884659 + (8590178728779295807993873865564681452215212711023246072033362851188425 : Int) * 5) * (5960752186810476201154079042736313965237676660720167343342827530502444423295 : Int) = (1192193388255739136709855777916590616454796408207588584898925672914744826784 : Int) * 5 * 1192150437362095240230815808547262793047535332144033468668565506100488884659 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082P06LogY ^ 2) * q11EdgeS001G033082P06LogH3)) = N3.frac (1192193388255739136709855777916590616454796408207588584898925672914744826784) (5960752186810476201154079042736313965237676660720167343342827530502444423295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5960752186810476201154079042736313965237676660720167343342827530502444423295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5960752186810476201154079042736313965237676660720167343342827530502444423295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1192193388255739136709855777916590616454796408207588584898925672914744826784 : Int) * 5960752186810476201154079042736313965237676660720167343342827530502444423295 = (1192193388255739136709855777916590616454796408207588584898925672914744826784 : Int) * 5960752186810476201154079042736313965237676660720167343342827530502444423295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082P06LogY ^ 2) * q11EdgeS001G033082P06LogH3)) = q11EdgeS001G033082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P06LogY ^ 2) 2 3 q11EdgeS001G033082P06LogH3 q11EdgeS001G033082P06LogH2 q11EdgeS001G033082P06LogH3_exact hBridge32
theorem q11EdgeS001G033082P06LogH1_exact : hsum (q11EdgeS001G033082P06LogY ^ 2) 1 5 = q11EdgeS001G033082P06LogH1 := by
  have hBridge1 : q11EdgeS001G033082P06LogY = N3.frac (-15507167085) (2183516088467) := rfl
  have hInt2 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15507167085 : Int) * (-15507167085 : Int) * (4767742508594227770410089 : Int) = (240472231002107397225 : Int) * 2183516088467 * 2183516088467 := rfl
  have hBridge6 : (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogY) = N3.frac (240472231002107397225) (4767742508594227770410089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P06LogY ^ 2) = (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogY) := pow_two q11EdgeS001G033082P06LogY
  have hBridge8 : (q11EdgeS001G033082P06LogY ^ 2) = N3.frac (240472231002107397225) (4767742508594227770410089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P06LogH1 = N3.frac (5684038330492777652708300603673041305218232450028321449149292595057021311472558273739556295275289291) (17051598950551385283540067739299592350873029002768862069300104911601205797676184951331844499952773953) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P06LogH2 = N3.frac (1192193388255739136709855777916590616454796408207588584898925672914744826784) (5960752186810476201154079042736313965237676660720167343342827530502444423295) := rfl
  have hInt19 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5960752186810476201154079042736313965237676660720167343342827530502444423295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5683866316850461761180022579766530783624343000922954023100034970533735265892061650443948166650924651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (240472231002107397225 : Int) * (1192193388255739136709855777916590616454796408207588584898925672914744826784 : Int) * (5683866316850461761180022579766530783624343000922954023100034970533735265892061650443948166650924651 : Int) = (57337880771963842759341302170173864629816368455808683085874841095348526832207765202709541454880 : Int) * 4767742508594227770410089 * 5960752186810476201154079042736313965237676660720167343342827530502444423295 := rfl
  have hBridge23 : ((q11EdgeS001G033082P06LogY ^ 2) * q11EdgeS001G033082P06LogH2) = N3.frac (57337880771963842759341302170173864629816368455808683085874841095348526832207765202709541454880) (5683866316850461761180022579766530783624343000922954023100034970533735265892061650443948166650924651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5683866316850461761180022579766530783624343000922954023100034970533735265892061650443948166650924651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17051598950551385283540067739299592350873029002768862069300104911601205797676184951331844499952773953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5683866316850461761180022579766530783624343000922954023100034970533735265892061650443948166650924651 + (57337880771963842759341302170173864629816368455808683085874841095348526832207765202709541454880 : Int) * 3) * (17051598950551385283540067739299592350873029002768862069300104911601205797676184951331844499952773953 : Int) = (5684038330492777652708300603673041305218232450028321449149292595057021311472558273739556295275289291 : Int) * 3 * 5683866316850461761180022579766530783624343000922954023100034970533735265892061650443948166650924651 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082P06LogY ^ 2) * q11EdgeS001G033082P06LogH2)) = N3.frac (5684038330492777652708300603673041305218232450028321449149292595057021311472558273739556295275289291) (17051598950551385283540067739299592350873029002768862069300104911601205797676184951331844499952773953) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17051598950551385283540067739299592350873029002768862069300104911601205797676184951331844499952773953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17051598950551385283540067739299592350873029002768862069300104911601205797676184951331844499952773953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5684038330492777652708300603673041305218232450028321449149292595057021311472558273739556295275289291 : Int) * 17051598950551385283540067739299592350873029002768862069300104911601205797676184951331844499952773953 = (5684038330492777652708300603673041305218232450028321449149292595057021311472558273739556295275289291 : Int) * 17051598950551385283540067739299592350873029002768862069300104911601205797676184951331844499952773953 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082P06LogY ^ 2) * q11EdgeS001G033082P06LogH2)) = q11EdgeS001G033082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P06LogY ^ 2) 1 4 q11EdgeS001G033082P06LogH2 q11EdgeS001G033082P06LogH1 q11EdgeS001G033082P06LogH2_exact hBridge32
theorem q11EdgeS001G033082P06LogH0_exact : hsum (q11EdgeS001G033082P06LogY ^ 2) 0 6 = q11EdgeS001G033082P06LogH0 := by
  have hBridge1 : q11EdgeS001G033082P06LogY = N3.frac (-15507167085) (2183516088467) := rfl
  have hInt2 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15507167085 : Int) * (-15507167085 : Int) * (4767742508594227770410089 : Int) = (240472231002107397225 : Int) * 2183516088467 * 2183516088467 := rfl
  have hBridge6 : (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogY) = N3.frac (240472231002107397225) (4767742508594227770410089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P06LogY ^ 2) = (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogY) := pow_two q11EdgeS001G033082P06LogY
  have hBridge8 : (q11EdgeS001G033082P06LogY ^ 2) = N3.frac (240472231002107397225) (4767742508594227770410089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P06LogH0 = N3.frac (27099666669807666124343638324563506519589079959206370108460644332524372130615215624497118636505599513013335815730890284409764) (27099211052014854426977592263779875932081197416975973830542928773164972635053612328430854562190517955311240291515469309203939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P06LogH1 = N3.frac (5684038330492777652708300603673041305218232450028321449149292595057021311472558273739556295275289291) (17051598950551385283540067739299592350873029002768862069300104911601205797676184951331844499952773953) := rfl
  have hInt19 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17051598950551385283540067739299592350873029002768862069300104911601205797676184951331844499952773953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27099211052014854426977592263779875932081197416975973830542928773164972635053612328430854562190517955311240291515469309203939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (240472231002107397225 : Int) * (5684038330492777652708300603673041305218232450028321449149292595057021311472558273739556295275289291 : Int) * (27099211052014854426977592263779875932081197416975973830542928773164972635053612328430854562190517955311240291515469309203939 : Int) = (455617792811697366046060783630587507882542230396277917715559359399495561603296066264074315081557702095524215420975205825 : Int) * 4767742508594227770410089 * 17051598950551385283540067739299592350873029002768862069300104911601205797676184951331844499952773953 := rfl
  have hBridge23 : ((q11EdgeS001G033082P06LogY ^ 2) * q11EdgeS001G033082P06LogH1) = N3.frac (455617792811697366046060783630587507882542230396277917715559359399495561603296066264074315081557702095524215420975205825) (27099211052014854426977592263779875932081197416975973830542928773164972635053612328430854562190517955311240291515469309203939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27099211052014854426977592263779875932081197416975973830542928773164972635053612328430854562190517955311240291515469309203939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27099211052014854426977592263779875932081197416975973830542928773164972635053612328430854562190517955311240291515469309203939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27099211052014854426977592263779875932081197416975973830542928773164972635053612328430854562190517955311240291515469309203939 + (455617792811697366046060783630587507882542230396277917715559359399495561603296066264074315081557702095524215420975205825 : Int) * 1) * (27099211052014854426977592263779875932081197416975973830542928773164972635053612328430854562190517955311240291515469309203939 : Int) = (27099666669807666124343638324563506519589079959206370108460644332524372130615215624497118636505599513013335815730890284409764 : Int) * 1 * 27099211052014854426977592263779875932081197416975973830542928773164972635053612328430854562190517955311240291515469309203939 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082P06LogY ^ 2) * q11EdgeS001G033082P06LogH1)) = N3.frac (27099666669807666124343638324563506519589079959206370108460644332524372130615215624497118636505599513013335815730890284409764) (27099211052014854426977592263779875932081197416975973830542928773164972635053612328430854562190517955311240291515469309203939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27099211052014854426977592263779875932081197416975973830542928773164972635053612328430854562190517955311240291515469309203939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27099211052014854426977592263779875932081197416975973830542928773164972635053612328430854562190517955311240291515469309203939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27099666669807666124343638324563506519589079959206370108460644332524372130615215624497118636505599513013335815730890284409764 : Int) * 27099211052014854426977592263779875932081197416975973830542928773164972635053612328430854562190517955311240291515469309203939 = (27099666669807666124343638324563506519589079959206370108460644332524372130615215624497118636505599513013335815730890284409764 : Int) * 27099211052014854426977592263779875932081197416975973830542928773164972635053612328430854562190517955311240291515469309203939 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082P06LogY ^ 2) * q11EdgeS001G033082P06LogH1)) = q11EdgeS001G033082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P06LogY ^ 2) 0 5 q11EdgeS001G033082P06LogH1 q11EdgeS001G033082P06LogH0 q11EdgeS001G033082P06LogH1_exact hBridge32
theorem q11EdgeS001G033082P06LogP0_exact : (q11EdgeS001G033082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G033082P06LogP0 := by
  have hBridge1 : q11EdgeS001G033082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G033082P06LogP1_exact : (q11EdgeS001G033082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G033082P06LogP1 := by
  have hBridge1 : q11EdgeS001G033082P06LogP1 = N3.frac (240472231002107397225) (4767742508594227770410089) := rfl
  have hBridge2 : q11EdgeS001G033082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082P06LogY = N3.frac (-15507167085) (2183516088467) := rfl
  have hInt4 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15507167085 : Int) * (-15507167085 : Int) * (4767742508594227770410089 : Int) = (240472231002107397225 : Int) * 2183516088467 * 2183516088467 := rfl
  have hBridge8 : (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogY) = N3.frac (240472231002107397225) (4767742508594227770410089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P06LogY ^ 2) = (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogY) := pow_two q11EdgeS001G033082P06LogY
  have hBridge10 : (q11EdgeS001G033082P06LogY ^ 2) = N3.frac (240472231002107397225) (4767742508594227770410089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (240472231002107397225 : Int) * (4767742508594227770410089 : Int) = (240472231002107397225 : Int) * 1 * 4767742508594227770410089 := rfl
  have hBridge15 : (q11EdgeS001G033082P06LogP0 * (q11EdgeS001G033082P06LogY ^ 2)) = N3.frac (240472231002107397225) (4767742508594227770410089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (240472231002107397225 : Int) * 4767742508594227770410089 = (240472231002107397225 : Int) * 4767742508594227770410089 := rfl
  have hBridge19 : (q11EdgeS001G033082P06LogP0 * (q11EdgeS001G033082P06LogY ^ 2)) = q11EdgeS001G033082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P06LogY ^ 2) 0 q11EdgeS001G033082P06LogP0 q11EdgeS001G033082P06LogP1 q11EdgeS001G033082P06LogP0_exact hBridge19
theorem q11EdgeS001G033082P06LogP2_exact : (q11EdgeS001G033082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G033082P06LogP2 := by
  have hBridge1 : q11EdgeS001G033082P06LogP2 = N3.frac (57826893883130902024602359073063937700625) (22731368628256380065189598477852969444111232987921) := rfl
  have hBridge2 : q11EdgeS001G033082P06LogP1 = N3.frac (240472231002107397225) (4767742508594227770410089) := rfl
  have hBridge3 : q11EdgeS001G033082P06LogY = N3.frac (-15507167085) (2183516088467) := rfl
  have hInt4 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15507167085 : Int) * (-15507167085 : Int) * (4767742508594227770410089 : Int) = (240472231002107397225 : Int) * 2183516088467 * 2183516088467 := rfl
  have hBridge8 : (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogY) = N3.frac (240472231002107397225) (4767742508594227770410089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P06LogY ^ 2) = (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogY) := pow_two q11EdgeS001G033082P06LogY
  have hBridge10 : (q11EdgeS001G033082P06LogY ^ 2) = N3.frac (240472231002107397225) (4767742508594227770410089) := hBridge9.trans hBridge8
  have hInt11 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22731368628256380065189598477852969444111232987921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (240472231002107397225 : Int) * (240472231002107397225 : Int) * (22731368628256380065189598477852969444111232987921 : Int) = (57826893883130902024602359073063937700625 : Int) * 4767742508594227770410089 * 4767742508594227770410089 := rfl
  have hBridge15 : (q11EdgeS001G033082P06LogP1 * (q11EdgeS001G033082P06LogY ^ 2)) = N3.frac (57826893883130902024602359073063937700625) (22731368628256380065189598477852969444111232987921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22731368628256380065189598477852969444111232987921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22731368628256380065189598477852969444111232987921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57826893883130902024602359073063937700625 : Int) * 22731368628256380065189598477852969444111232987921 = (57826893883130902024602359073063937700625 : Int) * 22731368628256380065189598477852969444111232987921 := rfl
  have hBridge19 : (q11EdgeS001G033082P06LogP1 * (q11EdgeS001G033082P06LogY ^ 2)) = q11EdgeS001G033082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P06LogY ^ 2) 1 q11EdgeS001G033082P06LogP1 q11EdgeS001G033082P06LogP2 q11EdgeS001G033082P06LogP1_exact hBridge19
theorem q11EdgeS001G033082P06LogP3_exact : (q11EdgeS001G033082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G033082P06LogP3 := by
  have hBridge1 : q11EdgeS001G033082P06LogP3 = N3.frac (13905762183998605510598225711401170997753332358932870005765625) (108377312487463203657346891686114799367957757467639406242596864190953534969) := rfl
  have hBridge2 : q11EdgeS001G033082P06LogP2 = N3.frac (57826893883130902024602359073063937700625) (22731368628256380065189598477852969444111232987921) := rfl
  have hBridge3 : q11EdgeS001G033082P06LogY = N3.frac (-15507167085) (2183516088467) := rfl
  have hInt4 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15507167085 : Int) * (-15507167085 : Int) * (4767742508594227770410089 : Int) = (240472231002107397225 : Int) * 2183516088467 * 2183516088467 := rfl
  have hBridge8 : (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogY) = N3.frac (240472231002107397225) (4767742508594227770410089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P06LogY ^ 2) = (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogY) := pow_two q11EdgeS001G033082P06LogY
  have hBridge10 : (q11EdgeS001G033082P06LogY ^ 2) = N3.frac (240472231002107397225) (4767742508594227770410089) := hBridge9.trans hBridge8
  have hInt11 : (22731368628256380065189598477852969444111232987921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108377312487463203657346891686114799367957757467639406242596864190953534969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57826893883130902024602359073063937700625 : Int) * (240472231002107397225 : Int) * (108377312487463203657346891686114799367957757467639406242596864190953534969 : Int) = (13905762183998605510598225711401170997753332358932870005765625 : Int) * 22731368628256380065189598477852969444111232987921 * 4767742508594227770410089 := rfl
  have hBridge15 : (q11EdgeS001G033082P06LogP2 * (q11EdgeS001G033082P06LogY ^ 2)) = N3.frac (13905762183998605510598225711401170997753332358932870005765625) (108377312487463203657346891686114799367957757467639406242596864190953534969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108377312487463203657346891686114799367957757467639406242596864190953534969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108377312487463203657346891686114799367957757467639406242596864190953534969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13905762183998605510598225711401170997753332358932870005765625 : Int) * 108377312487463203657346891686114799367957757467639406242596864190953534969 = (13905762183998605510598225711401170997753332358932870005765625 : Int) * 108377312487463203657346891686114799367957757467639406242596864190953534969 := rfl
  have hBridge19 : (q11EdgeS001G033082P06LogP2 * (q11EdgeS001G033082P06LogY ^ 2)) = q11EdgeS001G033082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P06LogY ^ 2) 2 q11EdgeS001G033082P06LogP2 q11EdgeS001G033082P06LogP3 q11EdgeS001G033082P06LogP2_exact hBridge19
theorem q11EdgeS001G033082P06LogP4_exact : (q11EdgeS001G033082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G033082P06LogP4 := by
  have hBridge1 : q11EdgeS001G033082P06LogP4 = N3.frac (3343949656170882132660518082119106134796370298659495883367160541070811212125390625) (516715119713678341925456598160593707602213000083904911190912270048521387808369240949449833331902241) := rfl
  have hBridge2 : q11EdgeS001G033082P06LogP3 = N3.frac (13905762183998605510598225711401170997753332358932870005765625) (108377312487463203657346891686114799367957757467639406242596864190953534969) := rfl
  have hBridge3 : q11EdgeS001G033082P06LogY = N3.frac (-15507167085) (2183516088467) := rfl
  have hInt4 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15507167085 : Int) * (-15507167085 : Int) * (4767742508594227770410089 : Int) = (240472231002107397225 : Int) * 2183516088467 * 2183516088467 := rfl
  have hBridge8 : (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogY) = N3.frac (240472231002107397225) (4767742508594227770410089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P06LogY ^ 2) = (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogY) := pow_two q11EdgeS001G033082P06LogY
  have hBridge10 : (q11EdgeS001G033082P06LogY ^ 2) = N3.frac (240472231002107397225) (4767742508594227770410089) := hBridge9.trans hBridge8
  have hInt11 : (108377312487463203657346891686114799367957757467639406242596864190953534969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (516715119713678341925456598160593707602213000083904911190912270048521387808369240949449833331902241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13905762183998605510598225711401170997753332358932870005765625 : Int) * (240472231002107397225 : Int) * (516715119713678341925456598160593707602213000083904911190912270048521387808369240949449833331902241 : Int) = (3343949656170882132660518082119106134796370298659495883367160541070811212125390625 : Int) * 108377312487463203657346891686114799367957757467639406242596864190953534969 * 4767742508594227770410089 := rfl
  have hBridge15 : (q11EdgeS001G033082P06LogP3 * (q11EdgeS001G033082P06LogY ^ 2)) = N3.frac (3343949656170882132660518082119106134796370298659495883367160541070811212125390625) (516715119713678341925456598160593707602213000083904911190912270048521387808369240949449833331902241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (516715119713678341925456598160593707602213000083904911190912270048521387808369240949449833331902241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (516715119713678341925456598160593707602213000083904911190912270048521387808369240949449833331902241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3343949656170882132660518082119106134796370298659495883367160541070811212125390625 : Int) * 516715119713678341925456598160593707602213000083904911190912270048521387808369240949449833331902241 = (3343949656170882132660518082119106134796370298659495883367160541070811212125390625 : Int) * 516715119713678341925456598160593707602213000083904911190912270048521387808369240949449833331902241 := rfl
  have hBridge19 : (q11EdgeS001G033082P06LogP3 * (q11EdgeS001G033082P06LogY ^ 2)) = q11EdgeS001G033082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P06LogY ^ 2) 3 q11EdgeS001G033082P06LogP3 q11EdgeS001G033082P06LogP4 q11EdgeS001G033082P06LogP3_exact hBridge19
theorem q11EdgeS001G033082P06LogP5_exact : (q11EdgeS001G033082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G033082P06LogP5 := by
  have hBridge1 : q11EdgeS001G033082P06LogP5 = N3.frac (804127034178141973904866969955193517633590022808735631116084330290971978939989061417166309555166015625) (2463564641092259493361599296707261448371017946997815802776629888469542966823055666220986778380956177755567299228679028109449) := rfl
  have hBridge2 : q11EdgeS001G033082P06LogP4 = N3.frac (3343949656170882132660518082119106134796370298659495883367160541070811212125390625) (516715119713678341925456598160593707602213000083904911190912270048521387808369240949449833331902241) := rfl
  have hBridge3 : q11EdgeS001G033082P06LogY = N3.frac (-15507167085) (2183516088467) := rfl
  have hInt4 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15507167085 : Int) * (-15507167085 : Int) * (4767742508594227770410089 : Int) = (240472231002107397225 : Int) * 2183516088467 * 2183516088467 := rfl
  have hBridge8 : (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogY) = N3.frac (240472231002107397225) (4767742508594227770410089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P06LogY ^ 2) = (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogY) := pow_two q11EdgeS001G033082P06LogY
  have hBridge10 : (q11EdgeS001G033082P06LogY ^ 2) = N3.frac (240472231002107397225) (4767742508594227770410089) := hBridge9.trans hBridge8
  have hInt11 : (516715119713678341925456598160593707602213000083904911190912270048521387808369240949449833331902241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2463564641092259493361599296707261448371017946997815802776629888469542966823055666220986778380956177755567299228679028109449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3343949656170882132660518082119106134796370298659495883367160541070811212125390625 : Int) * (240472231002107397225 : Int) * (2463564641092259493361599296707261448371017946997815802776629888469542966823055666220986778380956177755567299228679028109449 : Int) = (804127034178141973904866969955193517633590022808735631116084330290971978939989061417166309555166015625 : Int) * 516715119713678341925456598160593707602213000083904911190912270048521387808369240949449833331902241 * 4767742508594227770410089 := rfl
  have hBridge15 : (q11EdgeS001G033082P06LogP4 * (q11EdgeS001G033082P06LogY ^ 2)) = N3.frac (804127034178141973904866969955193517633590022808735631116084330290971978939989061417166309555166015625) (2463564641092259493361599296707261448371017946997815802776629888469542966823055666220986778380956177755567299228679028109449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2463564641092259493361599296707261448371017946997815802776629888469542966823055666220986778380956177755567299228679028109449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2463564641092259493361599296707261448371017946997815802776629888469542966823055666220986778380956177755567299228679028109449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (804127034178141973904866969955193517633590022808735631116084330290971978939989061417166309555166015625 : Int) * 2463564641092259493361599296707261448371017946997815802776629888469542966823055666220986778380956177755567299228679028109449 = (804127034178141973904866969955193517633590022808735631116084330290971978939989061417166309555166015625 : Int) * 2463564641092259493361599296707261448371017946997815802776629888469542966823055666220986778380956177755567299228679028109449 := rfl
  have hBridge19 : (q11EdgeS001G033082P06LogP4 * (q11EdgeS001G033082P06LogY ^ 2)) = q11EdgeS001G033082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P06LogY ^ 2) 4 q11EdgeS001G033082P06LogP4 q11EdgeS001G033082P06LogP5 q11EdgeS001G033082P06LogP4_exact hBridge19
theorem q11EdgeS001G033082P06LogP6_exact : (q11EdgeS001G033082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G033082P06LogP6 := by
  have hBridge1 : q11EdgeS001G033082P06LogP6 = N3.frac (193370221917925666980021638574798494288564966517556559684532635063983570704705362505552895546328280200844657220742431640625) (11745641862005247660204025264876591396757238828392241653427795406460642937740186818719093143838721561992120293122210914290730370850726949157105830961) := rfl
  have hBridge2 : q11EdgeS001G033082P06LogP5 = N3.frac (804127034178141973904866969955193517633590022808735631116084330290971978939989061417166309555166015625) (2463564641092259493361599296707261448371017946997815802776629888469542966823055666220986778380956177755567299228679028109449) := rfl
  have hBridge3 : q11EdgeS001G033082P06LogY = N3.frac (-15507167085) (2183516088467) := rfl
  have hInt4 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15507167085 : Int) * (-15507167085 : Int) * (4767742508594227770410089 : Int) = (240472231002107397225 : Int) * 2183516088467 * 2183516088467 := rfl
  have hBridge8 : (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogY) = N3.frac (240472231002107397225) (4767742508594227770410089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P06LogY ^ 2) = (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogY) := pow_two q11EdgeS001G033082P06LogY
  have hBridge10 : (q11EdgeS001G033082P06LogY ^ 2) = N3.frac (240472231002107397225) (4767742508594227770410089) := hBridge9.trans hBridge8
  have hInt11 : (2463564641092259493361599296707261448371017946997815802776629888469542966823055666220986778380956177755567299228679028109449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11745641862005247660204025264876591396757238828392241653427795406460642937740186818719093143838721561992120293122210914290730370850726949157105830961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (804127034178141973904866969955193517633590022808735631116084330290971978939989061417166309555166015625 : Int) * (240472231002107397225 : Int) * (11745641862005247660204025264876591396757238828392241653427795406460642937740186818719093143838721561992120293122210914290730370850726949157105830961 : Int) = (193370221917925666980021638574798494288564966517556559684532635063983570704705362505552895546328280200844657220742431640625 : Int) * 2463564641092259493361599296707261448371017946997815802776629888469542966823055666220986778380956177755567299228679028109449 * 4767742508594227770410089 := rfl
  have hBridge15 : (q11EdgeS001G033082P06LogP5 * (q11EdgeS001G033082P06LogY ^ 2)) = N3.frac (193370221917925666980021638574798494288564966517556559684532635063983570704705362505552895546328280200844657220742431640625) (11745641862005247660204025264876591396757238828392241653427795406460642937740186818719093143838721561992120293122210914290730370850726949157105830961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11745641862005247660204025264876591396757238828392241653427795406460642937740186818719093143838721561992120293122210914290730370850726949157105830961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11745641862005247660204025264876591396757238828392241653427795406460642937740186818719093143838721561992120293122210914290730370850726949157105830961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (193370221917925666980021638574798494288564966517556559684532635063983570704705362505552895546328280200844657220742431640625 : Int) * 11745641862005247660204025264876591396757238828392241653427795406460642937740186818719093143838721561992120293122210914290730370850726949157105830961 = (193370221917925666980021638574798494288564966517556559684532635063983570704705362505552895546328280200844657220742431640625 : Int) * 11745641862005247660204025264876591396757238828392241653427795406460642937740186818719093143838721561992120293122210914290730370850726949157105830961 := rfl
  have hBridge19 : (q11EdgeS001G033082P06LogP5 * (q11EdgeS001G033082P06LogY ^ 2)) = q11EdgeS001G033082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P06LogY ^ 2) 5 q11EdgeS001G033082P06LogP5 q11EdgeS001G033082P06LogP6 q11EdgeS001G033082P06LogP5_exact hBridge19
def q11EdgeS001G033082P06LogPositive : QI := ⟨((746505824393 : Rat) / 1099511627776), ((746505824395 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G033082P06LogPositive_exact : logPos q11EdgeS001G033082P06LogArgument q11EdgeS001G033082P06LogK = q11EdgeS001G033082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G033082P06LogArgument q11EdgeS001G033082P06LogK q11EdgeS001G033082P06LogDown q11EdgeS001G033082P06LogUp q11EdgeS001G033082P06LogY q11EdgeS001G033082P06LogH0 q11EdgeS001G033082P06LogP6 q11EdgeS001G033082P06LogPositive
    q11EdgeS001G033082P06LogDown_exact q11EdgeS001G033082P06LogUp_exact q11EdgeS001G033082P06LogY_exact q11EdgeS001G033082P06LogH0_exact q11EdgeS001G033082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P06LogDown = N3.frac (1084004460691) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G033082P06LogUp = N3.frac (271001115173) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G033082P06LogY = N3.frac (-15507167085) (2183516088467) := rfl
  have hBridge7 : q11EdgeS001G033082P06LogH0 = N3.frac (27099666669807666124343638324563506519589079959206370108460644332524372130615215624497118636505599513013335815730890284409764) (27099211052014854426977592263779875932081197416975973830542928773164972635053612328430854562190517955311240291515469309203939) := rfl
  have hBridge8 : q11EdgeS001G033082P06LogP6 = N3.frac (193370221917925666980021638574798494288564966517556559684532635063983570704705362505552895546328280200844657220742431640625) (11745641862005247660204025264876591396757238828392241653427795406460642937740186818719093143838721561992120293122210914290730370850726949157105830961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1084004460691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1084004460690 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G033082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2183516088467 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2183516088466 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-15507167085 : Int) * 1 < (0 : Int) * 2183516088467 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15507167084 rfl
  have hBridge16 : q11EdgeS001G033082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G033082P06LogY) = N3.frac (15507167085) (2183516088467) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-15507167085) (2183516088467))
  have hInt18 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27099211052014854426977592263779875932081197416975973830542928773164972635053612328430854562190517955311240291515469309203939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59171563316837171017574530940866234375528491942553002362185250529707368163787357482213947689508401557017930108888186353654771446868871513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-15507167085 : Int) * (27099666669807666124343638324563506519589079959206370108460644332524372130615215624497118636505599513013335815730890284409764 : Int) * (59171563316837171017574530940866234375528491942553002362185250529707368163787357482213947689508401557017930108888186353654771446868871513 : Int) = (-420239058996513003404091185455815755292754688468838165268248783811213738464167592532379437797359712186392430327753687036145380953417940 : Int) * 2183516088467 * 27099211052014854426977592263779875932081197416975973830542928773164972635053612328430854562190517955311240291515469309203939 := rfl
  have hBridge22 : (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogH0) = N3.frac (-420239058996513003404091185455815755292754688468838165268248783811213738464167592532379437797359712186392430327753687036145380953417940) (59171563316837171017574530940866234375528491942553002362185250529707368163787357482213947689508401557017930108888186353654771446868871513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (59171563316837171017574530940866234375528491942553002362185250529707368163787357482213947689508401557017930108888186353654771446868871513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59171563316837171017574530940866234375528491942553002362185250529707368163787357482213947689508401557017930108888186353654771446868871513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-420239058996513003404091185455815755292754688468838165268248783811213738464167592532379437797359712186392430327753687036145380953417940 : Int) * (59171563316837171017574530940866234375528491942553002362185250529707368163787357482213947689508401557017930108888186353654771446868871513 : Int) = (-840478117993026006808182370911631510585509376937676330536497567622427476928335185064758875594719424372784860655507374072290761906835880 : Int) * 1 * 59171563316837171017574530940866234375528491942553002362185250529707368163787357482213947689508401557017930108888186353654771446868871513 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogH0)) = N3.frac (-840478117993026006808182370911631510585509376937676330536497567622427476928335185064758875594719424372784860655507374072290761906835880) (59171563316837171017574530940866234375528491942553002362185250529707368163787357482213947689508401557017930108888186353654771446868871513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11745641862005247660204025264876591396757238828392241653427795406460642937740186818719093143838721561992120293122210914290730370850726949157105830961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25646797975059948956036297185531778448119190194538361357502488468530093448196400534723346676684163106134966958713943458371071370996539623166988106678320423626787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15507167085 : Int) * (193370221917925666980021638574798494288564966517556559684532635063983570704705362505552895546328280200844657220742431640625 : Int) * (25646797975059948956036297185531778448119190194538361357502488468530093448196400534723346676684163106134966958713943458371071370996539623166988106678320423626787 : Int) = (2998624340544802474469262906294881521139195140665180156965822462072522896612777252069102991542464999335195457651604615200362548828125 : Int) * 2183516088467 * 11745641862005247660204025264876591396757238828392241653427795406460642937740186818719093143838721561992120293122210914290730370850726949157105830961 := rfl
  have hBridge32 : ((-q11EdgeS001G033082P06LogY) * q11EdgeS001G033082P06LogP6) = N3.frac (2998624340544802474469262906294881521139195140665180156965822462072522896612777252069102991542464999335195457651604615200362548828125) (25646797975059948956036297185531778448119190194538361357502488468530093448196400534723346676684163106134966958713943458371071370996539623166988106678320423626787) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2183516088467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-15507167085 : Int) * (-15507167085 : Int) * (4767742508594227770410089 : Int) = (240472231002107397225 : Int) * 2183516088467 * 2183516088467 := rfl
  have hBridge37 : (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogY) = N3.frac (240472231002107397225) (4767742508594227770410089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G033082P06LogY ^ 2) = (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogY) := pow_two q11EdgeS001G033082P06LogY
  have hBridge39 : (q11EdgeS001G033082P06LogY ^ 2) = N3.frac (240472231002107397225) (4767742508594227770410089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4767742508594227770410089 - (240472231002107397225 : Int) * 1) * (4767742508594227770410089 : Int) = (4767502036363225663012864 : Int) * 1 * 4767742508594227770410089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G033082P06LogY ^ 2)) = N3.frac (4767502036363225663012864) (4767742508594227770410089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25646797975059948956036297185531778448119190194538361357502488468530093448196400534723346676684163106134966958713943458371071370996539623166988106678320423626787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4767742508594227770410089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25645504418892432384002964685339586819078682223047187681805614729594932889083547211600521863080266607837159945938730561974053749832414111309611870660341752922112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4767502036363225663012864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2998624340544802474469262906294881521139195140665180156965822462072522896612777252069102991542464999335195457651604615200362548828125 : Int) * 4767742508594227770410089 * (25645504418892432384002964685339586819078682223047187681805614729594932889083547211600521863080266607837159945938730561974053749832414111309611870660341752922112 : Int) = (2998624340544802474469262906294881521139195140665180156965822462072522896612777252069102991542464999335195457651604615200362548828125 : Int) * 25646797975059948956036297185531778448119190194538361357502488468530093448196400534723346676684163106134966958713943458371071370996539623166988106678320423626787 * (4767502036363225663012864 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G033082P06LogY) * q11EdgeS001G033082P06LogP6) / ((1 : Rat) - (q11EdgeS001G033082P06LogY ^ 2))) = N3.frac (2998624340544802474469262906294881521139195140665180156965822462072522896612777252069102991542464999335195457651604615200362548828125) (25645504418892432384002964685339586819078682223047187681805614729594932889083547211600521863080266607837159945938730561974053749832414111309611870660341752922112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25645504418892432384002964685339586819078682223047187681805614729594932889083547211600521863080266607837159945938730561974053749832414111309611870660341752922112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12822752209446216192001482342669793409539341111523593840902807364797466444541773605800260931540133303918579972969365280987026874916207055654805935330170876461056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2998624340544802474469262906294881521139195140665180156965822462072522896612777252069102991542464999335195457651604615200362548828125 : Int) * (12822752209446216192001482342669793409539341111523593840902807364797466444541773605800260931540133303918579972969365280987026874916207055654805935330170876461056 : Int) = (2998624340544802474469262906294881521139195140665180156965822462072522896612777252069102991542464999335195457651604615200362548828125 : Int) * 1 * 25645504418892432384002964685339586819078682223047187681805614729594932889083547211600521863080266607837159945938730561974053749832414111309611870660341752922112 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G033082P06LogY) * q11EdgeS001G033082P06LogP6) / ((1 : Rat) - (q11EdgeS001G033082P06LogY ^ 2)))) = N3.frac (2998624340544802474469262906294881521139195140665180156965822462072522896612777252069102991542464999335195457651604615200362548828125) (12822752209446216192001482342669793409539341111523593840902807364797466444541773605800260931540133303918579972969365280987026874916207055654805935330170876461056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G033082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G033082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G033082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G033082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((271001115173 : Int) * 1099511627776 - (1084004460691 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G033082P06LogUp - q11EdgeS001G033082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1084004460691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1084004460691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1084004460691 : Int) = (1 : Int) * 1099511627776 * (1084004460691 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G033082P06LogUp - q11EdgeS001G033082P06LogDown) / q11EdgeS001G033082P06LogDown) = N3.frac (1) (1084004460691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (59171563316837171017574530940866234375528491942553002362185250529707368163787357482213947689508401557017930108888186353654771446868871513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12822752209446216192001482342669793409539341111523593840902807364797466444541773605800260931540133303918579972969365280987026874916207055654805935330170876461056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (141050274303908378112016305769367727504932752226759532249930881012772130889959509663802870246941466343104379702663018090857295624078277612202865288631879641071616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-840478117993026006808182370911631510585509376937676330536497567622427476928335185064758875594719424372784860655507374072290761906835880 : Int) * 12822752209446216192001482342669793409539341111523593840902807364797466444541773605800260931540133303918579972969365280987026874916207055654805935330170876461056 - (2998624340544802474469262906294881521139195140665180156965822462072522896612777252069102991542464999335195457651604615200362548828125 : Int) * 59171563316837171017574530940866234375528491942553002362185250529707368163787357482213947689508401557017930108888186353654771446868871513) * (141050274303908378112016305769367727504932752226759532249930881012772130889959509663802870246941466343104379702663018090857295624078277612202865288631879641071616 : Int) = (-2003490569525241471457390195979626368417347836417383839406115489237358256582854766410687777493490068185399466038903562639990294472700318667802384757167025489535 : Int) * 59171563316837171017574530940866234375528491942553002362185250529707368163787357482213947689508401557017930108888186353654771446868871513 * 12822752209446216192001482342669793409539341111523593840902807364797466444541773605800260931540133303918579972969365280987026874916207055654805935330170876461056 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082P06LogY) * q11EdgeS001G033082P06LogP6) / ((1 : Rat) - (q11EdgeS001G033082P06LogY ^ 2))))) = N3.frac (-2003490569525241471457390195979626368417347836417383839406115489237358256582854766410687777493490068185399466038903562639990294472700318667802384757167025489535) (141050274303908378112016305769367727504932752226759532249930881012772130889959509663802870246941466343104379702663018090857295624078277612202865288631879641071616) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G033082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (141050274303908378112016305769367727504932752226759532249930881012772130889959509663802870246941466343104379702663018090857295624078277612202865288631879641071616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (67258011962846936279304650196727622749773384202365652203526916986833634800891642410184321521254285022308530665713795705250404178656710439778740543666782208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2003490569525241471457390195979626368417347836417383839406115489237358256582854766410687777493490068185399466038903562639990294472700318667802384757167025489535 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 141050274303908378112016305769367727504932752226759532249930881012772130889959509663802870246941466343104379702663018090857295624078277612202865288631879641071616) * (67258011962846936279304650196727622749773384202365652203526916986833634800891642410184321521254285022308530665713795705250404178656710439778740543666782208000000000000000000000 : Int) = (45664362612455250398500031154836151578146514834119519146510501819907629775020394721665297044458194149932220621055831572657692944312884771587418818936950561921889623009218655861 : Int) * 141050274303908378112016305769367727504932752226759532249930881012772130889959509663802870246941466343104379702663018090857295624078277612202865288631879641071616 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082P06LogY) * q11EdgeS001G033082P06LogP6) / ((1 : Rat) - (q11EdgeS001G033082P06LogY ^ 2))))) + ((q11EdgeS001G033082P06LogK : Rat) * L2.lo)) = N3.frac (45664362612455250398500031154836151578146514834119519146510501819907629775020394721665297044458194149932220621055831572657692944312884771587418818936950561921889623009218655861) (67258011962846936279304650196727622749773384202365652203526916986833634800891642410184321521254285022308530665713795705250404178656710439778740543666782208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (59171563316837171017574530940866234375528491942553002362185250529707368163787357482213947689508401557017930108888186353654771446868871513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12822752209446216192001482342669793409539341111523593840902807364797466444541773605800260931540133303918579972969365280987026874916207055654805935330170876461056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (141050274303908378112016305769367727504932752226759532249930881012772130889959509663802870246941466343104379702663018090857295624078277612202865288631879641071616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-840478117993026006808182370911631510585509376937676330536497567622427476928335185064758875594719424372784860655507374072290761906835880 : Int) * 12822752209446216192001482342669793409539341111523593840902807364797466444541773605800260931540133303918579972969365280987026874916207055654805935330170876461056 + (2998624340544802474469262906294881521139195140665180156965822462072522896612777252069102991542464999335195457651604615200362548828125 : Int) * 59171563316837171017574530940866234375528491942553002362185250529707368163787357482213947689508401557017930108888186353654771446868871513) * (141050274303908378112016305769367727504932752226759532249930881012772130889959509663802870246941466343104379702663018090857295624078277612202865288631879641071616 : Int) = (-2003490569525241471457390130009890876431693398093599900918722024175065161948891313162593611897986342704299920518637748705760309098400250332500850349190951270785 : Int) * 59171563316837171017574530940866234375528491942553002362185250529707368163787357482213947689508401557017930108888186353654771446868871513 * 12822752209446216192001482342669793409539341111523593840902807364797466444541773605800260931540133303918579972969365280987026874916207055654805935330170876461056 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P06LogY) * q11EdgeS001G033082P06LogP6) / ((1 : Rat) - (q11EdgeS001G033082P06LogY ^ 2))))) = N3.frac (-2003490569525241471457390130009890876431693398093599900918722024175065161948891313162593611897986342704299920518637748705760309098400250332500850349190951270785) (141050274303908378112016305769367727504932752226759532249930881012772130889959509663802870246941466343104379702663018090857295624078277612202865288631879641071616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (141050274303908378112016305769367727504932752226759532249930881012772130889959509663802870246941466343104379702663018090857295624078277612202865288631879641071616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1084004460691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (141050274303908378112016305769367727504932752226759532249930881012772130889959509663802870246941466343104379702663018090857295624078277612202865288631879641071616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2003490569525241471457390130009890876431693398093599900918722024175065161948891313162593611897986342704299920518637748705760309098400250332500850349190951270785 : Int) * 1084004460691 + (1 : Int) * 141050274303908378112016305769367727504932752226759532249930881012772130889959509663802870246941466343104379702663018090857295624078277612202865288631879641071616) * (141050274303908378112016305769367727504932752226759532249930881012772130889959509663802870246941466343104379702663018090857295624078277612202865288631879641071616 : Int) = (-2003490569395121827656297554942938350795310377778174182846676120358260606112137483933180096693189001519535326852268474284876607691833474811908771117825299380609 : Int) * 141050274303908378112016305769367727504932752226759532249930881012772130889959509663802870246941466343104379702663018090857295624078277612202865288631879641071616 * 1084004460691 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P06LogY) * q11EdgeS001G033082P06LogP6) / ((1 : Rat) - (q11EdgeS001G033082P06LogY ^ 2))))) + ((q11EdgeS001G033082P06LogUp - q11EdgeS001G033082P06LogDown) / q11EdgeS001G033082P06LogDown)) = N3.frac (-2003490569395121827656297554942938350795310377778174182846676120358260606112137483933180096693189001519535326852268474284876607691833474811908771117825299380609) (141050274303908378112016305769367727504932752226759532249930881012772130889959509663802870246941466343104379702663018090857295624078277612202865288631879641071616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G033082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (141050274303908378112016305769367727504932752226759532249930881012772130889959509663802870246941466343104379702663018090857295624078277612202865288631879641071616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (67258011962846936279304650196727622749773384202365652203526916986833634800891642410184321521254285022308530665713795705250404178656710439778740543666782208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2003490569395121827656297554942938350795310377778174182846676120358260606112137483933180096693189001519535326852268474284876607691833474811908771117825299380609 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 141050274303908378112016305769367727504932752226759532249930881012772130889959509663802870246941466343104379702663018090857295624078277612202865288631879641071616) * (67258011962846936279304650196727622749773384202365652203526916986833634800891642410184321521254285022308530665713795705250404178656710439778740543666782208000000000000000000000 : Int) = (45664362612517296279743805051692743945191942997842786408046323792328254118282422540102053088698316266178285288487461018066618032472221749520706873051969408300754323941069031819 : Int) * 141050274303908378112016305769367727504932752226759532249930881012772130889959509663802870246941466343104379702663018090857295624078277612202865288631879641071616 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P06LogY) * q11EdgeS001G033082P06LogP6) / ((1 : Rat) - (q11EdgeS001G033082P06LogY ^ 2))))) + ((q11EdgeS001G033082P06LogUp - q11EdgeS001G033082P06LogDown) / q11EdgeS001G033082P06LogDown)) + ((q11EdgeS001G033082P06LogK : Rat) * L2.hi)) = N3.frac (45664362612517296279743805051692743945191942997842786408046323792328254118282422540102053088698316266178285288487461018066618032472221749520706873051969408300754323941069031819) (67258011962846936279304650196727622749773384202365652203526916986833634800891642410184321521254285022308530665713795705250404178656710439778740543666782208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (67258011962846936279304650196727622749773384202365652203526916986833634800891642410184321521254285022308530665713795705250404178656710439778740543666782208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (746505824393 : Int) * 67258011962846936279304650196727622749773384202365652203526916986833634800891642410184321521254285022308530665713795705250404178656710439778740543666782208000000000000000000000 ≤ (45664362612455250398500031154836151578146514834119519146510501819907629775020394721665297044458194149932220621055831572657692944312884771587418818936950561921889623009218655861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14879963155783923933966464564664066367589181493181898863330342114328935137840810495488977811194414522252869489018173765670374869886531026397658979749942616668987759634872795136 rfl
  have hInt115 : (45664362612455250398500031154836151578146514834119519146510501819907629775020394721665297044458194149932220621055831572657692944312884771587418818936950561921889623009218655861 : Int) * 1099511627776 < ((746505824393 : Int)+1) * 67258011962846936279304650196727622749773384202365652203526916986833634800891642410184321521254285022308530665713795705250404178656710439778740543666782208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52378048807063012345338185632063556382184202709183753340196574872504699663050831914695343710059870500055661176695621939580029308770179413381081563916839591331012240365127204863 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082P06LogY) * q11EdgeS001G033082P06LogP6) / ((1 : Rat) - (q11EdgeS001G033082P06LogY ^ 2))))) + ((q11EdgeS001G033082P06LogK : Rat) * L2.lo))) = N3.frac (746505824393) 1099511627776 := root129_rdn_cert (746505824393 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (67258011962846936279304650196727622749773384202365652203526916986833634800891642410184321521254285022308530665713795705250404178656710439778740543666782208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((746505824395 : Int)-1) * 67258011962846936279304650196727622749773384202365652203526916986833634800891642410184321521254285022308530665713795705250404178656710439778740543666782208000000000000000000000 < (45664362612517296279743805051692743945191942997842786408046323792328254118282422540102053088698316266178285288487461018066618032472221749520706873051969408300754323941069031819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15842119076075212452752417494552023652060016827157777290151075741738484676940989996767993332668586541855323532923731700936874951567961302518865347026370933115218672893028204543 rfl
  have hInt119 : (45664362612517296279743805051692743945191942997842786408046323792328254118282422540102053088698316266178285288487461018066618032472221749520706873051969408300754323941069031819 : Int) * 1099511627776 ≤ (746505824395 : Int) * 67258011962846936279304650196727622749773384202365652203526916986833634800891642410184321521254285022308530665713795705250404178656710439778740543666782208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51415892886771723826552232702175599097713367375207874913375841245095150123950652413416328188585698480453207132790064004313529227088749137259875196640411274884781327106971795456 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P06LogY) * q11EdgeS001G033082P06LogP6) / ((1 : Rat) - (q11EdgeS001G033082P06LogY ^ 2))))) + ((q11EdgeS001G033082P06LogUp - q11EdgeS001G033082P06LogDown) / q11EdgeS001G033082P06LogDown)) + ((q11EdgeS001G033082P06LogK : Rat) * L2.hi))) = N3.frac (746505824395) 1099511627776 := root129_rup_cert (746505824395 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G033082P06LogPositive.lo = N3.frac (746505824393) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G033082P06LogPositive.hi = N3.frac (746505824395) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (746505824393 : Int) * 1099511627776 = (746505824393 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082P06LogY) * q11EdgeS001G033082P06LogP6) / ((1 : Rat) - (q11EdgeS001G033082P06LogY ^ 2))))) + ((q11EdgeS001G033082P06LogK : Rat) * L2.lo))) = q11EdgeS001G033082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (746505824395 : Int) * 1099511627776 = (746505824395 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G033082P06LogY * q11EdgeS001G033082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P06LogY) * q11EdgeS001G033082P06LogP6) / ((1 : Rat) - (q11EdgeS001G033082P06LogY ^ 2))))) + ((q11EdgeS001G033082P06LogUp - q11EdgeS001G033082P06LogDown) / q11EdgeS001G033082P06LogDown)) + ((q11EdgeS001G033082P06LogK : Rat) * L2.hi))) = q11EdgeS001G033082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G033082P06LogValue : QI := ⟨((746505824393 : Rat) / 1099511627776), ((746505824395 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G033082P06LogValue_exact : logI q11EdgeS001G033082P06LogArgument = q11EdgeS001G033082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G033082P06LogArgument q11EdgeS001G033082P06LogK q11EdgeS001G033082P06LogPositive q11EdgeS001G033082P06LogValue q11EdgeS001G033082P06LogK_exact q11EdgeS001G033082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P06LogArgument = N3.frac (49609298989347515938969028584523756471322241) (25159491064179920738934272409712206025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25159491064179920738934272409712206025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25159491064179920738934272409712206024999999 rfl
  have hInt7 : (0 : Int) * 25159491064179920738934272409712206025000000 < (49609298989347515938969028584523756471322241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49609298989347515938969028584523756471322240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G033082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082P06LogPositive.lo = N3.frac (746505824393) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G033082P06LogPositive.hi = N3.frac (746505824395) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G033082P06LogValue.lo = N3.frac (746505824393) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G033082P06LogValue.hi = N3.frac (746505824395) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (746505824393 : Int) * 1099511627776 = (746505824393 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G033082P06LogPositive.lo = q11EdgeS001G033082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (746505824395 : Int) * 1099511627776 = (746505824395 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G033082P06LogPositive.hi = q11EdgeS001G033082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G033082P06AtanMagnitude : Rat := ((7013684502937362283329 : Rat) / 646164594050000000000)
def q11EdgeS001G033082P06AtanReduced : Rat := ((646164594050000000000 : Rat) / 7013684502937362283329)
def q11EdgeS001G033082P06AtanRatio : Rat := ((646164594050000000000 : Rat) / 7013684502937362283329)
def q11EdgeS001G033082P06AtanDown : Rat := ((101297040709 : Rat) / 1099511627776)
def q11EdgeS001G033082P06AtanUp : Rat := ((50648520355 : Rat) / 549755813888)
def q11EdgeS001G033082P06AtanIndex : Nat := 0
theorem q11EdgeS001G033082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G033082P06AtanArgument = q11EdgeS001G033082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G033082P06AtanArgument = N3.frac (7013684502937362283329) (646164594050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt5 : (0 : Int) * 646164594050000000000 ≤ (7013684502937362283329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7013684502937362283329 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G033082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G033082P06AtanMagnitude = N3.frac (7013684502937362283329) (646164594050000000000) := rfl
  have hInt8 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7013684502937362283329 : Int) * 646164594050000000000 = (7013684502937362283329 : Int) * 646164594050000000000 := rfl
  have hBridge11 : q11EdgeS001G033082P06AtanArgument = q11EdgeS001G033082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G033082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G033082P06AtanMagnitude = q11EdgeS001G033082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G033082P06AtanMagnitude = N3.frac (7013684502937362283329) (646164594050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt5 : (1 : Int) * 646164594050000000000 < (7013684502937362283329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6367519908887362283328 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G033082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7013684502937362283329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7013684502937362283329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 646164594050000000000 * (7013684502937362283329 : Int) = (646164594050000000000 : Int) * 1 * (7013684502937362283329 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G033082P06AtanMagnitude) = N3.frac (646164594050000000000) (7013684502937362283329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G033082P06AtanReduced = N3.frac (646164594050000000000) (7013684502937362283329) := rfl
  have hInt14 : (7013684502937362283329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7013684502937362283329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (646164594050000000000 : Int) * 7013684502937362283329 = (646164594050000000000 : Int) * 7013684502937362283329 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G033082P06AtanMagnitude) = q11EdgeS001G033082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G033082P06AtanIndex_exact : atIdx q11EdgeS001G033082P06AtanReduced = q11EdgeS001G033082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G033082P06AtanReduced = N3.frac (646164594050000000000) (7013684502937362283329) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7013684502937362283329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7013684502937362283328 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (646164594050000000000 : Int) * 8 < (1 : Int) * 7013684502937362283329 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1844367750537362283328 rfl
  have hBridge13 : q11EdgeS001G033082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G033082P06AtanIndex]
theorem q11EdgeS001G033082P06AtanRatio_exact : (q11EdgeS001G033082P06AtanReduced - (q11EdgeS001G033082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G033082P06AtanReduced * ((q11EdgeS001G033082P06AtanIndex : Rat) / 4)) = q11EdgeS001G033082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G033082P06AtanReduced = N3.frac (646164594050000000000) (7013684502937362283329) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G033082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G033082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G033082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G033082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7013684502937362283329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7013684502937362283329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((646164594050000000000 : Int) * 1 - (0 : Int) * 7013684502937362283329) * (7013684502937362283329 : Int) = (646164594050000000000 : Int) * 7013684502937362283329 * 1 := rfl
  have hBridge16 : (q11EdgeS001G033082P06AtanReduced - ((q11EdgeS001G033082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (646164594050000000000) (7013684502937362283329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7013684502937362283329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (646164594050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7013684502937362283329 * 1 := rfl
  have hBridge22 : (q11EdgeS001G033082P06AtanReduced * ((q11EdgeS001G033082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G033082P06AtanReduced * ((q11EdgeS001G033082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7013684502937362283329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7013684502937362283329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (646164594050000000000 : Int) * 1 * (7013684502937362283329 : Int) = (646164594050000000000 : Int) * 7013684502937362283329 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082P06AtanReduced - ((q11EdgeS001G033082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082P06AtanReduced * ((q11EdgeS001G033082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (646164594050000000000) (7013684502937362283329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G033082P06AtanRatio = N3.frac (646164594050000000000) (7013684502937362283329) := rfl
  have hInt35 : (7013684502937362283329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7013684502937362283329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (646164594050000000000 : Int) * 7013684502937362283329 = (646164594050000000000 : Int) * 7013684502937362283329 := rfl
  have hBridge38 : ((q11EdgeS001G033082P06AtanReduced - ((q11EdgeS001G033082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082P06AtanReduced * ((q11EdgeS001G033082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G033082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G033082P06AtanDown_exact : rdn q11EdgeS001G033082P06AtanRatio = q11EdgeS001G033082P06AtanDown := by
  have hBridge1 : q11EdgeS001G033082P06AtanRatio = N3.frac (646164594050000000000) (7013684502937362283329) := rfl
  have hInt2 : 0 < (7013684502937362283329 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (101297040709 : Int) * 7013684502937362283329 ≤ (646164594050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1005327041341094959739 rfl
  have hInt4 : (646164594050000000000 : Int) * 1099511627776 < ((101297040709 : Int)+1) * 7013684502937362283329 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6008357461596267323589 rfl
  have hBridge5 : (rdn q11EdgeS001G033082P06AtanRatio) = N3.frac (101297040709) 1099511627776 := root129_rdn_cert (101297040709 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082P06AtanDown = N3.frac (101297040709) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101297040709 : Int) * 1099511627776 = (101297040709 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G033082P06AtanRatio) = q11EdgeS001G033082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G033082P06AtanUp_exact : rup q11EdgeS001G033082P06AtanRatio = q11EdgeS001G033082P06AtanUp := by
  have hBridge1 : q11EdgeS001G033082P06AtanRatio = N3.frac (646164594050000000000) (7013684502937362283329) := rfl
  have hInt2 : 0 < (7013684502937362283329 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((101297040710 : Int)-1) * 7013684502937362283329 < (646164594050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1005327041341094959738 rfl
  have hInt4 : (646164594050000000000 : Int) * 1099511627776 ≤ (101297040710 : Int) * 7013684502937362283329 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6008357461596267323590 rfl
  have hBridge5 : (rup q11EdgeS001G033082P06AtanRatio) = N3.frac (101297040710) 1099511627776 := root129_rup_cert (101297040710 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082P06AtanUp = N3.frac (50648520355) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101297040710 : Int) * 549755813888 = (50648520355 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G033082P06AtanRatio) = q11EdgeS001G033082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G033082P06AtanH0 : Rat := ((8922309193377791930952509132741682479111688165262385933814551808063615038215382186959647511690467053003621469100625809762333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G033082P06AtanH1 : Rat := ((2454576762612502782567596850807597324158423258116952895287678354494158749271698893380803878089859547 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G033082P06AtanH2 : Rat := ((1217050364111960703541044926693167955903227648906503223335720026025015984493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G033082P06AtanH3 : Rat := ((143740118280691615939946153392398000492049813608655 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G033082P06AtanH4 : Rat := ((13205834201653313692763807 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G033082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082P06AtanP1 : Rat := ((10261090456400803222681 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G033082P06AtanP2 : Rat := ((105289977354439644182132746888383475272827761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G033082P06AtanP3 : Rat := ((1080389981786297324384987174792561132862731906420844858320641647241 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G033082P06AtanP4 : Rat := ((11085979331298413093277342829606303326206038272778703458465805729750385861733937172273121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G033082P06AtanP5 : Rat := ((113754236716242704921932941605800038160200507841994868398449002878789734796680667940801571015666623175113857401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G033082P06AtanP6 : Rat := ((1167242512744195864323557743253747349325448072479727841820505424644228718088841074414555109350987923333336083798860539501421882912081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G033082P06AtanH6_exact : hsum (-q11EdgeS001G033082P06AtanDown ^ 2) 6 0 = q11EdgeS001G033082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G033082P06AtanDown = N3.frac (101297040709) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101297040709 : Int) * (101297040709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10261090456400803222681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanDown) = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P06AtanDown ^ 2) = (q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanDown) := pow_two q11EdgeS001G033082P06AtanDown
  have hBridge8 : (q11EdgeS001G033082P06AtanDown ^ 2) = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P06AtanDown ^ 2)) = N3.frac (-10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G033082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G033082P06AtanH5_exact : hsum (-q11EdgeS001G033082P06AtanDown ^ 2) 5 1 = q11EdgeS001G033082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G033082P06AtanDown = N3.frac (101297040709) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101297040709 : Int) * (101297040709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10261090456400803222681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanDown) = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P06AtanDown ^ 2) = (q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanDown) := pow_two q11EdgeS001G033082P06AtanDown
  have hBridge8 : (q11EdgeS001G033082P06AtanDown ^ 2) = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P06AtanDown ^ 2)) = N3.frac (-10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10261090456400803222681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P06AtanDown ^ 2)) * q11EdgeS001G033082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082P06AtanDown ^ 2)) * q11EdgeS001G033082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082P06AtanDown ^ 2)) * q11EdgeS001G033082P06AtanH6)) = q11EdgeS001G033082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P06AtanDown ^ 2) 5 0 q11EdgeS001G033082P06AtanH6 q11EdgeS001G033082P06AtanH5 q11EdgeS001G033082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_67decd75189d7f61 : q11EdgeS001G033082P06AtanH4 = N3.frac (13205834201653313692763807) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G033082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P06AtanH4_exact : hsum (-q11EdgeS001G033082P06AtanDown ^ 2) 4 2 = q11EdgeS001G033082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G033082P06AtanDown = N3.frac (101297040709) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101297040709 : Int) * (101297040709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10261090456400803222681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanDown) = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P06AtanDown ^ 2) = (q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanDown) := pow_two q11EdgeS001G033082P06AtanDown
  have hBridge8 : (q11EdgeS001G033082P06AtanDown ^ 2) = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P06AtanDown ^ 2)) = N3.frac (-10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P06AtanH4 = N3.frac (13205834201653313692763807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_67decd75189d7f61
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10261090456400803222681 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10261090456400803222681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P06AtanDown ^ 2)) * q11EdgeS001G033082P06AtanH5) = N3.frac (-10261090456400803222681) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10261090456400803222681 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13205834201653313692763807 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082P06AtanDown ^ 2)) * q11EdgeS001G033082P06AtanH5)) = N3.frac (13205834201653313692763807) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13205834201653313692763807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13205834201653313692763807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082P06AtanDown ^ 2)) * q11EdgeS001G033082P06AtanH5)) = q11EdgeS001G033082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P06AtanDown ^ 2) 4 1 q11EdgeS001G033082P06AtanH5 q11EdgeS001G033082P06AtanH4 q11EdgeS001G033082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5e0d0d9a03d9ac40 : q11EdgeS001G033082P06AtanH3 = N3.frac (143740118280691615939946153392398000492049813608655) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G033082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P06AtanH3_exact : hsum (-q11EdgeS001G033082P06AtanDown ^ 2) 3 3 = q11EdgeS001G033082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G033082P06AtanDown = N3.frac (101297040709) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101297040709 : Int) * (101297040709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10261090456400803222681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanDown) = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P06AtanDown ^ 2) = (q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanDown) := pow_two q11EdgeS001G033082P06AtanDown
  have hBridge8 : (q11EdgeS001G033082P06AtanDown ^ 2) = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P06AtanDown ^ 2)) = N3.frac (-10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P06AtanH3 = N3.frac (143740118280691615939946153392398000492049813608655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5e0d0d9a03d9ac40
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P06AtanH4 = N3.frac (13205834201653313692763807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_67decd75189d7f61
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10261090456400803222681 : Int) * (13205834201653313692763807 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-135506259295396137459806435216288350555358306567 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P06AtanDown ^ 2)) * q11EdgeS001G033082P06AtanH4) = N3.frac (-135506259295396137459806435216288350555358306567) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-135506259295396137459806435216288350555358306567 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143740118280691615939946153392398000492049813608655 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082P06AtanDown ^ 2)) * q11EdgeS001G033082P06AtanH4)) = N3.frac (143740118280691615939946153392398000492049813608655) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143740118280691615939946153392398000492049813608655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143740118280691615939946153392398000492049813608655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082P06AtanDown ^ 2)) * q11EdgeS001G033082P06AtanH4)) = q11EdgeS001G033082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P06AtanDown ^ 2) 3 2 q11EdgeS001G033082P06AtanH4 q11EdgeS001G033082P06AtanH3 q11EdgeS001G033082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_aa1edc389447f4f5 : q11EdgeS001G033082P06AtanH2 = N3.frac (1217050364111960703541044926693167955903227648906503223335720026025015984493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G033082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P06AtanH2_exact : hsum (-q11EdgeS001G033082P06AtanDown ^ 2) 2 4 = q11EdgeS001G033082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G033082P06AtanDown = N3.frac (101297040709) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101297040709 : Int) * (101297040709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10261090456400803222681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanDown) = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P06AtanDown ^ 2) = (q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanDown) := pow_two q11EdgeS001G033082P06AtanDown
  have hBridge8 : (q11EdgeS001G033082P06AtanDown ^ 2) = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P06AtanDown ^ 2)) = N3.frac (-10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P06AtanH2 = N3.frac (1217050364111960703541044926693167955903227648906503223335720026025015984493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_aa1edc389447f4f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P06AtanH3 = N3.frac (143740118280691615939946153392398000492049813608655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5e0d0d9a03d9ac40
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10261090456400803222681 : Int) * (143740118280691615939946153392398000492049813608655 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1474930355891927372036048264334915113043738325660142928510614294153904055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P06AtanDown ^ 2)) * q11EdgeS001G033082P06AtanH3) = N3.frac (-1474930355891927372036048264334915113043738325660142928510614294153904055) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1474930355891927372036048264334915113043738325660142928510614294153904055 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217050364111960703541044926693167955903227648906503223335720026025015984493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082P06AtanDown ^ 2)) * q11EdgeS001G033082P06AtanH3)) = N3.frac (1217050364111960703541044926693167955903227648906503223335720026025015984493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217050364111960703541044926693167955903227648906503223335720026025015984493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217050364111960703541044926693167955903227648906503223335720026025015984493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082P06AtanDown ^ 2)) * q11EdgeS001G033082P06AtanH3)) = q11EdgeS001G033082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P06AtanDown ^ 2) 2 3 q11EdgeS001G033082P06AtanH3 q11EdgeS001G033082P06AtanH2 q11EdgeS001G033082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_db465b9f45b379be : q11EdgeS001G033082P06AtanH1 = N3.frac (2454576762612502782567596850807597324158423258116952895287678354494158749271698893380803878089859547) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G033082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P06AtanH1_exact : hsum (-q11EdgeS001G033082P06AtanDown ^ 2) 1 5 = q11EdgeS001G033082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G033082P06AtanDown = N3.frac (101297040709) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101297040709 : Int) * (101297040709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10261090456400803222681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanDown) = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P06AtanDown ^ 2) = (q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanDown) := pow_two q11EdgeS001G033082P06AtanDown
  have hBridge8 : (q11EdgeS001G033082P06AtanDown ^ 2) = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P06AtanDown ^ 2)) = N3.frac (-10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P06AtanH1 = N3.frac (2454576762612502782567596850807597324158423258116952895287678354494158749271698893380803878089859547) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_db465b9f45b379be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P06AtanH2 = N3.frac (1217050364111960703541044926693167955903227648906503223335720026025015984493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_aa1edc389447f4f5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10261090456400803222681 : Int) * (1217050364111960703541044926693167955903227648906503223335720026025015984493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-12488263876148362598653219818235368207700465204981054001154702540505034004940941895717332321885733 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P06AtanDown ^ 2)) * q11EdgeS001G033082P06AtanH2) = N3.frac (-12488263876148362598653219818235368207700465204981054001154702540505034004940941895717332321885733) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-12488263876148362598653219818235368207700465204981054001154702540505034004940941895717332321885733 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2454576762612502782567596850807597324158423258116952895287678354494158749271698893380803878089859547 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082P06AtanDown ^ 2)) * q11EdgeS001G033082P06AtanH2)) = N3.frac (2454576762612502782567596850807597324158423258116952895287678354494158749271698893380803878089859547) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2454576762612502782567596850807597324158423258116952895287678354494158749271698893380803878089859547 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2454576762612502782567596850807597324158423258116952895287678354494158749271698893380803878089859547 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082P06AtanDown ^ 2)) * q11EdgeS001G033082P06AtanH2)) = q11EdgeS001G033082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P06AtanDown ^ 2) 1 4 q11EdgeS001G033082P06AtanH2 q11EdgeS001G033082P06AtanH1 q11EdgeS001G033082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_453b9424cb4739f7 : q11EdgeS001G033082P06AtanH0 = N3.frac (8922309193377791930952509132741682479111688165262385933814551808063615038215382186959647511690467053003621469100625809762333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G033082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P06AtanH0_exact : hsum (-q11EdgeS001G033082P06AtanDown ^ 2) 0 6 = q11EdgeS001G033082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G033082P06AtanDown = N3.frac (101297040709) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101297040709 : Int) * (101297040709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10261090456400803222681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanDown) = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P06AtanDown ^ 2) = (q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanDown) := pow_two q11EdgeS001G033082P06AtanDown
  have hBridge8 : (q11EdgeS001G033082P06AtanDown ^ 2) = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P06AtanDown ^ 2)) = N3.frac (-10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P06AtanH0 = N3.frac (8922309193377791930952509132741682479111688165262385933814551808063615038215382186959647511690467053003621469100625809762333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_453b9424cb4739f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P06AtanH1 = N3.frac (2454576762612502782567596850807597324158423258116952895287678354494158749271698893380803878089859547) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_db465b9f45b379be
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10261090456400803222681 : Int) * (2454576762612502782567596850807597324158423258116952895287678354494158749271698893380803878089859547 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-25186634193346332205250798248753665440742406890873538143682862349728972072972552432073637425210532921783021784944254785507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P06AtanDown ^ 2)) * q11EdgeS001G033082P06AtanH1) = N3.frac (-25186634193346332205250798248753665440742406890873538143682862349728972072972552432073637425210532921783021784944254785507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-25186634193346332205250798248753665440742406890873538143682862349728972072972552432073637425210532921783021784944254785507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8922309193377791930952509132741682479111688165262385933814551808063615038215382186959647511690467053003621469100625809762333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082P06AtanDown ^ 2)) * q11EdgeS001G033082P06AtanH1)) = N3.frac (8922309193377791930952509132741682479111688165262385933814551808063615038215382186959647511690467053003621469100625809762333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8922309193377791930952509132741682479111688165262385933814551808063615038215382186959647511690467053003621469100625809762333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8922309193377791930952509132741682479111688165262385933814551808063615038215382186959647511690467053003621469100625809762333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082P06AtanDown ^ 2)) * q11EdgeS001G033082P06AtanH1)) = q11EdgeS001G033082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P06AtanDown ^ 2) 0 5 q11EdgeS001G033082P06AtanH1 q11EdgeS001G033082P06AtanH0 q11EdgeS001G033082P06AtanH1_exact hBridge33
theorem q11EdgeS001G033082P06AtanP0_exact : (q11EdgeS001G033082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G033082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G033082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_59a1377371101169 : q11EdgeS001G033082P06AtanP1 = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G033082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P06AtanP1_exact : (q11EdgeS001G033082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G033082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G033082P06AtanP1 = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_59a1377371101169
  have hBridge2 : q11EdgeS001G033082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082P06AtanDown = N3.frac (101297040709) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101297040709 : Int) * (101297040709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10261090456400803222681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanDown) = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P06AtanDown ^ 2) = (q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanDown) := pow_two q11EdgeS001G033082P06AtanDown
  have hBridge10 : (q11EdgeS001G033082P06AtanDown ^ 2) = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10261090456400803222681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10261090456400803222681 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P06AtanP0 * (q11EdgeS001G033082P06AtanDown ^ 2)) = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10261090456400803222681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10261090456400803222681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P06AtanP0 * (q11EdgeS001G033082P06AtanDown ^ 2)) = q11EdgeS001G033082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P06AtanDown ^ 2) 0 q11EdgeS001G033082P06AtanP0 q11EdgeS001G033082P06AtanP1 q11EdgeS001G033082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0dc744282ef57b51 : q11EdgeS001G033082P06AtanP2 = N3.frac (105289977354439644182132746888383475272827761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G033082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P06AtanP2_exact : (q11EdgeS001G033082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G033082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G033082P06AtanP2 = N3.frac (105289977354439644182132746888383475272827761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0dc744282ef57b51
  have hBridge2 : q11EdgeS001G033082P06AtanP1 = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_59a1377371101169
  have hBridge3 : q11EdgeS001G033082P06AtanDown = N3.frac (101297040709) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101297040709 : Int) * (101297040709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10261090456400803222681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanDown) = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P06AtanDown ^ 2) = (q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanDown) := pow_two q11EdgeS001G033082P06AtanDown
  have hBridge10 : (q11EdgeS001G033082P06AtanDown ^ 2) = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10261090456400803222681 : Int) * (10261090456400803222681 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (105289977354439644182132746888383475272827761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P06AtanP1 * (q11EdgeS001G033082P06AtanDown ^ 2)) = N3.frac (105289977354439644182132746888383475272827761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105289977354439644182132746888383475272827761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (105289977354439644182132746888383475272827761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P06AtanP1 * (q11EdgeS001G033082P06AtanDown ^ 2)) = q11EdgeS001G033082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P06AtanDown ^ 2) 1 q11EdgeS001G033082P06AtanP1 q11EdgeS001G033082P06AtanP2 q11EdgeS001G033082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_37d42e0de6fd2128 : q11EdgeS001G033082P06AtanP3 = N3.frac (1080389981786297324384987174792561132862731906420844858320641647241) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G033082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P06AtanP3_exact : (q11EdgeS001G033082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G033082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G033082P06AtanP3 = N3.frac (1080389981786297324384987174792561132862731906420844858320641647241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_37d42e0de6fd2128
  have hBridge2 : q11EdgeS001G033082P06AtanP2 = N3.frac (105289977354439644182132746888383475272827761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0dc744282ef57b51
  have hBridge3 : q11EdgeS001G033082P06AtanDown = N3.frac (101297040709) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101297040709 : Int) * (101297040709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10261090456400803222681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanDown) = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P06AtanDown ^ 2) = (q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanDown) := pow_two q11EdgeS001G033082P06AtanDown
  have hBridge10 : (q11EdgeS001G033082P06AtanDown ^ 2) = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (105289977354439644182132746888383475272827761 : Int) * (10261090456400803222681 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1080389981786297324384987174792561132862731906420844858320641647241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P06AtanP2 * (q11EdgeS001G033082P06AtanDown ^ 2)) = N3.frac (1080389981786297324384987174792561132862731906420844858320641647241) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1080389981786297324384987174792561132862731906420844858320641647241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1080389981786297324384987174792561132862731906420844858320641647241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P06AtanP2 * (q11EdgeS001G033082P06AtanDown ^ 2)) = q11EdgeS001G033082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P06AtanDown ^ 2) 2 q11EdgeS001G033082P06AtanP2 q11EdgeS001G033082P06AtanP3 q11EdgeS001G033082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_908e412d2a912ff2 : q11EdgeS001G033082P06AtanP4 = N3.frac (11085979331298413093277342829606303326206038272778703458465805729750385861733937172273121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G033082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P06AtanP4_exact : (q11EdgeS001G033082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G033082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G033082P06AtanP4 = N3.frac (11085979331298413093277342829606303326206038272778703458465805729750385861733937172273121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_908e412d2a912ff2
  have hBridge2 : q11EdgeS001G033082P06AtanP3 = N3.frac (1080389981786297324384987174792561132862731906420844858320641647241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_37d42e0de6fd2128
  have hBridge3 : q11EdgeS001G033082P06AtanDown = N3.frac (101297040709) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101297040709 : Int) * (101297040709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10261090456400803222681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanDown) = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P06AtanDown ^ 2) = (q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanDown) := pow_two q11EdgeS001G033082P06AtanDown
  have hBridge10 : (q11EdgeS001G033082P06AtanDown ^ 2) = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1080389981786297324384987174792561132862731906420844858320641647241 : Int) * (10261090456400803222681 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11085979331298413093277342829606303326206038272778703458465805729750385861733937172273121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P06AtanP3 * (q11EdgeS001G033082P06AtanDown ^ 2)) = N3.frac (11085979331298413093277342829606303326206038272778703458465805729750385861733937172273121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11085979331298413093277342829606303326206038272778703458465805729750385861733937172273121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11085979331298413093277342829606303326206038272778703458465805729750385861733937172273121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P06AtanP3 * (q11EdgeS001G033082P06AtanDown ^ 2)) = q11EdgeS001G033082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P06AtanDown ^ 2) 3 q11EdgeS001G033082P06AtanP3 q11EdgeS001G033082P06AtanP4 q11EdgeS001G033082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_65748e05ffc4cb9a : q11EdgeS001G033082P06AtanP5 = N3.frac (113754236716242704921932941605800038160200507841994868398449002878789734796680667940801571015666623175113857401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G033082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P06AtanP5_exact : (q11EdgeS001G033082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G033082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G033082P06AtanP5 = N3.frac (113754236716242704921932941605800038160200507841994868398449002878789734796680667940801571015666623175113857401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_65748e05ffc4cb9a
  have hBridge2 : q11EdgeS001G033082P06AtanP4 = N3.frac (11085979331298413093277342829606303326206038272778703458465805729750385861733937172273121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_908e412d2a912ff2
  have hBridge3 : q11EdgeS001G033082P06AtanDown = N3.frac (101297040709) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101297040709 : Int) * (101297040709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10261090456400803222681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanDown) = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P06AtanDown ^ 2) = (q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanDown) := pow_two q11EdgeS001G033082P06AtanDown
  have hBridge10 : (q11EdgeS001G033082P06AtanDown ^ 2) = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11085979331298413093277342829606303326206038272778703458465805729750385861733937172273121 : Int) * (10261090456400803222681 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (113754236716242704921932941605800038160200507841994868398449002878789734796680667940801571015666623175113857401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P06AtanP4 * (q11EdgeS001G033082P06AtanDown ^ 2)) = N3.frac (113754236716242704921932941605800038160200507841994868398449002878789734796680667940801571015666623175113857401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113754236716242704921932941605800038160200507841994868398449002878789734796680667940801571015666623175113857401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (113754236716242704921932941605800038160200507841994868398449002878789734796680667940801571015666623175113857401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P06AtanP4 * (q11EdgeS001G033082P06AtanDown ^ 2)) = q11EdgeS001G033082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P06AtanDown ^ 2) 4 q11EdgeS001G033082P06AtanP4 q11EdgeS001G033082P06AtanP5 q11EdgeS001G033082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_01a9cfea54a7a011 : q11EdgeS001G033082P06AtanP6 = N3.frac (1167242512744195864323557743253747349325448072479727841820505424644228718088841074414555109350987923333336083798860539501421882912081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G033082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P06AtanP6_exact : (q11EdgeS001G033082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G033082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G033082P06AtanP6 = N3.frac (1167242512744195864323557743253747349325448072479727841820505424644228718088841074414555109350987923333336083798860539501421882912081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_01a9cfea54a7a011
  have hBridge2 : q11EdgeS001G033082P06AtanP5 = N3.frac (113754236716242704921932941605800038160200507841994868398449002878789734796680667940801571015666623175113857401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_65748e05ffc4cb9a
  have hBridge3 : q11EdgeS001G033082P06AtanDown = N3.frac (101297040709) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101297040709 : Int) * (101297040709 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10261090456400803222681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanDown) = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P06AtanDown ^ 2) = (q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanDown) := pow_two q11EdgeS001G033082P06AtanDown
  have hBridge10 : (q11EdgeS001G033082P06AtanDown ^ 2) = N3.frac (10261090456400803222681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (113754236716242704921932941605800038160200507841994868398449002878789734796680667940801571015666623175113857401 : Int) * (10261090456400803222681 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1167242512744195864323557743253747349325448072479727841820505424644228718088841074414555109350987923333336083798860539501421882912081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P06AtanP5 * (q11EdgeS001G033082P06AtanDown ^ 2)) = N3.frac (1167242512744195864323557743253747349325448072479727841820505424644228718088841074414555109350987923333336083798860539501421882912081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1167242512744195864323557743253747349325448072479727841820505424644228718088841074414555109350987923333336083798860539501421882912081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1167242512744195864323557743253747349325448072479727841820505424644228718088841074414555109350987923333336083798860539501421882912081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P06AtanP5 * (q11EdgeS001G033082P06AtanDown ^ 2)) = q11EdgeS001G033082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P06AtanDown ^ 2) 5 q11EdgeS001G033082P06AtanP5 q11EdgeS001G033082P06AtanP6 q11EdgeS001G033082P06AtanP5_exact hBridge19
def q11EdgeS001G033082P06AtanSeries : QI := ⟨((14204208307390451344474943994017297629319224689535783295872636179120958959274870202765103439640827012140892636506849274879196160347974659928541424564539581608451 : Rat) / (45045 * 2 ^ 520)), ((14204208307531889898735379783200100616920657848794683545055597181507636702404346085194545976876771865790058205571501780703223369729563300391819493884799017209341 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G033082P06AtanShifted : QI := ⟨((14204208307390451344474943994017297629319224689535783295872636179120958959274870202765103439640827012140892636506849274879196160347974659928541424564539581608451 : Rat) / (45045 * 2 ^ 520)), ((14204208307531889898735379783200100616920657848794683545055597181507636702404346085194545976876771865790058205571501780703223369729563300391819493884799017209341 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G033082P06AtanPositive : QI := ⟨((4361350822736550338548621668550983045707926017269518941470752625050030238118351576150182150369201639727304042614054608965678820201291601492770632823518417730191181791888186807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4361350822739248064894322844539833854311781769508659521511926851527158566890799351012986077199041601653169546241805779255603594185211923502600792376929472840211504453496562249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G033082P06AtanValue : QI := ⟨((101631058139 : Rat) / 68719476736), ((813048465113 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_505d1f61c37129fe : q11EdgeS001G033082P06AtanSeries.lo = N3.frac (14204208307390451344474943994017297629319224689535783295872636179120958959274870202765103439640827012140892636506849274879196160347974659928541424564539581608451) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d7d753aa64db34a : q11EdgeS001G033082P06AtanSeries.hi = N3.frac (14204208307531889898735379783200100616920657848794683545055597181507636702404346085194545976876771865790058205571501780703223369729563300391819493884799017209341) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P06AtanSeries_exact : atser q11EdgeS001G033082P06AtanRatio = q11EdgeS001G033082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G033082P06AtanRatio q11EdgeS001G033082P06AtanDown q11EdgeS001G033082P06AtanUp q11EdgeS001G033082P06AtanH0 q11EdgeS001G033082P06AtanP6 q11EdgeS001G033082P06AtanSeries
    q11EdgeS001G033082P06AtanDown_exact q11EdgeS001G033082P06AtanUp_exact q11EdgeS001G033082P06AtanH0_exact q11EdgeS001G033082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P06AtanDown = N3.frac (101297040709) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G033082P06AtanUp = N3.frac (50648520355) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G033082P06AtanH0 = N3.frac (8922309193377791930952509132741682479111688165262385933814551808063615038215382186959647511690467053003621469100625809762333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_453b9424cb4739f7
  have hBridge7 : q11EdgeS001G033082P06AtanP6 = N3.frac (1167242512744195864323557743253747349325448072479727841820505424644228718088841074414555109350987923333336083798860539501421882912081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_01a9cfea54a7a011
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (101297040709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101297040709 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G033082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (101297040709 : Int) * (8922309193377791930952509132741682479111688165262385933814551808063615038215382186959647511690467053003621469100625809762333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (903803517579875142446228034765028494867728718234297427604081634158009566987808160102444862931999794475331104679912478268871135515814097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanH0) = N3.frac (903803517579875142446228034765028494867728718234297427604081634158009566987808160102444862931999794475331104679912478268871135515814097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (101297040709 : Int) * (1167242512744195864323557743253747349325448072479727841820505424644228718088841074414555109350987923333336083798860539501421882912081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (118238212330724259771852869466087015361420757087644573770132450671141768298152218993602487254050970239264316257351811437689235036728500524905429 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanP6) = N3.frac (118238212330724259771852869466087015361420757087644573770132450671141768298152218993602487254050970239264316257351811437689235036728500524905429) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (118238212330724259771852869466087015361420757087644573770132450671141768298152218993602487254050970239264316257351811437689235036728500524905429 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (118238212330724259771852869466087015361420757087644573770132450671141768298152218993602487254050970239264316257351811437689235036728500524905429 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanP6) / (13 : Rat)) = N3.frac (118238212330724259771852869466087015361420757087644573770132450671141768298152218993602487254050970239264316257351811437689235036728500524905429) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((903803517579875142446228034765028494867728718234297427604081634158009566987808160102444862931999794475331104679912478268871135515814097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (118238212330724259771852869466087015361420757087644573770132450671141768298152218993602487254050970239264316257351811437689235036728500524905429 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14204208307390451344474943994017297629319224689535783295872636179120958959274870202765103439640827012140892636506849274879196160347974659928541424564539581608451 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanH0) - ((q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanP6) / (13 : Rat))) = N3.frac (14204208307390451344474943994017297629319224689535783295872636179120958959274870202765103439640827012140892636506849274879196160347974659928541424564539581608451) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((903803517579875142446228034765028494867728718234297427604081634158009566987808160102444862931999794475331104679912478268871135515814097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (118238212330724259771852869466087015361420757087644573770132450671141768298152218993602487254050970239264316257351811437689235036728500524905429 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14204208307391270735286395913137516569704624672552237941719253556017185977158021215219409634518452677377563209730607376590859608401237846327345953073177176231421 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanH0) + ((q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanP6) / (13 : Rat))) = N3.frac (14204208307391270735286395913137516569704624672552237941719253556017185977158021215219409634518452677377563209730607376590859608401237846327345953073177176231421) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((50648520355 : Int) * 1099511627776 - (101297040709 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G033082P06AtanUp - q11EdgeS001G033082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((14204208307391270735286395913137516569704624672552237941719253556017185977158021215219409634518452677377563209730607376590859608401237846327345953073177176231421 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14204208307531889898735379783200100616920657848794683545055597181507636702404346085194545976876771865790058205571501780703223369729563300391819493884799017209341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanH0) + ((q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G033082P06AtanUp - q11EdgeS001G033082P06AtanDown)) = N3.frac (14204208307531889898735379783200100616920657848794683545055597181507636702404346085194545976876771865790058205571501780703223369729563300391819493884799017209341) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G033082P06AtanSeries.lo = N3.frac (14204208307390451344474943994017297629319224689535783295872636179120958959274870202765103439640827012140892636506849274879196160347974659928541424564539581608451) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_505d1f61c37129fe
  have hBridge52 : q11EdgeS001G033082P06AtanSeries.hi = N3.frac (14204208307531889898735379783200100616920657848794683545055597181507636702404346085194545976876771865790058205571501780703223369729563300391819493884799017209341) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d7d753aa64db34a
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (14204208307390451344474943994017297629319224689535783295872636179120958959274870202765103439640827012140892636506849274879196160347974659928541424564539581608451 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14204208307390451344474943994017297629319224689535783295872636179120958959274870202765103439640827012140892636506849274879196160347974659928541424564539581608451 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanH0) - ((q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanP6) / (13 : Rat))) = q11EdgeS001G033082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (14204208307531889898735379783200100616920657848794683545055597181507636702404346085194545976876771865790058205571501780703223369729563300391819493884799017209341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14204208307531889898735379783200100616920657848794683545055597181507636702404346085194545976876771865790058205571501780703223369729563300391819493884799017209341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanH0) + ((q11EdgeS001G033082P06AtanDown * q11EdgeS001G033082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G033082P06AtanUp - q11EdgeS001G033082P06AtanDown)) = q11EdgeS001G033082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_67ffbf8a1f8cd5cc : q11EdgeS001G033082P06AtanShifted.lo = N3.frac (14204208307390451344474943994017297629319224689535783295872636179120958959274870202765103439640827012140892636506849274879196160347974659928541424564539581608451) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_40c5dd36551dd0bb : q11EdgeS001G033082P06AtanShifted.hi = N3.frac (14204208307531889898735379783200100616920657848794683545055597181507636702404346085194545976876771865790058205571501780703223369729563300391819493884799017209341) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P06AtanShifted_exact : atanS q11EdgeS001G033082P06AtanReduced = q11EdgeS001G033082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G033082P06AtanReduced q11EdgeS001G033082P06AtanRatio q11EdgeS001G033082P06AtanIndex q11EdgeS001G033082P06AtanSeries q11EdgeS001G033082P06AtanShifted
    q11EdgeS001G033082P06AtanIndex_exact q11EdgeS001G033082P06AtanRatio_exact q11EdgeS001G033082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P06AtanSeries.lo = N3.frac (14204208307390451344474943994017297629319224689535783295872636179120958959274870202765103439640827012140892636506849274879196160347974659928541424564539581608451) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_505d1f61c37129fe
  have hBridge5 : q11EdgeS001G033082P06AtanSeries.hi = N3.frac (14204208307531889898735379783200100616920657848794683545055597181507636702404346085194545976876771865790058205571501780703223369729563300391819493884799017209341) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d7d753aa64db34a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14204208307390451344474943994017297629319224689535783295872636179120958959274870202765103439640827012140892636506849274879196160347974659928541424564539581608451 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14204208307390451344474943994017297629319224689535783295872636179120958959274870202765103439640827012140892636506849274879196160347974659928541424564539581608451 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G033082P06AtanSeries.lo) = N3.frac (14204208307390451344474943994017297629319224689535783295872636179120958959274870202765103439640827012140892636506849274879196160347974659928541424564539581608451) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14204208307531889898735379783200100616920657848794683545055597181507636702404346085194545976876771865790058205571501780703223369729563300391819493884799017209341 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14204208307531889898735379783200100616920657848794683545055597181507636702404346085194545976876771865790058205571501780703223369729563300391819493884799017209341 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G033082P06AtanSeries.hi) = N3.frac (14204208307531889898735379783200100616920657848794683545055597181507636702404346085194545976876771865790058205571501780703223369729563300391819493884799017209341) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G033082P06AtanShifted.lo = N3.frac (14204208307390451344474943994017297629319224689535783295872636179120958959274870202765103439640827012140892636506849274879196160347974659928541424564539581608451) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67ffbf8a1f8cd5cc
  have hBridge17 : q11EdgeS001G033082P06AtanShifted.hi = N3.frac (14204208307531889898735379783200100616920657848794683545055597181507636702404346085194545976876771865790058205571501780703223369729563300391819493884799017209341) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40c5dd36551dd0bb
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (14204208307390451344474943994017297629319224689535783295872636179120958959274870202765103439640827012140892636506849274879196160347974659928541424564539581608451 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14204208307390451344474943994017297629319224689535783295872636179120958959274870202765103439640827012140892636506849274879196160347974659928541424564539581608451 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G033082P06AtanSeries.lo) = q11EdgeS001G033082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (14204208307531889898735379783200100616920657848794683545055597181507636702404346085194545976876771865790058205571501780703223369729563300391819493884799017209341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14204208307531889898735379783200100616920657848794683545055597181507636702404346085194545976876771865790058205571501780703223369729563300391819493884799017209341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G033082P06AtanSeries.hi) = q11EdgeS001G033082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G033082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4c84d877210ef7b9 : q11EdgeS001G033082P06AtanPositive.lo = N3.frac (4361350822736550338548621668550983045707926017269518941470752625050030238118351576150182150369201639727304042614054608965678820201291601492770632823518417730191181791888186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef902d595d57475d : q11EdgeS001G033082P06AtanPositive.hi = N3.frac (4361350822739248064894322844539833854311781769508659521511926851527158566890799351012986077199041601653169546241805779255603594185211923502600792376929472840211504453496562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G033082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P06AtanPositive_exact : atanP q11EdgeS001G033082P06AtanMagnitude = q11EdgeS001G033082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G033082P06AtanMagnitude q11EdgeS001G033082P06AtanReduced q11EdgeS001G033082P06AtanShifted q11EdgeS001G033082P06AtanPositive
    q11EdgeS001G033082P06AtanReduced_exact q11EdgeS001G033082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P06AtanMagnitude = N3.frac (7013684502937362283329) (646164594050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt7 : (1 : Int) * 646164594050000000000 < (7013684502937362283329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6367519908887362283328 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G033082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G033082P06AtanShifted.lo = N3.frac (14204208307390451344474943994017297629319224689535783295872636179120958959274870202765103439640827012140892636506849274879196160347974659928541424564539581608451) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67ffbf8a1f8cd5cc
  have hBridge24 : q11EdgeS001G033082P06AtanShifted.hi = N3.frac (14204208307531889898735379783200100616920657848794683545055597181507636702404346085194545976876771865790058205571501780703223369729563300391819493884799017209341) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40c5dd36551dd0bb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14204208307531889898735379783200100616920657848794683545055597181507636702404346085194545976876771865790058205571501780703223369729563300391819493884799017209341 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4361350822736550338548621668550983045707926017269518941470752625050030238118351576150182150369201639727304042614054608965678820201291601492770632823518417730191181791888186807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082P06AtanShifted.hi) = N3.frac (4361350822736550338548621668550983045707926017269518941470752625050030238118351576150182150369201639727304042614054608965678820201291601492770632823518417730191181791888186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14204208307390451344474943994017297629319224689535783295872636179120958959274870202765103439640827012140892636506849274879196160347974659928541424564539581608451 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4361350822739248064894322844539833854311781769508659521511926851527158566890799351012986077199041601653169546241805779255603594185211923502600792376929472840211504453496562249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082P06AtanShifted.lo) = N3.frac (4361350822739248064894322844539833854311781769508659521511926851527158566890799351012986077199041601653169546241805779255603594185211923502600792376929472840211504453496562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G033082P06AtanPositive.lo = N3.frac (4361350822736550338548621668550983045707926017269518941470752625050030238118351576150182150369201639727304042614054608965678820201291601492770632823518417730191181791888186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c84d877210ef7b9
  have hBridge46 : q11EdgeS001G033082P06AtanPositive.hi = N3.frac (4361350822739248064894322844539833854311781769508659521511926851527158566890799351012986077199041601653169546241805779255603594185211923502600792376929472840211504453496562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef902d595d57475d
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4361350822736550338548621668550983045707926017269518941470752625050030238118351576150182150369201639727304042614054608965678820201291601492770632823518417730191181791888186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4361350822736550338548621668550983045707926017269518941470752625050030238118351576150182150369201639727304042614054608965678820201291601492770632823518417730191181791888186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082P06AtanShifted.hi) = q11EdgeS001G033082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4361350822739248064894322844539833854311781769508659521511926851527158566890799351012986077199041601653169546241805779255603594185211923502600792376929472840211504453496562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4361350822739248064894322844539833854311781769508659521511926851527158566890799351012986077199041601653169546241805779255603594185211923502600792376929472840211504453496562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082P06AtanShifted.lo) = q11EdgeS001G033082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G033082P06AtanValue_exact : atanI q11EdgeS001G033082P06AtanArgument = q11EdgeS001G033082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G033082P06AtanArgument q11EdgeS001G033082P06AtanMagnitude q11EdgeS001G033082P06AtanPositive q11EdgeS001G033082P06AtanValue
    q11EdgeS001G033082P06AtanMagnitude_exact q11EdgeS001G033082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P06AtanArgument = N3.frac (7013684502937362283329) (646164594050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt7 : (0 : Int) * 646164594050000000000 ≤ (7013684502937362283329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7013684502937362283329 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G033082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082P06AtanPositive.lo = N3.frac (4361350822736550338548621668550983045707926017269518941470752625050030238118351576150182150369201639727304042614054608965678820201291601492770632823518417730191181791888186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c84d877210ef7b9
  have hBridge10 : q11EdgeS001G033082P06AtanPositive.hi = N3.frac (4361350822739248064894322844539833854311781769508659521511926851527158566890799351012986077199041601653169546241805779255603594185211923502600792376929472840211504453496562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef902d595d57475d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1626096930224 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4361350822736550338548621668550983045707926017269518941470752625050030238118351576150182150369201639727304042614054608965678820201291601492770632823518417730191181791888186807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 639108096223069803964974538278543162054283281545916140270608320860574993672296188894025556580685887555500446896489411182668040510969001656561273952113670080112748749737951232 rfl
  have hInt13 : (4361350822736550338548621668550983045707926017269518941470752625050030238118351576150182150369201639727304042614054608965678820201291601492770632823518417730191181791888186807 : Int) * 1099511627776 < ((1626096930224 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2309889502430564406729908059593440914177689537734280928574888872657231943508675117600312469595721167621733366834029456789535785911219148945182396553155168319887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G033082P06AtanPositive.lo) = N3.frac (1626096930224) 1099511627776 := root129_rdn_cert (1626096930224 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1626096930226 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4361350822739248064894322844539833854311781769508659521511926851527158566890799351012986077199041601653169546241805779255603594185211923502600792376929472840211504453496562249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 656291983225535704848890936045823180180726442634009927710157929979316895842045546601823437086522563772989044930128638859593917003219454923604020698932569785878453218101428223 rfl
  have hInt17 : (4361350822739248064894322844539833854311781769508659521511926851527158566890799351012986077199041601653169546241805779255603594185211923502600792376929472840211504453496562249 : Int) * 1099511627776 ≤ (1626096930226 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2292705615428098505845991661826160896051246376646187141135339263538490041338925759892514589089884491404244768800390229112609909418968695678139649806336268614121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G033082P06AtanPositive.hi) = N3.frac (1626096930226) 1099511627776 := root129_rup_cert (1626096930226 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G033082P06AtanValue.lo = N3.frac (101631058139) (68719476736) := rfl
  have hBridge20 : q11EdgeS001G033082P06AtanValue.hi = N3.frac (813048465113) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1626096930224 : Int) * 68719476736 = (101631058139 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G033082P06AtanPositive.lo) = q11EdgeS001G033082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1626096930226 : Int) * 549755813888 = (813048465113 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G033082P06AtanPositive.hi) = q11EdgeS001G033082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G033082P06 : EV := ⟨⟨((-201509404719 : Rat) / 274877906944), ((-806037618873 : Rat) / 1099511627776)⟩, ⟨((746505824393 : Rat) / 2199023255552), ((746505824395 : Rat) / 2199023255552)⟩, ⟨((101631058139 : Rat) / 68719476736), ((813048465113 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G033082P06AtU_exact : edge q11EdgeS001G033082P06U q11EdgeS001G033082Y = q11EdgeS001G033082P06 := by
  refine q11Edge082_exact q11EdgeS001G033082P06U q11EdgeS001G033082Y q11EdgeS001G033082P06LogArgument q11EdgeS001G033082P06AtanArgument q11EdgeS001G033082P06LogValue q11EdgeS001G033082P06AtanValue q11EdgeS001G033082P06
    q11EdgeS001G033082P06LogArgument_exact q11EdgeS001G033082P06AtanArgument_exact q11EdgeS001G033082P06LogValue_exact q11EdgeS001G033082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P06U = N3.frac (7013684502937362283329) (5015923749837104605000) := rfl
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
  have hInt18 : (0 : Int) * 5015923749837104605000 ≤ (7013684502937362283329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7013684502937362283329 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G033082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003184749967420921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003184749967420920 rfl
  have hInt22 : (0 : Int) * 1003184749967420921 ≤ (129232918810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129232918810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G033082P06LogValue.lo = N3.frac (746505824393) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G033082P06LogValue.hi = N3.frac (746505824395) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (746505824393 : Int) * (2199023255552 : Int) = (746505824393 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P06LogValue.lo) = N3.frac (746505824393) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (746505824395 : Int) * (2199023255552 : Int) = (746505824395 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P06LogValue.hi) = N3.frac (746505824395) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G033082P06AtanValue.lo = N3.frac (101631058139) (68719476736) := rfl
  have hBridge37 : q11EdgeS001G033082P06AtanValue.hi = N3.frac (813048465113) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((746505824393 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1452517431159 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1452517431159) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7013684502937362283329 : Int) * (-1452517431159 : Int) * (11030132973967385398172671016960000 : Int) = (-10187498997166265253664373810848311 : Int) * 5015923749837104605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10187498997166265253664373810848311) (11030132973967385398172671016960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538580711619501240145149952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (129232918810000000 : Int) * (101631058139 : Int) * (538580711619501240145149952 : Int) = (102609986601967005426484375 : Int) * 1003184749967420921 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS001G033082Y * q11EdgeS001G033082P06AtanValue.lo) = N3.frac (102609986601967005426484375) (538580711619501240145149952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538580711619501240145149952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10187498997166265253664373810848311 : Int) * 538580711619501240145149952 + (102609986601967005426484375 : Int) * 11030132973967385398172671016960000) * (11030132973967385398172671016960000 : Int) = (-8086046471557980982529973810848311 : Int) * 11030132973967385398172671016960000 * 538580711619501240145149952 := rfl
  have hBridge57 : ((q11EdgeS001G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P06AtanValue.lo)) = N3.frac (-8086046471557980982529973810848311) (11030132973967385398172671016960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((746505824395 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1452517431157 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1452517431157) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7013684502937362283329 : Int) * (-1452517431157 : Int) * (11030132973967385398172671016960000 : Int) = (-10187498997152237884658499086281653 : Int) * 5015923749837104605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10187498997152237884658499086281653) (11030132973967385398172671016960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4308645692956009921161199616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (129232918810000000 : Int) * (813048465113 : Int) * (4308645692956009921161199616 : Int) = (820879892816745675590078125 : Int) * 1003184749967420921 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G033082Y * q11EdgeS001G033082P06AtanValue.hi) = N3.frac (820879892816745675590078125) (4308645692956009921161199616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4308645692956009921161199616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10187498997152237884658499086281653 : Int) * 4308645692956009921161199616 + (820879892816745675590078125 : Int) * 11030132973967385398172671016960000) * (11030132973967385398172671016960000 : Int) = (-8086046471541368955147899086281653 : Int) * 11030132973967385398172671016960000 * 4308645692956009921161199616 := rfl
  have hBridge77 : ((q11EdgeS001G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P06AtanValue.hi)) = N3.frac (-8086046471541368955147899086281653) (11030132973967385398172671016960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11030132973967385398172671016960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-806037618876 : Int) * 11030132973967385398172671016960000 ≤ (-8086046471557980982529973810848311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7226864360927584530859457106673664 rfl
  have hInt80 : (-8086046471557980982529973810848311 : Int) * 1099511627776 < ((-806037618876 : Int)+1) * 11030132973967385398172671016960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3803268613039800867313213910286335 rfl
  have hBridge81 : (rdn ((q11EdgeS001G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P06AtanValue.lo))) = N3.frac (-806037618876) 1099511627776 := root129_rdn_cert (-806037618876 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11030132973967385398172671016960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-806037618873 : Int)-1) * 11030132973967385398172671016960000 < (-8086046471541368955147899086281653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3431715680517278026867108869046271 rfl
  have hInt84 : (-8086046471541368955147899086281653 : Int) * 1099511627776 ≤ (-806037618873 : Int) * 11030132973967385398172671016960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7598417293450107371305562147913728 rfl
  have hBridge85 : (rup ((q11EdgeS001G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P06AtanValue.hi))) = N3.frac (-806037618873) 1099511627776 := root129_rup_cert (-806037618873 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G033082P06.g.lo = N3.frac (-201509404719) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-806037618876 : Int) * 274877906944 = (-201509404719 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P06AtanValue.lo))) = q11EdgeS001G033082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G033082P06.g.hi = N3.frac (-806037618873) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-806037618873 : Int) * 1099511627776 = (-806037618873 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G033082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P06AtanValue.hi))) = q11EdgeS001G033082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G033082P06.l.lo = N3.frac (746505824393) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (746505824393 : Int) * 2199023255552 = (746505824393 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P06LogValue.lo) = q11EdgeS001G033082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G033082P06.l.hi = N3.frac (746505824395) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (746505824395 : Int) * 2199023255552 = (746505824395 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P06LogValue.hi) = q11EdgeS001G033082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G033082P06.a.lo = N3.frac (101631058139) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (101631058139 : Int) * 68719476736 = (101631058139 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS001G033082P06AtanValue.lo = q11EdgeS001G033082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G033082P06.a.hi = N3.frac (813048465113) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (813048465113 : Int) * 549755813888 = (813048465113 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G033082P06AtanValue.hi = q11EdgeS001G033082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G033082P06_exact : edge (q11EdgeS001G033082X - pinnedEdge 6) q11EdgeS001G033082Y = q11EdgeS001G033082P06 := by
  rw [q11EdgeS001G033082P06U_exact]
  exact q11EdgeS001G033082P06AtU_exact

end Li2Lean.P0.Q11Data
end
