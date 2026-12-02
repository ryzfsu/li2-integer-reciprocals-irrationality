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
def q11EdgeS001G033082P02U : Rat := ((9521646377855914585829 : Rat) / 5015923749837104605000)
def q11EdgeS001G033082P02LogArgument : Rat := ((91079278427540459455495396561300828607617241 : Rat) / 25159491064179920738934272409712206025000000)
def q11EdgeS001G033082P02AtanArgument : Rat := ((9521646377855914585829 : Rat) / 646164594050000000000)
theorem q11EdgeS001G033082P02U_exact : q11EdgeS001G033082X - pinnedEdge 2 = q11EdgeS001G033082P02U := by
  have hBridge1 : q11EdgeS001G033082X = N3.frac (12029608252774466888329) (5015923749837104605000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029608252774466888329 : Int) * 32 - (16 : Int) * 5015923749837104605000) * (5015923749837104605000 : Int) = (9521646377855914585829 : Int) * 5015923749837104605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G033082X - pinnedEdge 2) = N3.frac (9521646377855914585829) (5015923749837104605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G033082P02U = N3.frac (9521646377855914585829) (5015923749837104605000) := rfl
  have hInt9 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9521646377855914585829 : Int) * 5015923749837104605000 = (9521646377855914585829 : Int) * 5015923749837104605000 := rfl
  have hBridge12 : (q11EdgeS001G033082X - pinnedEdge 2) = q11EdgeS001G033082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G033082P02LogArgument_exact : q11EdgeS001G033082P02U ^ 2 + q11EdgeS001G033082Y ^ 2 = q11EdgeS001G033082P02LogArgument := by
  have hBridge1 : q11EdgeS001G033082P02U = N3.frac (9521646377855914585829) (5015923749837104605000) := rfl
  have hInt2 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9521646377855914585829 : Int) * (9521646377855914585829 : Int) * (25159491064179920738934272409712206025000000 : Int) = (90661749744936658160092896561300828607617241 : Int) * 5015923749837104605000 * 5015923749837104605000 := rfl
  have hBridge6 : (q11EdgeS001G033082P02U * q11EdgeS001G033082P02U) = N3.frac (90661749744936658160092896561300828607617241) (25159491064179920738934272409712206025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P02U ^ 2) = (q11EdgeS001G033082P02U * q11EdgeS001G033082P02U) := pow_two q11EdgeS001G033082P02U
  have hBridge8 : (q11EdgeS001G033082P02U ^ 2) = N3.frac (90661749744936658160092896561300828607617241) (25159491064179920738934272409712206025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((90661749744936658160092896561300828607617241 : Int) * 1006379642567196829557370896388488241 + (16701147304152051816100000000000000 : Int) * 25159491064179920738934272409712206025000000) * (25159491064179920738934272409712206025000000 : Int) = (91079278427540459455495396561300828607617241 : Int) * 25159491064179920738934272409712206025000000 * 1006379642567196829557370896388488241 := rfl
  have hBridge21 : ((q11EdgeS001G033082P02U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = N3.frac (91079278427540459455495396561300828607617241) (25159491064179920738934272409712206025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G033082P02LogArgument = N3.frac (91079278427540459455495396561300828607617241) (25159491064179920738934272409712206025000000) := rfl
  have hInt23 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91079278427540459455495396561300828607617241 : Int) * 25159491064179920738934272409712206025000000 = (91079278427540459455495396561300828607617241 : Int) * 25159491064179920738934272409712206025000000 := rfl
  have hBridge26 : ((q11EdgeS001G033082P02U ^ 2) + (q11EdgeS001G033082Y ^ 2)) = q11EdgeS001G033082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G033082P02AtanArgument_exact : q11EdgeS001G033082P02U / q11EdgeS001G033082Y = q11EdgeS001G033082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G033082P02U = N3.frac (9521646377855914585829) (5015923749837104605000) := rfl
  have hBridge2 : q11EdgeS001G033082Y = N3.frac (129232918810000000) (1003184749967420921) := rfl
  have hInt3 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (129232918810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9521646377855914585829 : Int) * 1003184749967420921 * (646164594050000000000 : Int) = (9521646377855914585829 : Int) * 5015923749837104605000 * (129232918810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G033082P02U / q11EdgeS001G033082Y) = N3.frac (9521646377855914585829) (646164594050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G033082P02AtanArgument = N3.frac (9521646377855914585829) (646164594050000000000) := rfl
  have hInt10 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9521646377855914585829 : Int) * 646164594050000000000 = (9521646377855914585829 : Int) * 646164594050000000000 := rfl
  have hBridge13 : (q11EdgeS001G033082P02U / q11EdgeS001G033082Y) = q11EdgeS001G033082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G033082P02LogK : Int := 2
def q11EdgeS001G033082P02LogDown : Rat := ((995079008405 : Rat) / 1099511627776)
def q11EdgeS001G033082P02LogUp : Rat := ((497539504203 : Rat) / 549755813888)
def q11EdgeS001G033082P02LogY : Rat := ((-104432619371 : Rat) / 2094590636181)
theorem q11EdgeS001G033082P02LogK_exact : logRed q11EdgeS001G033082P02LogArgument = q11EdgeS001G033082P02LogK := by
  have hBridge1 : q11EdgeS001G033082P02LogArgument = N3.frac (91079278427540459455495396561300828607617241) (25159491064179920738934272409712206025000000) := rfl
  have hInt2 : (25159491064179920738934272409712206025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9621746583516423734432533053565148375463639 : Int) * 91079278427540459455495396561300828607617241 + (34831457194577122724207421924556703504324737 : Int) * 25159491064179920738934272409712206025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G033082P02LogArgument.num = (91079278427540459455495396561300828607617241 : Int) ∧ q11EdgeS001G033082P02LogArgument.den = (25159491064179920738934272409712206025000000 : Nat) := N3.canonical hInt2 (-9621746583516423734432533053565148375463639) (34831457194577122724207421924556703504324737) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91079278427540459455495396561300828607617241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91079278427540459455495396561300828607617241 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91079278427540459455495396561300828607617241 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25159491064179920738934272409712206025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25159491064179920738934272409712206025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25159491064179920738934272409712206025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100637964256719682955737089638848824100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91079278427540459455495396561300828607617241 : Int) * 1 * (100637964256719682955737089638848824100000000 : Int) = (91079278427540459455495396561300828607617241 : Int) * 25159491064179920738934272409712206025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G033082P02LogArgument / pow2z (2 : Int)) = N3.frac (91079278427540459455495396561300828607617241) (100637964256719682955737089638848824100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100637964256719682955737089638848824100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100637964256719682955737089638848824099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (91079278427540459455495396561300828607617241 : Int) * 3 ≤ (4 : Int) * 100637964256719682955737089638848824100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129314021744257353456462168871492810577148277 rfl
  have hBridge42 : (q11EdgeS001G033082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100637964256719682955737089638848824100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100637964256719682955737089638848824099999999 rfl
  have hInt45 : (2 : Int) * 100637964256719682955737089638848824100000000 ≤ (91079278427540459455495396561300828607617241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71961906769182012455012010406204837622851723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G033082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G033082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G033082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91079278427540459455495396561300828607617241 : Int) - (Nat.log2 25159491064179920738934272409712206025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G033082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G033082P02LogDown_exact : rdn (q11EdgeS001G033082P02LogArgument / pow2z q11EdgeS001G033082P02LogK) = q11EdgeS001G033082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G033082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G033082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P02LogArgument = N3.frac (91079278427540459455495396561300828607617241) (25159491064179920738934272409712206025000000) := rfl
  have hInt10 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100637964256719682955737089638848824100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91079278427540459455495396561300828607617241 : Int) * 1 * (100637964256719682955737089638848824100000000 : Int) = (91079278427540459455495396561300828607617241 : Int) * 25159491064179920738934272409712206025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P02LogArgument / pow2z q11EdgeS001G033082P02LogK) = N3.frac (91079278427540459455495396561300828607617241) (100637964256719682955737089638848824100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100637964256719682955737089638848824100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (995079008405 : Int) * 100637964256719682955737089638848824100000000 ≤ (91079278427540459455495396561300828607617241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54077270369831437884219579250553684172086016 rfl
  have hInt18 : (91079278427540459455495396561300828607617241 : Int) * 1099511627776 < ((995079008405 : Int)+1) * 100637964256719682955737089638848824100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46560693886888245071517510388295139927913983 rfl
  have hBridge19 : (rdn (q11EdgeS001G033082P02LogArgument / pow2z q11EdgeS001G033082P02LogK)) = N3.frac (995079008405) 1099511627776 := root129_rdn_cert (995079008405 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082P02LogDown = N3.frac (995079008405) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (995079008405 : Int) * 1099511627776 = (995079008405 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G033082P02LogArgument / pow2z q11EdgeS001G033082P02LogK)) = q11EdgeS001G033082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082P02LogUp_exact : rup (q11EdgeS001G033082P02LogArgument / pow2z q11EdgeS001G033082P02LogK) = q11EdgeS001G033082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G033082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G033082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G033082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P02LogArgument = N3.frac (91079278427540459455495396561300828607617241) (25159491064179920738934272409712206025000000) := rfl
  have hInt10 : (25159491064179920738934272409712206025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100637964256719682955737089638848824100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91079278427540459455495396561300828607617241 : Int) * 1 * (100637964256719682955737089638848824100000000 : Int) = (91079278427540459455495396561300828607617241 : Int) * 25159491064179920738934272409712206025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P02LogArgument / pow2z q11EdgeS001G033082P02LogK) = N3.frac (91079278427540459455495396561300828607617241) (100637964256719682955737089638848824100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100637964256719682955737089638848824100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((995079008406 : Int)-1) * 100637964256719682955737089638848824100000000 < (91079278427540459455495396561300828607617241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54077270369831437884219579250553684172086015 rfl
  have hInt18 : (91079278427540459455495396561300828607617241 : Int) * 1099511627776 ≤ (995079008406 : Int) * 100637964256719682955737089638848824100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46560693886888245071517510388295139927913984 rfl
  have hBridge19 : (rup (q11EdgeS001G033082P02LogArgument / pow2z q11EdgeS001G033082P02LogK)) = N3.frac (995079008406) 1099511627776 := root129_rup_cert (995079008406 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G033082P02LogUp = N3.frac (497539504203) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (995079008406 : Int) * 549755813888 = (497539504203 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G033082P02LogArgument / pow2z q11EdgeS001G033082P02LogK)) = q11EdgeS001G033082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G033082P02LogY_exact : logCoordinate q11EdgeS001G033082P02LogDown = q11EdgeS001G033082P02LogY := by
  have hBridge1 : q11EdgeS001G033082P02LogDown = N3.frac (995079008405) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((995079008405 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-104432619371 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G033082P02LogDown - (1 : Rat)) = N3.frac (-104432619371) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((995079008405 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2094590636181 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G033082P02LogDown + (1 : Rat)) = N3.frac (2094590636181) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-104432619371 : Int) * 1099511627776 * (2094590636181 : Int) = (-104432619371 : Int) * 1099511627776 * (2094590636181 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G033082P02LogDown - (1 : Rat)) / (q11EdgeS001G033082P02LogDown + (1 : Rat))) = N3.frac (-104432619371) (2094590636181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G033082P02LogDown = ((q11EdgeS001G033082P02LogDown - (1 : Rat)) / (q11EdgeS001G033082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G033082P02LogDown = N3.frac (-104432619371) (2094590636181) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G033082P02LogY = N3.frac (-104432619371) (2094590636181) := rfl
  have hInt23 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-104432619371 : Int) * 2094590636181 = (-104432619371 : Int) * 2094590636181 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G033082P02LogDown = q11EdgeS001G033082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G033082P02LogH0 : Rat := ((626343475236946315436838307787781729404414197612410745065682923875448395075416786506289776032204088954266065954855604792805932 : Rat) / 625824133172654667766679409950552597959835996245702950795147341342321277216174579022483551605857708886833271284138477953023385)
def q11EdgeS001G033082P02LogH1 : Rat := ((47619097225892555857492275761363795926172011371710876179929107839788755289364195782922881676612810667 : Rat) / 142644158426130647122078645389233434901228456594214823609692901372134239162715703140474610478227426785)
def q11EdgeS001G033082P02LogH2 : Rat := ((6514147883971307241269242423802791362333011111291607226055163809450231012192 : Rat) / 32512897561087749501174485569917884797198379046629456912631703032147959086185)
def q11EdgeS001G033082P02LogH3 : Rat := ((212143578255615396504961487250286457974481283769351 : Rat) / 1482133610631110398097547630812902841214438939808317)
def q11EdgeS001G033082P02LogH4 : Rat := ((5373173868094064760981460 : Rat) / 48260409264948389368912371)
def q11EdgeS001G033082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082P02LogP1 : Rat := ((10906171988688164435641 : Rat) / 4387309933177126306264761)
def q11EdgeS001G033082P02LogP2 : Rat := ((118944587446846351526724976339097096031080881 : Rat) / 19248488449754680494773345854713023911875830387121)
def q11EdgeS001G033082P02LogP3 : Rat := ((1297230127818865552853679562913052130017734113058292183468590079721 : Rat) / 84449084574253894808245417064721778694021763757479108863978449434150543081)
def q11EdgeS001G033082P02LogP4 : Rat := ((14147814882900478669277905419222820673445461800074838173698847134279800977409173163736161 : Rat) / 370504307600339343174230247764242688055138848296661879505695847719829192630430397767466520722668641)
def q11EdgeS001G033082P02LogP5 : Rat := ((154298502377034723699114756675053712026888238831270000168268569947144310241688934557185240361417005721588914201 : Rat) / 1625517229019882253939427038832604150545028561677150521545837250239795525236817088370087147028201841264502003335424618059801)
def q11EdgeS001G033082P02LogP6 : Rat := ((1682806004520950259919148697280368486921650588508596413392627305107454432425284065334194934516953106962438211523738904698933135437841 : Rat) / 7131647885429487129744897939066838618523425540189533525611001426284053150807609800901487809350355395693775832631820914061930371746816795527236972561)
theorem q11EdgeS001G033082P02LogH6_exact : hsum (q11EdgeS001G033082P02LogY ^ 2) 6 0 = q11EdgeS001G033082P02LogH6 := by
  have hBridge1 : q11EdgeS001G033082P02LogY = N3.frac (-104432619371) (2094590636181) := rfl
  have hInt2 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104432619371 : Int) * (-104432619371 : Int) * (4387309933177126306264761 : Int) = (10906171988688164435641 : Int) * 2094590636181 * 2094590636181 := rfl
  have hBridge6 : (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogY) = N3.frac (10906171988688164435641) (4387309933177126306264761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P02LogY ^ 2) = (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogY) := pow_two q11EdgeS001G033082P02LogY
  have hBridge8 : (q11EdgeS001G033082P02LogY ^ 2) = N3.frac (10906171988688164435641) (4387309933177126306264761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G033082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G033082P02LogH5_exact : hsum (q11EdgeS001G033082P02LogY ^ 2) 5 1 = q11EdgeS001G033082P02LogH5 := by
  have hBridge1 : q11EdgeS001G033082P02LogY = N3.frac (-104432619371) (2094590636181) := rfl
  have hInt2 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104432619371 : Int) * (-104432619371 : Int) * (4387309933177126306264761 : Int) = (10906171988688164435641 : Int) * 2094590636181 * 2094590636181 := rfl
  have hBridge6 : (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogY) = N3.frac (10906171988688164435641) (4387309933177126306264761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P02LogY ^ 2) = (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogY) := pow_two q11EdgeS001G033082P02LogY
  have hBridge8 : (q11EdgeS001G033082P02LogY ^ 2) = N3.frac (10906171988688164435641) (4387309933177126306264761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10906171988688164435641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4387309933177126306264761 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G033082P02LogY ^ 2) * q11EdgeS001G033082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082P02LogY ^ 2) * q11EdgeS001G033082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G033082P02LogY ^ 2) * q11EdgeS001G033082P02LogH6)) = q11EdgeS001G033082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P02LogY ^ 2) 5 0 q11EdgeS001G033082P02LogH6 q11EdgeS001G033082P02LogH5 q11EdgeS001G033082P02LogH6_exact hBridge32
theorem q11EdgeS001G033082P02LogH4_exact : hsum (q11EdgeS001G033082P02LogY ^ 2) 4 2 = q11EdgeS001G033082P02LogH4 := by
  have hBridge1 : q11EdgeS001G033082P02LogY = N3.frac (-104432619371) (2094590636181) := rfl
  have hInt2 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104432619371 : Int) * (-104432619371 : Int) * (4387309933177126306264761 : Int) = (10906171988688164435641 : Int) * 2094590636181 * 2094590636181 := rfl
  have hBridge6 : (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogY) = N3.frac (10906171988688164435641) (4387309933177126306264761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P02LogY ^ 2) = (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogY) := pow_two q11EdgeS001G033082P02LogY
  have hBridge8 : (q11EdgeS001G033082P02LogY ^ 2) = N3.frac (10906171988688164435641) (4387309933177126306264761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P02LogH4 = N3.frac (5373173868094064760981460) (48260409264948389368912371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48260409264948389368912371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10906171988688164435641 : Int) * (1 : Int) * (48260409264948389368912371 : Int) = (10906171988688164435641 : Int) * 4387309933177126306264761 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G033082P02LogY ^ 2) * q11EdgeS001G033082P02LogH5) = N3.frac (10906171988688164435641) (48260409264948389368912371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48260409264948389368912371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48260409264948389368912371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48260409264948389368912371 + (10906171988688164435641 : Int) * 9) * (48260409264948389368912371 : Int) = (5373173868094064760981460 : Int) * 9 * 48260409264948389368912371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082P02LogY ^ 2) * q11EdgeS001G033082P02LogH5)) = N3.frac (5373173868094064760981460) (48260409264948389368912371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48260409264948389368912371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48260409264948389368912371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5373173868094064760981460 : Int) * 48260409264948389368912371 = (5373173868094064760981460 : Int) * 48260409264948389368912371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G033082P02LogY ^ 2) * q11EdgeS001G033082P02LogH5)) = q11EdgeS001G033082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P02LogY ^ 2) 4 1 q11EdgeS001G033082P02LogH5 q11EdgeS001G033082P02LogH4 q11EdgeS001G033082P02LogH5_exact hBridge32
theorem q11EdgeS001G033082P02LogH3_exact : hsum (q11EdgeS001G033082P02LogY ^ 2) 3 3 = q11EdgeS001G033082P02LogH3 := by
  have hBridge1 : q11EdgeS001G033082P02LogY = N3.frac (-104432619371) (2094590636181) := rfl
  have hInt2 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104432619371 : Int) * (-104432619371 : Int) * (4387309933177126306264761 : Int) = (10906171988688164435641 : Int) * 2094590636181 * 2094590636181 := rfl
  have hBridge6 : (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogY) = N3.frac (10906171988688164435641) (4387309933177126306264761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P02LogY ^ 2) = (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogY) := pow_two q11EdgeS001G033082P02LogY
  have hBridge8 : (q11EdgeS001G033082P02LogY ^ 2) = N3.frac (10906171988688164435641) (4387309933177126306264761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P02LogH3 = N3.frac (212143578255615396504961487250286457974481283769351) (1482133610631110398097547630812902841214438939808317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P02LogH4 = N3.frac (5373173868094064760981460) (48260409264948389368912371) := rfl
  have hInt19 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48260409264948389368912371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211733372947301485442506804401843263030634134258331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10906171988688164435641 : Int) * (5373173868094064760981460 : Int) * (211733372947301485442506804401843263030634134258331 : Int) = (58600758330558723207811835491884991978164215860 : Int) * 4387309933177126306264761 * 48260409264948389368912371 := rfl
  have hBridge23 : ((q11EdgeS001G033082P02LogY ^ 2) * q11EdgeS001G033082P02LogH4) = N3.frac (58600758330558723207811835491884991978164215860) (211733372947301485442506804401843263030634134258331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211733372947301485442506804401843263030634134258331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1482133610631110398097547630812902841214438939808317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 211733372947301485442506804401843263030634134258331 + (58600758330558723207811835491884991978164215860 : Int) * 7) * (1482133610631110398097547630812902841214438939808317 : Int) = (212143578255615396504961487250286457974481283769351 : Int) * 7 * 211733372947301485442506804401843263030634134258331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082P02LogY ^ 2) * q11EdgeS001G033082P02LogH4)) = N3.frac (212143578255615396504961487250286457974481283769351) (1482133610631110398097547630812902841214438939808317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1482133610631110398097547630812902841214438939808317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1482133610631110398097547630812902841214438939808317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (212143578255615396504961487250286457974481283769351 : Int) * 1482133610631110398097547630812902841214438939808317 = (212143578255615396504961487250286457974481283769351 : Int) * 1482133610631110398097547630812902841214438939808317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G033082P02LogY ^ 2) * q11EdgeS001G033082P02LogH4)) = q11EdgeS001G033082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P02LogY ^ 2) 3 2 q11EdgeS001G033082P02LogH4 q11EdgeS001G033082P02LogH3 q11EdgeS001G033082P02LogH4_exact hBridge32
theorem q11EdgeS001G033082P02LogH2_exact : hsum (q11EdgeS001G033082P02LogY ^ 2) 2 4 = q11EdgeS001G033082P02LogH2 := by
  have hBridge1 : q11EdgeS001G033082P02LogY = N3.frac (-104432619371) (2094590636181) := rfl
  have hInt2 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104432619371 : Int) * (-104432619371 : Int) * (4387309933177126306264761 : Int) = (10906171988688164435641 : Int) * 2094590636181 * 2094590636181 := rfl
  have hBridge6 : (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogY) = N3.frac (10906171988688164435641) (4387309933177126306264761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P02LogY ^ 2) = (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogY) := pow_two q11EdgeS001G033082P02LogY
  have hBridge8 : (q11EdgeS001G033082P02LogY ^ 2) = N3.frac (10906171988688164435641) (4387309933177126306264761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P02LogH2 = N3.frac (6514147883971307241269242423802791362333011111291607226055163809450231012192) (32512897561087749501174485569917884797198379046629456912631703032147959086185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P02LogH3 = N3.frac (212143578255615396504961487250286457974481283769351) (1482133610631110398097547630812902841214438939808317) := rfl
  have hInt19 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1482133610631110398097547630812902841214438939808317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6502579512217549900234897113983576959439675809325891382526340606429591817237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10906171988688164435641 : Int) * (212143578255615396504961487250286457974481283769351 : Int) * (6502579512217549900234897113983576959439675809325891382526340606429591817237 : Int) = (2313674350751468206869061963842880578667060393143168705764640604127838991 : Int) * 4387309933177126306264761 * 1482133610631110398097547630812902841214438939808317 := rfl
  have hBridge23 : ((q11EdgeS001G033082P02LogY ^ 2) * q11EdgeS001G033082P02LogH3) = N3.frac (2313674350751468206869061963842880578667060393143168705764640604127838991) (6502579512217549900234897113983576959439675809325891382526340606429591817237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6502579512217549900234897113983576959439675809325891382526340606429591817237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32512897561087749501174485569917884797198379046629456912631703032147959086185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6502579512217549900234897113983576959439675809325891382526340606429591817237 + (2313674350751468206869061963842880578667060393143168705764640604127838991 : Int) * 5) * (32512897561087749501174485569917884797198379046629456912631703032147959086185 : Int) = (6514147883971307241269242423802791362333011111291607226055163809450231012192 : Int) * 5 * 6502579512217549900234897113983576959439675809325891382526340606429591817237 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082P02LogY ^ 2) * q11EdgeS001G033082P02LogH3)) = N3.frac (6514147883971307241269242423802791362333011111291607226055163809450231012192) (32512897561087749501174485569917884797198379046629456912631703032147959086185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32512897561087749501174485569917884797198379046629456912631703032147959086185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32512897561087749501174485569917884797198379046629456912631703032147959086185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6514147883971307241269242423802791362333011111291607226055163809450231012192 : Int) * 32512897561087749501174485569917884797198379046629456912631703032147959086185 = (6514147883971307241269242423802791362333011111291607226055163809450231012192 : Int) * 32512897561087749501174485569917884797198379046629456912631703032147959086185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G033082P02LogY ^ 2) * q11EdgeS001G033082P02LogH3)) = q11EdgeS001G033082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P02LogY ^ 2) 2 3 q11EdgeS001G033082P02LogH3 q11EdgeS001G033082P02LogH2 q11EdgeS001G033082P02LogH3_exact hBridge32
theorem q11EdgeS001G033082P02LogH1_exact : hsum (q11EdgeS001G033082P02LogY ^ 2) 1 5 = q11EdgeS001G033082P02LogH1 := by
  have hBridge1 : q11EdgeS001G033082P02LogY = N3.frac (-104432619371) (2094590636181) := rfl
  have hInt2 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104432619371 : Int) * (-104432619371 : Int) * (4387309933177126306264761 : Int) = (10906171988688164435641 : Int) * 2094590636181 * 2094590636181 := rfl
  have hBridge6 : (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogY) = N3.frac (10906171988688164435641) (4387309933177126306264761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P02LogY ^ 2) = (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogY) := pow_two q11EdgeS001G033082P02LogY
  have hBridge8 : (q11EdgeS001G033082P02LogY ^ 2) = N3.frac (10906171988688164435641) (4387309933177126306264761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P02LogH1 = N3.frac (47619097225892555857492275761363795926172011371710876179929107839788755289364195782922881676612810667) (142644158426130647122078645389233434901228456594214823609692901372134239162715703140474610478227426785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P02LogH2 = N3.frac (6514147883971307241269242423802791362333011111291607226055163809450231012192) (32512897561087749501174485569917884797198379046629456912631703032147959086185) := rfl
  have hInt19 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32512897561087749501174485569917884797198379046629456912631703032147959086185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (142644158426130647122078645389233434901228456594214823609692901372134239162715703140474610478227426785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10906171988688164435641 : Int) * (6514147883971307241269242423802791362333011111291607226055163809450231012192 : Int) * (142644158426130647122078645389233434901228456594214823609692901372134239162715703140474610478227426785 : Int) = (71044417182340150132727298285984292429192506972601643364807382410675568458961402764678183870335072 : Int) * 4387309933177126306264761 * 32512897561087749501174485569917884797198379046629456912631703032147959086185 := rfl
  have hBridge23 : ((q11EdgeS001G033082P02LogY ^ 2) * q11EdgeS001G033082P02LogH2) = N3.frac (71044417182340150132727298285984292429192506972601643364807382410675568458961402764678183870335072) (142644158426130647122078645389233434901228456594214823609692901372134239162715703140474610478227426785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (142644158426130647122078645389233434901228456594214823609692901372134239162715703140474610478227426785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (142644158426130647122078645389233434901228456594214823609692901372134239162715703140474610478227426785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 142644158426130647122078645389233434901228456594214823609692901372134239162715703140474610478227426785 + (71044417182340150132727298285984292429192506972601643364807382410675568458961402764678183870335072 : Int) * 3) * (142644158426130647122078645389233434901228456594214823609692901372134239162715703140474610478227426785 : Int) = (47619097225892555857492275761363795926172011371710876179929107839788755289364195782922881676612810667 : Int) * 3 * 142644158426130647122078645389233434901228456594214823609692901372134239162715703140474610478227426785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082P02LogY ^ 2) * q11EdgeS001G033082P02LogH2)) = N3.frac (47619097225892555857492275761363795926172011371710876179929107839788755289364195782922881676612810667) (142644158426130647122078645389233434901228456594214823609692901372134239162715703140474610478227426785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (142644158426130647122078645389233434901228456594214823609692901372134239162715703140474610478227426785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (142644158426130647122078645389233434901228456594214823609692901372134239162715703140474610478227426785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47619097225892555857492275761363795926172011371710876179929107839788755289364195782922881676612810667 : Int) * 142644158426130647122078645389233434901228456594214823609692901372134239162715703140474610478227426785 = (47619097225892555857492275761363795926172011371710876179929107839788755289364195782922881676612810667 : Int) * 142644158426130647122078645389233434901228456594214823609692901372134239162715703140474610478227426785 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G033082P02LogY ^ 2) * q11EdgeS001G033082P02LogH2)) = q11EdgeS001G033082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P02LogY ^ 2) 1 4 q11EdgeS001G033082P02LogH2 q11EdgeS001G033082P02LogH1 q11EdgeS001G033082P02LogH2_exact hBridge32
theorem q11EdgeS001G033082P02LogH0_exact : hsum (q11EdgeS001G033082P02LogY ^ 2) 0 6 = q11EdgeS001G033082P02LogH0 := by
  have hBridge1 : q11EdgeS001G033082P02LogY = N3.frac (-104432619371) (2094590636181) := rfl
  have hInt2 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104432619371 : Int) * (-104432619371 : Int) * (4387309933177126306264761 : Int) = (10906171988688164435641 : Int) * 2094590636181 * 2094590636181 := rfl
  have hBridge6 : (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogY) = N3.frac (10906171988688164435641) (4387309933177126306264761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P02LogY ^ 2) = (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogY) := pow_two q11EdgeS001G033082P02LogY
  have hBridge8 : (q11EdgeS001G033082P02LogY ^ 2) = N3.frac (10906171988688164435641) (4387309933177126306264761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G033082P02LogH0 = N3.frac (626343475236946315436838307787781729404414197612410745065682923875448395075416786506289776032204088954266065954855604792805932) (625824133172654667766679409950552597959835996245702950795147341342321277216174579022483551605857708886833271284138477953023385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G033082P02LogH1 = N3.frac (47619097225892555857492275761363795926172011371710876179929107839788755289364195782922881676612810667) (142644158426130647122078645389233434901228456594214823609692901372134239162715703140474610478227426785) := rfl
  have hInt19 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (142644158426130647122078645389233434901228456594214823609692901372134239162715703140474610478227426785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (625824133172654667766679409950552597959835996245702950795147341342321277216174579022483551605857708886833271284138477953023385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10906171988688164435641 : Int) * (47619097225892555857492275761363795926172011371710876179929107839788755289364195782922881676612810667 : Int) * (625824133172654667766679409950552597959835996245702950795147341342321277216174579022483551605857708886833271284138477953023385 : Int) = (519342064291647670158897837229131444578201366707794270535582533127117859242207483806224426346380067432794670717126839782547 : Int) * 4387309933177126306264761 * 142644158426130647122078645389233434901228456594214823609692901372134239162715703140474610478227426785 := rfl
  have hBridge23 : ((q11EdgeS001G033082P02LogY ^ 2) * q11EdgeS001G033082P02LogH1) = N3.frac (519342064291647670158897837229131444578201366707794270535582533127117859242207483806224426346380067432794670717126839782547) (625824133172654667766679409950552597959835996245702950795147341342321277216174579022483551605857708886833271284138477953023385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (625824133172654667766679409950552597959835996245702950795147341342321277216174579022483551605857708886833271284138477953023385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (625824133172654667766679409950552597959835996245702950795147341342321277216174579022483551605857708886833271284138477953023385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 625824133172654667766679409950552597959835996245702950795147341342321277216174579022483551605857708886833271284138477953023385 + (519342064291647670158897837229131444578201366707794270535582533127117859242207483806224426346380067432794670717126839782547 : Int) * 1) * (625824133172654667766679409950552597959835996245702950795147341342321277216174579022483551605857708886833271284138477953023385 : Int) = (626343475236946315436838307787781729404414197612410745065682923875448395075416786506289776032204088954266065954855604792805932 : Int) * 1 * 625824133172654667766679409950552597959835996245702950795147341342321277216174579022483551605857708886833271284138477953023385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082P02LogY ^ 2) * q11EdgeS001G033082P02LogH1)) = N3.frac (626343475236946315436838307787781729404414197612410745065682923875448395075416786506289776032204088954266065954855604792805932) (625824133172654667766679409950552597959835996245702950795147341342321277216174579022483551605857708886833271284138477953023385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (625824133172654667766679409950552597959835996245702950795147341342321277216174579022483551605857708886833271284138477953023385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (625824133172654667766679409950552597959835996245702950795147341342321277216174579022483551605857708886833271284138477953023385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (626343475236946315436838307787781729404414197612410745065682923875448395075416786506289776032204088954266065954855604792805932 : Int) * 625824133172654667766679409950552597959835996245702950795147341342321277216174579022483551605857708886833271284138477953023385 = (626343475236946315436838307787781729404414197612410745065682923875448395075416786506289776032204088954266065954855604792805932 : Int) * 625824133172654667766679409950552597959835996245702950795147341342321277216174579022483551605857708886833271284138477953023385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G033082P02LogY ^ 2) * q11EdgeS001G033082P02LogH1)) = q11EdgeS001G033082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G033082P02LogY ^ 2) 0 5 q11EdgeS001G033082P02LogH1 q11EdgeS001G033082P02LogH0 q11EdgeS001G033082P02LogH1_exact hBridge32
theorem q11EdgeS001G033082P02LogP0_exact : (q11EdgeS001G033082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G033082P02LogP0 := by
  have hBridge1 : q11EdgeS001G033082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G033082P02LogP1_exact : (q11EdgeS001G033082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G033082P02LogP1 := by
  have hBridge1 : q11EdgeS001G033082P02LogP1 = N3.frac (10906171988688164435641) (4387309933177126306264761) := rfl
  have hBridge2 : q11EdgeS001G033082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082P02LogY = N3.frac (-104432619371) (2094590636181) := rfl
  have hInt4 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104432619371 : Int) * (-104432619371 : Int) * (4387309933177126306264761 : Int) = (10906171988688164435641 : Int) * 2094590636181 * 2094590636181 := rfl
  have hBridge8 : (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogY) = N3.frac (10906171988688164435641) (4387309933177126306264761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P02LogY ^ 2) = (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogY) := pow_two q11EdgeS001G033082P02LogY
  have hBridge10 : (q11EdgeS001G033082P02LogY ^ 2) = N3.frac (10906171988688164435641) (4387309933177126306264761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10906171988688164435641 : Int) * (4387309933177126306264761 : Int) = (10906171988688164435641 : Int) * 1 * 4387309933177126306264761 := rfl
  have hBridge15 : (q11EdgeS001G033082P02LogP0 * (q11EdgeS001G033082P02LogY ^ 2)) = N3.frac (10906171988688164435641) (4387309933177126306264761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10906171988688164435641 : Int) * 4387309933177126306264761 = (10906171988688164435641 : Int) * 4387309933177126306264761 := rfl
  have hBridge19 : (q11EdgeS001G033082P02LogP0 * (q11EdgeS001G033082P02LogY ^ 2)) = q11EdgeS001G033082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P02LogY ^ 2) 0 q11EdgeS001G033082P02LogP0 q11EdgeS001G033082P02LogP1 q11EdgeS001G033082P02LogP0_exact hBridge19
theorem q11EdgeS001G033082P02LogP2_exact : (q11EdgeS001G033082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G033082P02LogP2 := by
  have hBridge1 : q11EdgeS001G033082P02LogP2 = N3.frac (118944587446846351526724976339097096031080881) (19248488449754680494773345854713023911875830387121) := rfl
  have hBridge2 : q11EdgeS001G033082P02LogP1 = N3.frac (10906171988688164435641) (4387309933177126306264761) := rfl
  have hBridge3 : q11EdgeS001G033082P02LogY = N3.frac (-104432619371) (2094590636181) := rfl
  have hInt4 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104432619371 : Int) * (-104432619371 : Int) * (4387309933177126306264761 : Int) = (10906171988688164435641 : Int) * 2094590636181 * 2094590636181 := rfl
  have hBridge8 : (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogY) = N3.frac (10906171988688164435641) (4387309933177126306264761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P02LogY ^ 2) = (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogY) := pow_two q11EdgeS001G033082P02LogY
  have hBridge10 : (q11EdgeS001G033082P02LogY ^ 2) = N3.frac (10906171988688164435641) (4387309933177126306264761) := hBridge9.trans hBridge8
  have hInt11 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19248488449754680494773345854713023911875830387121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10906171988688164435641 : Int) * (10906171988688164435641 : Int) * (19248488449754680494773345854713023911875830387121 : Int) = (118944587446846351526724976339097096031080881 : Int) * 4387309933177126306264761 * 4387309933177126306264761 := rfl
  have hBridge15 : (q11EdgeS001G033082P02LogP1 * (q11EdgeS001G033082P02LogY ^ 2)) = N3.frac (118944587446846351526724976339097096031080881) (19248488449754680494773345854713023911875830387121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19248488449754680494773345854713023911875830387121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19248488449754680494773345854713023911875830387121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (118944587446846351526724976339097096031080881 : Int) * 19248488449754680494773345854713023911875830387121 = (118944587446846351526724976339097096031080881 : Int) * 19248488449754680494773345854713023911875830387121 := rfl
  have hBridge19 : (q11EdgeS001G033082P02LogP1 * (q11EdgeS001G033082P02LogY ^ 2)) = q11EdgeS001G033082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P02LogY ^ 2) 1 q11EdgeS001G033082P02LogP1 q11EdgeS001G033082P02LogP2 q11EdgeS001G033082P02LogP1_exact hBridge19
theorem q11EdgeS001G033082P02LogP3_exact : (q11EdgeS001G033082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G033082P02LogP3 := by
  have hBridge1 : q11EdgeS001G033082P02LogP3 = N3.frac (1297230127818865552853679562913052130017734113058292183468590079721) (84449084574253894808245417064721778694021763757479108863978449434150543081) := rfl
  have hBridge2 : q11EdgeS001G033082P02LogP2 = N3.frac (118944587446846351526724976339097096031080881) (19248488449754680494773345854713023911875830387121) := rfl
  have hBridge3 : q11EdgeS001G033082P02LogY = N3.frac (-104432619371) (2094590636181) := rfl
  have hInt4 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104432619371 : Int) * (-104432619371 : Int) * (4387309933177126306264761 : Int) = (10906171988688164435641 : Int) * 2094590636181 * 2094590636181 := rfl
  have hBridge8 : (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogY) = N3.frac (10906171988688164435641) (4387309933177126306264761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P02LogY ^ 2) = (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogY) := pow_two q11EdgeS001G033082P02LogY
  have hBridge10 : (q11EdgeS001G033082P02LogY ^ 2) = N3.frac (10906171988688164435641) (4387309933177126306264761) := hBridge9.trans hBridge8
  have hInt11 : (19248488449754680494773345854713023911875830387121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (84449084574253894808245417064721778694021763757479108863978449434150543081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118944587446846351526724976339097096031080881 : Int) * (10906171988688164435641 : Int) * (84449084574253894808245417064721778694021763757479108863978449434150543081 : Int) = (1297230127818865552853679562913052130017734113058292183468590079721 : Int) * 19248488449754680494773345854713023911875830387121 * 4387309933177126306264761 := rfl
  have hBridge15 : (q11EdgeS001G033082P02LogP2 * (q11EdgeS001G033082P02LogY ^ 2)) = N3.frac (1297230127818865552853679562913052130017734113058292183468590079721) (84449084574253894808245417064721778694021763757479108863978449434150543081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (84449084574253894808245417064721778694021763757479108863978449434150543081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (84449084574253894808245417064721778694021763757479108863978449434150543081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1297230127818865552853679562913052130017734113058292183468590079721 : Int) * 84449084574253894808245417064721778694021763757479108863978449434150543081 = (1297230127818865552853679562913052130017734113058292183468590079721 : Int) * 84449084574253894808245417064721778694021763757479108863978449434150543081 := rfl
  have hBridge19 : (q11EdgeS001G033082P02LogP2 * (q11EdgeS001G033082P02LogY ^ 2)) = q11EdgeS001G033082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P02LogY ^ 2) 2 q11EdgeS001G033082P02LogP2 q11EdgeS001G033082P02LogP3 q11EdgeS001G033082P02LogP2_exact hBridge19
theorem q11EdgeS001G033082P02LogP4_exact : (q11EdgeS001G033082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G033082P02LogP4 := by
  have hBridge1 : q11EdgeS001G033082P02LogP4 = N3.frac (14147814882900478669277905419222820673445461800074838173698847134279800977409173163736161) (370504307600339343174230247764242688055138848296661879505695847719829192630430397767466520722668641) := rfl
  have hBridge2 : q11EdgeS001G033082P02LogP3 = N3.frac (1297230127818865552853679562913052130017734113058292183468590079721) (84449084574253894808245417064721778694021763757479108863978449434150543081) := rfl
  have hBridge3 : q11EdgeS001G033082P02LogY = N3.frac (-104432619371) (2094590636181) := rfl
  have hInt4 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104432619371 : Int) * (-104432619371 : Int) * (4387309933177126306264761 : Int) = (10906171988688164435641 : Int) * 2094590636181 * 2094590636181 := rfl
  have hBridge8 : (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogY) = N3.frac (10906171988688164435641) (4387309933177126306264761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P02LogY ^ 2) = (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogY) := pow_two q11EdgeS001G033082P02LogY
  have hBridge10 : (q11EdgeS001G033082P02LogY ^ 2) = N3.frac (10906171988688164435641) (4387309933177126306264761) := hBridge9.trans hBridge8
  have hInt11 : (84449084574253894808245417064721778694021763757479108863978449434150543081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (370504307600339343174230247764242688055138848296661879505695847719829192630430397767466520722668641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1297230127818865552853679562913052130017734113058292183468590079721 : Int) * (10906171988688164435641 : Int) * (370504307600339343174230247764242688055138848296661879505695847719829192630430397767466520722668641 : Int) = (14147814882900478669277905419222820673445461800074838173698847134279800977409173163736161 : Int) * 84449084574253894808245417064721778694021763757479108863978449434150543081 * 4387309933177126306264761 := rfl
  have hBridge15 : (q11EdgeS001G033082P02LogP3 * (q11EdgeS001G033082P02LogY ^ 2)) = N3.frac (14147814882900478669277905419222820673445461800074838173698847134279800977409173163736161) (370504307600339343174230247764242688055138848296661879505695847719829192630430397767466520722668641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (370504307600339343174230247764242688055138848296661879505695847719829192630430397767466520722668641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (370504307600339343174230247764242688055138848296661879505695847719829192630430397767466520722668641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14147814882900478669277905419222820673445461800074838173698847134279800977409173163736161 : Int) * 370504307600339343174230247764242688055138848296661879505695847719829192630430397767466520722668641 = (14147814882900478669277905419222820673445461800074838173698847134279800977409173163736161 : Int) * 370504307600339343174230247764242688055138848296661879505695847719829192630430397767466520722668641 := rfl
  have hBridge19 : (q11EdgeS001G033082P02LogP3 * (q11EdgeS001G033082P02LogY ^ 2)) = q11EdgeS001G033082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P02LogY ^ 2) 3 q11EdgeS001G033082P02LogP3 q11EdgeS001G033082P02LogP4 q11EdgeS001G033082P02LogP3_exact hBridge19
theorem q11EdgeS001G033082P02LogP5_exact : (q11EdgeS001G033082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G033082P02LogP5 := by
  have hBridge1 : q11EdgeS001G033082P02LogP5 = N3.frac (154298502377034723699114756675053712026888238831270000168268569947144310241688934557185240361417005721588914201) (1625517229019882253939427038832604150545028561677150521545837250239795525236817088370087147028201841264502003335424618059801) := rfl
  have hBridge2 : q11EdgeS001G033082P02LogP4 = N3.frac (14147814882900478669277905419222820673445461800074838173698847134279800977409173163736161) (370504307600339343174230247764242688055138848296661879505695847719829192630430397767466520722668641) := rfl
  have hBridge3 : q11EdgeS001G033082P02LogY = N3.frac (-104432619371) (2094590636181) := rfl
  have hInt4 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104432619371 : Int) * (-104432619371 : Int) * (4387309933177126306264761 : Int) = (10906171988688164435641 : Int) * 2094590636181 * 2094590636181 := rfl
  have hBridge8 : (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogY) = N3.frac (10906171988688164435641) (4387309933177126306264761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P02LogY ^ 2) = (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogY) := pow_two q11EdgeS001G033082P02LogY
  have hBridge10 : (q11EdgeS001G033082P02LogY ^ 2) = N3.frac (10906171988688164435641) (4387309933177126306264761) := hBridge9.trans hBridge8
  have hInt11 : (370504307600339343174230247764242688055138848296661879505695847719829192630430397767466520722668641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1625517229019882253939427038832604150545028561677150521545837250239795525236817088370087147028201841264502003335424618059801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14147814882900478669277905419222820673445461800074838173698847134279800977409173163736161 : Int) * (10906171988688164435641 : Int) * (1625517229019882253939427038832604150545028561677150521545837250239795525236817088370087147028201841264502003335424618059801 : Int) = (154298502377034723699114756675053712026888238831270000168268569947144310241688934557185240361417005721588914201 : Int) * 370504307600339343174230247764242688055138848296661879505695847719829192630430397767466520722668641 * 4387309933177126306264761 := rfl
  have hBridge15 : (q11EdgeS001G033082P02LogP4 * (q11EdgeS001G033082P02LogY ^ 2)) = N3.frac (154298502377034723699114756675053712026888238831270000168268569947144310241688934557185240361417005721588914201) (1625517229019882253939427038832604150545028561677150521545837250239795525236817088370087147028201841264502003335424618059801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1625517229019882253939427038832604150545028561677150521545837250239795525236817088370087147028201841264502003335424618059801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1625517229019882253939427038832604150545028561677150521545837250239795525236817088370087147028201841264502003335424618059801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (154298502377034723699114756675053712026888238831270000168268569947144310241688934557185240361417005721588914201 : Int) * 1625517229019882253939427038832604150545028561677150521545837250239795525236817088370087147028201841264502003335424618059801 = (154298502377034723699114756675053712026888238831270000168268569947144310241688934557185240361417005721588914201 : Int) * 1625517229019882253939427038832604150545028561677150521545837250239795525236817088370087147028201841264502003335424618059801 := rfl
  have hBridge19 : (q11EdgeS001G033082P02LogP4 * (q11EdgeS001G033082P02LogY ^ 2)) = q11EdgeS001G033082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P02LogY ^ 2) 4 q11EdgeS001G033082P02LogP4 q11EdgeS001G033082P02LogP5 q11EdgeS001G033082P02LogP4_exact hBridge19
theorem q11EdgeS001G033082P02LogP6_exact : (q11EdgeS001G033082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G033082P02LogP6 := by
  have hBridge1 : q11EdgeS001G033082P02LogP6 = N3.frac (1682806004520950259919148697280368486921650588508596413392627305107454432425284065334194934516953106962438211523738904698933135437841) (7131647885429487129744897939066838618523425540189533525611001426284053150807609800901487809350355395693775832631820914061930371746816795527236972561) := rfl
  have hBridge2 : q11EdgeS001G033082P02LogP5 = N3.frac (154298502377034723699114756675053712026888238831270000168268569947144310241688934557185240361417005721588914201) (1625517229019882253939427038832604150545028561677150521545837250239795525236817088370087147028201841264502003335424618059801) := rfl
  have hBridge3 : q11EdgeS001G033082P02LogY = N3.frac (-104432619371) (2094590636181) := rfl
  have hInt4 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104432619371 : Int) * (-104432619371 : Int) * (4387309933177126306264761 : Int) = (10906171988688164435641 : Int) * 2094590636181 * 2094590636181 := rfl
  have hBridge8 : (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogY) = N3.frac (10906171988688164435641) (4387309933177126306264761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P02LogY ^ 2) = (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogY) := pow_two q11EdgeS001G033082P02LogY
  have hBridge10 : (q11EdgeS001G033082P02LogY ^ 2) = N3.frac (10906171988688164435641) (4387309933177126306264761) := hBridge9.trans hBridge8
  have hInt11 : (1625517229019882253939427038832604150545028561677150521545837250239795525236817088370087147028201841264502003335424618059801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7131647885429487129744897939066838618523425540189533525611001426284053150807609800901487809350355395693775832631820914061930371746816795527236972561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (154298502377034723699114756675053712026888238831270000168268569947144310241688934557185240361417005721588914201 : Int) * (10906171988688164435641 : Int) * (7131647885429487129744897939066838618523425540189533525611001426284053150807609800901487809350355395693775832631820914061930371746816795527236972561 : Int) = (1682806004520950259919148697280368486921650588508596413392627305107454432425284065334194934516953106962438211523738904698933135437841 : Int) * 1625517229019882253939427038832604150545028561677150521545837250239795525236817088370087147028201841264502003335424618059801 * 4387309933177126306264761 := rfl
  have hBridge15 : (q11EdgeS001G033082P02LogP5 * (q11EdgeS001G033082P02LogY ^ 2)) = N3.frac (1682806004520950259919148697280368486921650588508596413392627305107454432425284065334194934516953106962438211523738904698933135437841) (7131647885429487129744897939066838618523425540189533525611001426284053150807609800901487809350355395693775832631820914061930371746816795527236972561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7131647885429487129744897939066838618523425540189533525611001426284053150807609800901487809350355395693775832631820914061930371746816795527236972561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7131647885429487129744897939066838618523425540189533525611001426284053150807609800901487809350355395693775832631820914061930371746816795527236972561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1682806004520950259919148697280368486921650588508596413392627305107454432425284065334194934516953106962438211523738904698933135437841 : Int) * 7131647885429487129744897939066838618523425540189533525611001426284053150807609800901487809350355395693775832631820914061930371746816795527236972561 = (1682806004520950259919148697280368486921650588508596413392627305107454432425284065334194934516953106962438211523738904698933135437841 : Int) * 7131647885429487129744897939066838618523425540189533525611001426284053150807609800901487809350355395693775832631820914061930371746816795527236972561 := rfl
  have hBridge19 : (q11EdgeS001G033082P02LogP5 * (q11EdgeS001G033082P02LogY ^ 2)) = q11EdgeS001G033082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P02LogY ^ 2) 5 q11EdgeS001G033082P02LogP5 q11EdgeS001G033082P02LogP6 q11EdgeS001G033082P02LogP5_exact hBridge19
def q11EdgeS001G033082P02LogPositive : QI := ⟨((176814542267 : Rat) / 137438953472), ((1414516338139 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G033082P02LogPositive_exact : logPos q11EdgeS001G033082P02LogArgument q11EdgeS001G033082P02LogK = q11EdgeS001G033082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G033082P02LogArgument q11EdgeS001G033082P02LogK q11EdgeS001G033082P02LogDown q11EdgeS001G033082P02LogUp q11EdgeS001G033082P02LogY q11EdgeS001G033082P02LogH0 q11EdgeS001G033082P02LogP6 q11EdgeS001G033082P02LogPositive
    q11EdgeS001G033082P02LogDown_exact q11EdgeS001G033082P02LogUp_exact q11EdgeS001G033082P02LogY_exact q11EdgeS001G033082P02LogH0_exact q11EdgeS001G033082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P02LogDown = N3.frac (995079008405) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G033082P02LogUp = N3.frac (497539504203) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G033082P02LogY = N3.frac (-104432619371) (2094590636181) := rfl
  have hBridge7 : q11EdgeS001G033082P02LogH0 = N3.frac (626343475236946315436838307787781729404414197612410745065682923875448395075416786506289776032204088954266065954855604792805932) (625824133172654667766679409950552597959835996245702950795147341342321277216174579022483551605857708886833271284138477953023385) := rfl
  have hBridge8 : q11EdgeS001G033082P02LogP6 = N3.frac (1682806004520950259919148697280368486921650588508596413392627305107454432425284065334194934516953106962438211523738904698933135437841) (7131647885429487129744897939066838618523425540189533525611001426284053150807609800901487809350355395693775832631820914061930371746816795527236972561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (995079008405 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 995079008404 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G033082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2094590636181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2094590636180 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-104432619371 : Int) * 1 < (0 : Int) * 2094590636181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104432619370 rfl
  have hBridge16 : q11EdgeS001G033082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G033082P02LogY) = N3.frac (104432619371) (2094590636181) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-104432619371) (2094590636181))
  have hInt18 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (625824133172654667766679409950552597959835996245702950795147341342321277216174579022483551605857708886833271284138477953023385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1310845369239533606470028219762201667913195202062710871293556609509843486543519572137863679460721842623435199033520973350124294619520092685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-104432619371 : Int) * (626343475236946315436838307787781729404414197612410745065682923875448395075416786506289776032204088954266065954855604792805932 : Int) * (1310845369239533606470028219762201667913195202062710871293556609509843486543519572137863679460721842623435199033520973350124294619520092685 : Int) = (-65410689744929378596376236588873154391319306426485268325154981183259070454863832104395329077800008259950693492525017044593105215626908772 : Int) * 2094590636181 * 625824133172654667766679409950552597959835996245702950795147341342321277216174579022483551605857708886833271284138477953023385 := rfl
  have hBridge22 : (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogH0) = N3.frac (-65410689744929378596376236588873154391319306426485268325154981183259070454863832104395329077800008259950693492525017044593105215626908772) (1310845369239533606470028219762201667913195202062710871293556609509843486543519572137863679460721842623435199033520973350124294619520092685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1310845369239533606470028219762201667913195202062710871293556609509843486543519572137863679460721842623435199033520973350124294619520092685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1310845369239533606470028219762201667913195202062710871293556609509843486543519572137863679460721842623435199033520973350124294619520092685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-65410689744929378596376236588873154391319306426485268325154981183259070454863832104395329077800008259950693492525017044593105215626908772 : Int) * (1310845369239533606470028219762201667913195202062710871293556609509843486543519572137863679460721842623435199033520973350124294619520092685 : Int) = (-130821379489858757192752473177746308782638612852970536650309962366518140909727664208790658155600016519901386985050034089186210431253817544 : Int) * 1 * 1310845369239533606470028219762201667913195202062710871293556609509843486543519572137863679460721842623435199033520973350124294619520092685 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogH0)) = N3.frac (-130821379489858757192752473177746308782638612852970536650309962366518140909727664208790658155600016519901386985050034089186210431253817544) (1310845369239533606470028219762201667913195202062710871293556609509843486543519572137863679460721842623435199033520973350124294619520092685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7131647885429487129744897939066838618523425540189533525611001426284053150807609800901487809350355395693775832631820914061930371746816795527236972561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14937882881360632847508917462428925275453441073076978610727175334212813263965328946806258097896576948584671909134288747929439666190090820005051085669689430829541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (104432619371 : Int) * (1682806004520950259919148697280368486921650588508596413392627305107454432425284065334194934516953106962438211523738904698933135437841 : Int) * (14937882881360632847508917462428925275453441073076978610727175334212813263965328946806258097896576948584671909134288747929439666190090820005051085669689430829541 : Int) = (175739838945369703689359973137431225065311927408776395801288014131948272996196531191597475507125233566064159738164610965208127482959640583018011 : Int) * 2094590636181 * 7131647885429487129744897939066838618523425540189533525611001426284053150807609800901487809350355395693775832631820914061930371746816795527236972561 := rfl
  have hBridge32 : ((-q11EdgeS001G033082P02LogY) * q11EdgeS001G033082P02LogP6) = N3.frac (175739838945369703689359973137431225065311927408776395801288014131948272996196531191597475507125233566064159738164610965208127482959640583018011) (14937882881360632847508917462428925275453441073076978610727175334212813263965328946806258097896576948584671909134288747929439666190090820005051085669689430829541) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2094590636181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-104432619371 : Int) * (-104432619371 : Int) * (4387309933177126306264761 : Int) = (10906171988688164435641 : Int) * 2094590636181 * 2094590636181 := rfl
  have hBridge37 : (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogY) = N3.frac (10906171988688164435641) (4387309933177126306264761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G033082P02LogY ^ 2) = (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogY) := pow_two q11EdgeS001G033082P02LogY
  have hBridge39 : (q11EdgeS001G033082P02LogY ^ 2) = N3.frac (10906171988688164435641) (4387309933177126306264761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4387309933177126306264761 - (10906171988688164435641 : Int) * 1) * (4387309933177126306264761 : Int) = (4376403761188438141829120 : Int) * 1 * 4387309933177126306264761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G033082P02LogY ^ 2)) = N3.frac (4376403761188438141829120) (4387309933177126306264761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14937882881360632847508917462428925275453441073076978610727175334212813263965328946806258097896576948584671909134288747929439666190090820005051085669689430829541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4387309933177126306264761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14900749621496991820379558035837801815173348170837146273069384646406676133536684232631891409431010127148040914926267893344542893287326418864406005240637916446720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4376403761188438141829120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (175739838945369703689359973137431225065311927408776395801288014131948272996196531191597475507125233566064159738164610965208127482959640583018011 : Int) * 4387309933177126306264761 * (14900749621496991820379558035837801815173348170837146273069384646406676133536684232631891409431010127148040914926267893344542893287326418864406005240637916446720 : Int) = (175739838945369703689359973137431225065311927408776395801288014131948272996196531191597475507125233566064159738164610965208127482959640583018011 : Int) * 14937882881360632847508917462428925275453441073076978610727175334212813263965328946806258097896576948584671909134288747929439666190090820005051085669689430829541 * (4376403761188438141829120 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G033082P02LogY) * q11EdgeS001G033082P02LogP6) / ((1 : Rat) - (q11EdgeS001G033082P02LogY ^ 2))) = N3.frac (175739838945369703689359973137431225065311927408776395801288014131948272996196531191597475507125233566064159738164610965208127482959640583018011) (14900749621496991820379558035837801815173348170837146273069384646406676133536684232631891409431010127148040914926267893344542893287326418864406005240637916446720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14900749621496991820379558035837801815173348170837146273069384646406676133536684232631891409431010127148040914926267893344542893287326418864406005240637916446720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7450374810748495910189779017918900907586674085418573136534692323203338066768342116315945704715505063574020457463133946672271446643663209432203002620318958223360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (175739838945369703689359973137431225065311927408776395801288014131948272996196531191597475507125233566064159738164610965208127482959640583018011 : Int) * (7450374810748495910189779017918900907586674085418573136534692323203338066768342116315945704715505063574020457463133946672271446643663209432203002620318958223360 : Int) = (175739838945369703689359973137431225065311927408776395801288014131948272996196531191597475507125233566064159738164610965208127482959640583018011 : Int) * 1 * 14900749621496991820379558035837801815173348170837146273069384646406676133536684232631891409431010127148040914926267893344542893287326418864406005240637916446720 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G033082P02LogY) * q11EdgeS001G033082P02LogP6) / ((1 : Rat) - (q11EdgeS001G033082P02LogY ^ 2)))) = N3.frac (175739838945369703689359973137431225065311927408776395801288014131948272996196531191597475507125233566064159738164610965208127482959640583018011) (7450374810748495910189779017918900907586674085418573136534692323203338066768342116315945704715505063574020457463133946672271446643663209432203002620318958223360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G033082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G033082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G033082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G033082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((497539504203 : Int) * 1099511627776 - (995079008405 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G033082P02LogUp - q11EdgeS001G033082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (995079008405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (995079008405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (995079008405 : Int) = (1 : Int) * 1099511627776 * (995079008405 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G033082P02LogUp - q11EdgeS001G033082P02LogDown) / q11EdgeS001G033082P02LogDown) = N3.frac (1) (995079008405) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1310845369239533606470028219762201667913195202062710871293556609509843486543519572137863679460721842623435199033520973350124294619520092685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7450374810748495910189779017918900907586674085418573136534692323203338066768342116315945704715505063574020457463133946672271446643663209432203002620318958223360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (114735772085526837016922596875951073976834780915446026302634261777331406228232468591265563852618777979039915044932262778752980278312413425255926240352911956639744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-130821379489858757192752473177746308782638612852970536650309962366518140909727664208790658155600016519901386985050034089186210431253817544 : Int) * 7450374810748495910189779017918900907586674085418573136534692323203338066768342116315945704715505063574020457463133946672271446643663209432203002620318958223360 - (175739838945369703689359973137431225065311927408776395801288014131948272996196531191597475507125233566064159738164610965208127482959640583018011 : Int) * 1310845369239533606470028219762201667913195202062710871293556609509843486543519572137863679460721842623435199033520973350124294619520092685) * (114735772085526837016922596875951073976834780915446026302634261777331406228232468591265563852618777979039915044932262778752980278312413425255926240352911956639744 : Int) = (-11450543544865559986388296964248335110996161603467038194549655336344698541469252556847987670720248029384299363589397167885216006804492884319077866656579196598995 : Int) * 1310845369239533606470028219762201667913195202062710871293556609509843486543519572137863679460721842623435199033520973350124294619520092685 * 7450374810748495910189779017918900907586674085418573136534692323203338066768342116315945704715505063574020457463133946672271446643663209432203002620318958223360 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082P02LogY) * q11EdgeS001G033082P02LogP6) / ((1 : Rat) - (q11EdgeS001G033082P02LogY ^ 2))))) = N3.frac (-11450543544865559986388296964248335110996161603467038194549655336344698541469252556847987670720248029384299363589397167885216006804492884319077866656579196598995) (114735772085526837016922596875951073976834780915446026302634261777331406228232468591265563852618777979039915044932262778752980278312413425255926240352911956639744) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G033082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (114735772085526837016922596875951073976834780915446026302634261777331406228232468591265563852618777979039915044932262778752980278312413425255926240352911956639744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (54710279505504053600751207769370591152589216668818486357991343392053320993534311576493055273351086606521565935579425229431619776874739372852290268112617472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-11450543544865559986388296964248335110996161603467038194549655336344698541469252556847987670720248029384299363589397167885216006804492884319077866656579196598995 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 114735772085526837016922596875951073976834780915446026302634261777331406228232468591265563852618777979039915044932262778752980278312413425255926240352911956639744) * (54710279505504053600751207769370591152589216668818486357991343392053320993534311576493055273351086606521565935579425229431619776874739372852290268112617472000000000000000000000 : Int) = (70384507329958556462320402108780080759391703224027557913388032118566861224071842505521445204290817081067141304261783430668805630264671171094217518288886976529087187156219808273 : Int) * 114735772085526837016922596875951073976834780915446026302634261777331406228232468591265563852618777979039915044932262778752980278312413425255926240352911956639744 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082P02LogY) * q11EdgeS001G033082P02LogP6) / ((1 : Rat) - (q11EdgeS001G033082P02LogY ^ 2))))) + ((q11EdgeS001G033082P02LogK : Rat) * L2.lo)) = N3.frac (70384507329958556462320402108780080759391703224027557913388032118566861224071842505521445204290817081067141304261783430668805630264671171094217518288886976529087187156219808273) (54710279505504053600751207769370591152589216668818486357991343392053320993534311576493055273351086606521565935579425229431619776874739372852290268112617472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1310845369239533606470028219762201667913195202062710871293556609509843486543519572137863679460721842623435199033520973350124294619520092685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7450374810748495910189779017918900907586674085418573136534692323203338066768342116315945704715505063574020457463133946672271446643663209432203002620318958223360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (191226286809211395028204328126585123294724634859076710504390436295552343713720780985442606421031296631733191741553771297921633797187355708759877067254853261066240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-130821379489858757192752473177746308782638612852970536650309962366518140909727664208790658155600016519901386985050034089186210431253817544 : Int) * 7450374810748495910189779017918900907586674085418573136534692323203338066768342116315945704715505063574020457463133946672271446643663209432203002620318958223360 + (175739838945369703689359973137431225065311927408776395801288014131948272996196531191597475507125233566064159738164610965208127482959640583018011 : Int) * 1310845369239533606470028219762201667913195202062710871293556609509843486543519572137863679460721842623435199033520973350124294619520092685) * (191226286809211395028204328126585123294724634859076710504390436295552343713720780985442606421031296631733191741553771297921633797187355708759877067254853261066240 : Int) = (-19084239241442590956002095744769102464514981617642176971570485243386179769664028821401965646445145546970089573553672221848493452224125259847918985832748732740427 : Int) * 1310845369239533606470028219762201667913195202062710871293556609509843486543519572137863679460721842623435199033520973350124294619520092685 * 7450374810748495910189779017918900907586674085418573136534692323203338066768342116315945704715505063574020457463133946672271446643663209432203002620318958223360 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P02LogY) * q11EdgeS001G033082P02LogP6) / ((1 : Rat) - (q11EdgeS001G033082P02LogY ^ 2))))) = N3.frac (-19084239241442590956002095744769102464514981617642176971570485243386179769664028821401965646445145546970089573553672221848493452224125259847918985832748732740427) (191226286809211395028204328126585123294724634859076710504390436295552343713720780985442606421031296631733191741553771297921633797187355708759877067254853261066240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (191226286809211395028204328126585123294724634859076710504390436295552343713720780985442606421031296631733191741553771297921633797187355708759877067254853261066240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (995079008405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (191226286809211395028204328126585123294724634859076710504390436295552343713720780985442606421031296631733191741553771297921633797187355708759877067254853261066240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-19084239241442590956002095744769102464514981617642176971570485243386179769664028821401965646445145546970089573553672221848493452224125259847918985832748732740427 : Int) * 995079008405 + (1 : Int) * 191226286809211395028204328126585123294724634859076710504390436295552343713720780985442606421031296631733191741553771297921633797187355708759877067254853261066240) * (191226286809211395028204328126585123294724634859076710504390436295552343713720780985442606421031296631733191741553771297921633797187355708759877067254853261066240 : Int) = (-19084239241250418992576070230782313593412662443305534378811924648329215815202352606284038132228423206905149977415158710662599960571214449294714674407145700684619 : Int) * 191226286809211395028204328126585123294724634859076710504390436295552343713720780985442606421031296631733191741553771297921633797187355708759877067254853261066240 * 995079008405 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P02LogY) * q11EdgeS001G033082P02LogP6) / ((1 : Rat) - (q11EdgeS001G033082P02LogY ^ 2))))) + ((q11EdgeS001G033082P02LogUp - q11EdgeS001G033082P02LogDown) / q11EdgeS001G033082P02LogDown)) = N3.frac (-19084239241250418992576070230782313593412662443305534378811924648329215815202352606284038132228423206905149977415158710662599960571214449294714674407145700684619) (191226286809211395028204328126585123294724634859076710504390436295552343713720780985442606421031296631733191741553771297921633797187355708759877067254853261066240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G033082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (191226286809211395028204328126585123294724634859076710504390436295552343713720780985442606421031296631733191741553771297921633797187355708759877067254853261066240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (18236759835168017866917069256456863717529738889606162119330447797351106997844770525497685091117028868840521978526475076477206592291579790950763422704205824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-19084239241250418992576070230782313593412662443305534378811924648329215815202352606284038132228423206905149977415158710662599960571214449294714674407145700684619 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 191226286809211395028204328126585123294724634859076710504390436295552343713720780985442606421031296631733191741553771297921633797187355708759877067254853261066240) * (18236759835168017866917069256456863717529738889606162119330447797351106997844770525497685091117028868840521978526475076477206592291579790950763422704205824000000000000000000000 : Int) = (23461502443337846627734547025868473776769993866429561114055905094575054050244938877546236905560263739525136633771379334551442929215819742854807453073420922540134383074402253989 : Int) * 191226286809211395028204328126585123294724634859076710504390436295552343713720780985442606421031296631733191741553771297921633797187355708759877067254853261066240 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P02LogY) * q11EdgeS001G033082P02LogP6) / ((1 : Rat) - (q11EdgeS001G033082P02LogY ^ 2))))) + ((q11EdgeS001G033082P02LogUp - q11EdgeS001G033082P02LogDown) / q11EdgeS001G033082P02LogDown)) + ((q11EdgeS001G033082P02LogK : Rat) * L2.hi)) = N3.frac (23461502443337846627734547025868473776769993866429561114055905094575054050244938877546236905560263739525136633771379334551442929215819742854807453073420922540134383074402253989) (18236759835168017866917069256456863717529738889606162119330447797351106997844770525497685091117028868840521978526475076477206592291579790950763422704205824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (54710279505504053600751207769370591152589216668818486357991343392053320993534311576493055273351086606521565935579425229431619776874739372852290268112617472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1414516338136 : Int) * 54710279505504053600751207769370591152589216668818486357991343392053320993534311576493055273351086606521565935579425229431619776874739372852290268112617472000000000000000000000 ≤ (70384507329958556462320402108780080759391703224027557913388032118566861224071842505521445204290817081067141304261783430668805630264671171094217518288886976529087187156219808273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51893190266245579970248198673411434021829819263198982488234802938399684360760682150561616339717342887591734964217659482128496988780502923219855223210247569560401797100861390848 rfl
  have hInt115 : (70384507329958556462320402108780080759391703224027557913388032118566861224071842505521445204290817081067141304261783430668805630264671171094217518288886976529087187156219808273 : Int) * 1099511627776 < ((1414516338136 : Int)+1) * 54710279505504053600751207769370591152589216668818486357991343392053320993534311576493055273351086606521565935579425229431619776874739372852290268112617472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2817089239258473630503009095959157130759397405619503869756540453653636632773629425931438933633743718929830971361765747303122788094236449632435044902369902439598202899138609151 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082P02LogY) * q11EdgeS001G033082P02LogP6) / ((1 : Rat) - (q11EdgeS001G033082P02LogY ^ 2))))) + ((q11EdgeS001G033082P02LogK : Rat) * L2.lo))) = N3.frac (1414516338136) 1099511627776 := root129_rdn_cert (1414516338136 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (18236759835168017866917069256456863717529738889606162119330447797351106997844770525497685091117028868840521978526475076477206592291579790950763422704205824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1414516338139 : Int)-1) * 18236759835168017866917069256456863717529738889606162119330447797351106997844770525497685091117028868840521978526475076477206592291579790950763422704205824000000000000000000000 < (23461502443337846627734547025868473776769993866429561114055905094575054050244938877546236905560263739525136633771379334551442929215819742854807453073420922540134383074402253989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 975847283753487672363904300866558390503991725605801324333138915982974876589801653154221942424410493002271709962923960052528809769661816709140886985848511921565601648779198463 rfl
  have hInt119 : (23461502443337846627734547025868473776769993866429561114055905094575054050244938877546236905560263739525136633771379334551442929215819742854807453073420922540134383074402253989 : Int) * 1099511627776 ≤ (1414516338139 : Int) * 18236759835168017866917069256456863717529738889606162119330447797351106997844770525497685091117028868840521978526475076477206592291579790950763422704205824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17260912551414530194553164955590305327025747164000360794997308881368132121254968872343463148692618375838250268563551116424677782521917974241622535718357312078434398351220801536 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P02LogY) * q11EdgeS001G033082P02LogP6) / ((1 : Rat) - (q11EdgeS001G033082P02LogY ^ 2))))) + ((q11EdgeS001G033082P02LogUp - q11EdgeS001G033082P02LogDown) / q11EdgeS001G033082P02LogDown)) + ((q11EdgeS001G033082P02LogK : Rat) * L2.hi))) = N3.frac (1414516338139) 1099511627776 := root129_rup_cert (1414516338139 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G033082P02LogPositive.lo = N3.frac (176814542267) (137438953472) := rfl
  have hBridge122 : q11EdgeS001G033082P02LogPositive.hi = N3.frac (1414516338139) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1414516338136 : Int) * 137438953472 = (176814542267 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G033082P02LogY) * q11EdgeS001G033082P02LogP6) / ((1 : Rat) - (q11EdgeS001G033082P02LogY ^ 2))))) + ((q11EdgeS001G033082P02LogK : Rat) * L2.lo))) = q11EdgeS001G033082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1414516338139 : Int) * 1099511627776 = (1414516338139 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G033082P02LogY * q11EdgeS001G033082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G033082P02LogY) * q11EdgeS001G033082P02LogP6) / ((1 : Rat) - (q11EdgeS001G033082P02LogY ^ 2))))) + ((q11EdgeS001G033082P02LogUp - q11EdgeS001G033082P02LogDown) / q11EdgeS001G033082P02LogDown)) + ((q11EdgeS001G033082P02LogK : Rat) * L2.hi))) = q11EdgeS001G033082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G033082P02LogValue : QI := ⟨((176814542267 : Rat) / 137438953472), ((1414516338139 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G033082P02LogValue_exact : logI q11EdgeS001G033082P02LogArgument = q11EdgeS001G033082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G033082P02LogArgument q11EdgeS001G033082P02LogK q11EdgeS001G033082P02LogPositive q11EdgeS001G033082P02LogValue q11EdgeS001G033082P02LogK_exact q11EdgeS001G033082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P02LogArgument = N3.frac (91079278427540459455495396561300828607617241) (25159491064179920738934272409712206025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25159491064179920738934272409712206025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25159491064179920738934272409712206024999999 rfl
  have hInt7 : (0 : Int) * 25159491064179920738934272409712206025000000 < (91079278427540459455495396561300828607617241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91079278427540459455495396561300828607617240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G033082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082P02LogPositive.lo = N3.frac (176814542267) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G033082P02LogPositive.hi = N3.frac (1414516338139) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G033082P02LogValue.lo = N3.frac (176814542267) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G033082P02LogValue.hi = N3.frac (1414516338139) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (176814542267 : Int) * 137438953472 = (176814542267 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G033082P02LogPositive.lo = q11EdgeS001G033082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1414516338139 : Int) * 1099511627776 = (1414516338139 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G033082P02LogPositive.hi = q11EdgeS001G033082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G033082P02AtanMagnitude : Rat := ((9521646377855914585829 : Rat) / 646164594050000000000)
def q11EdgeS001G033082P02AtanReduced : Rat := ((646164594050000000000 : Rat) / 9521646377855914585829)
def q11EdgeS001G033082P02AtanRatio : Rat := ((646164594050000000000 : Rat) / 9521646377855914585829)
def q11EdgeS001G033082P02AtanDown : Rat := ((9326977925 : Rat) / 137438953472)
def q11EdgeS001G033082P02AtanUp : Rat := ((74615823401 : Rat) / 1099511627776)
def q11EdgeS001G033082P02AtanIndex : Nat := 0
theorem q11EdgeS001G033082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G033082P02AtanArgument = q11EdgeS001G033082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G033082P02AtanArgument = N3.frac (9521646377855914585829) (646164594050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt5 : (0 : Int) * 646164594050000000000 ≤ (9521646377855914585829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9521646377855914585829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G033082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G033082P02AtanMagnitude = N3.frac (9521646377855914585829) (646164594050000000000) := rfl
  have hInt8 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9521646377855914585829 : Int) * 646164594050000000000 = (9521646377855914585829 : Int) * 646164594050000000000 := rfl
  have hBridge11 : q11EdgeS001G033082P02AtanArgument = q11EdgeS001G033082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G033082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G033082P02AtanMagnitude = q11EdgeS001G033082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G033082P02AtanMagnitude = N3.frac (9521646377855914585829) (646164594050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt5 : (1 : Int) * 646164594050000000000 < (9521646377855914585829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8875481783805914585828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G033082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (646164594050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9521646377855914585829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9521646377855914585829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 646164594050000000000 * (9521646377855914585829 : Int) = (646164594050000000000 : Int) * 1 * (9521646377855914585829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G033082P02AtanMagnitude) = N3.frac (646164594050000000000) (9521646377855914585829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G033082P02AtanReduced = N3.frac (646164594050000000000) (9521646377855914585829) := rfl
  have hInt14 : (9521646377855914585829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9521646377855914585829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (646164594050000000000 : Int) * 9521646377855914585829 = (646164594050000000000 : Int) * 9521646377855914585829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G033082P02AtanMagnitude) = q11EdgeS001G033082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G033082P02AtanIndex_exact : atIdx q11EdgeS001G033082P02AtanReduced = q11EdgeS001G033082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G033082P02AtanReduced = N3.frac (646164594050000000000) (9521646377855914585829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9521646377855914585829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9521646377855914585828 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (646164594050000000000 : Int) * 8 < (1 : Int) * 9521646377855914585829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4352329625455914585828 rfl
  have hBridge13 : q11EdgeS001G033082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G033082P02AtanIndex]
theorem q11EdgeS001G033082P02AtanRatio_exact : (q11EdgeS001G033082P02AtanReduced - (q11EdgeS001G033082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G033082P02AtanReduced * ((q11EdgeS001G033082P02AtanIndex : Rat) / 4)) = q11EdgeS001G033082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G033082P02AtanReduced = N3.frac (646164594050000000000) (9521646377855914585829) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G033082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G033082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G033082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G033082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9521646377855914585829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9521646377855914585829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((646164594050000000000 : Int) * 1 - (0 : Int) * 9521646377855914585829) * (9521646377855914585829 : Int) = (646164594050000000000 : Int) * 9521646377855914585829 * 1 := rfl
  have hBridge16 : (q11EdgeS001G033082P02AtanReduced - ((q11EdgeS001G033082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (646164594050000000000) (9521646377855914585829) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9521646377855914585829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (646164594050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9521646377855914585829 * 1 := rfl
  have hBridge22 : (q11EdgeS001G033082P02AtanReduced * ((q11EdgeS001G033082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G033082P02AtanReduced * ((q11EdgeS001G033082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9521646377855914585829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9521646377855914585829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (646164594050000000000 : Int) * 1 * (9521646377855914585829 : Int) = (646164594050000000000 : Int) * 9521646377855914585829 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082P02AtanReduced - ((q11EdgeS001G033082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082P02AtanReduced * ((q11EdgeS001G033082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (646164594050000000000) (9521646377855914585829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G033082P02AtanRatio = N3.frac (646164594050000000000) (9521646377855914585829) := rfl
  have hInt35 : (9521646377855914585829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9521646377855914585829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (646164594050000000000 : Int) * 9521646377855914585829 = (646164594050000000000 : Int) * 9521646377855914585829 := rfl
  have hBridge38 : ((q11EdgeS001G033082P02AtanReduced - ((q11EdgeS001G033082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G033082P02AtanReduced * ((q11EdgeS001G033082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G033082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G033082P02AtanDown_exact : rdn q11EdgeS001G033082P02AtanRatio = q11EdgeS001G033082P02AtanDown := by
  have hBridge1 : q11EdgeS001G033082P02AtanRatio = N3.frac (646164594050000000000) (9521646377855914585829) := rfl
  have hInt2 : 0 < (9521646377855914585829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (74615823400 : Int) * 9521646377855914585829 ≤ (646164594050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7787150951099193401400 rfl
  have hInt4 : (646164594050000000000 : Int) * 1099511627776 < ((74615823400 : Int)+1) * 9521646377855914585829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734495426756721184428 rfl
  have hBridge5 : (rdn q11EdgeS001G033082P02AtanRatio) = N3.frac (74615823400) 1099511627776 := root129_rdn_cert (74615823400 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082P02AtanDown = N3.frac (9326977925) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74615823400 : Int) * 137438953472 = (9326977925 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G033082P02AtanRatio) = q11EdgeS001G033082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G033082P02AtanUp_exact : rup q11EdgeS001G033082P02AtanRatio = q11EdgeS001G033082P02AtanUp := by
  have hBridge1 : q11EdgeS001G033082P02AtanRatio = N3.frac (646164594050000000000) (9521646377855914585829) := rfl
  have hInt2 : 0 < (9521646377855914585829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((74615823401 : Int)-1) * 9521646377855914585829 < (646164594050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7787150951099193401399 rfl
  have hInt4 : (646164594050000000000 : Int) * 1099511627776 ≤ (74615823401 : Int) * 9521646377855914585829 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1734495426756721184429 rfl
  have hBridge5 : (rup q11EdgeS001G033082P02AtanRatio) = N3.frac (74615823401) 1099511627776 := root129_rup_cert (74615823401 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G033082P02AtanUp = N3.frac (74615823401) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74615823401 : Int) * 1099511627776 = (74615823401 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G033082P02AtanRatio) = q11EdgeS001G033082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G033082P02AtanH0 : Rat := ((1664049591949368939197041126143977426632314452514813325919944273070131828071628989785150233209029789482234181014457 : Rat) / (693 * 2 ^ 370))
def q11EdgeS001G033082P02AtanH1 : Rat := ((29328708161554188955846574868794309600969594873688978931648175817057335536823570167078032991 : Rat) / (693 * 2 ^ 296))
def q11EdgeS001G033082P02AtanH2 : Rat := ((4655500804524508989868838718699708824242401727455977943119637341954797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS001G033082P02AtanH3 : Rat := ((35198327510804575582424949689109370494786618319 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G033082P02AtanH4 : Rat := ((207001192591343453651999 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G033082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G033082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G033082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G033082P02AtanP1 : Rat := ((86992517213437305625 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G033082P02AtanP2 : Rat := ((7567698051130185921589499682459656640625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G033082P02AtanP3 : Rat := ((658333102979038649813825587357236611639715389262638916015625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G033082P02AtanP4 : Rat := ((57270053793079614091177939512210232250301985609577099292416535789770660400390625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G033082P02AtanP5 : Rat := ((4982066140408958785773960555776722828533722498334827574101892729449211995147239444489383697509765625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G033082P02AtanP6 : Rat := ((433402474478009507578171720653001730175519189124341558928156809514049988510867043401470629813676954112112522125244140625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G033082P02AtanH6_exact : hsum (-q11EdgeS001G033082P02AtanDown ^ 2) 6 0 = q11EdgeS001G033082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G033082P02AtanDown = N3.frac (9326977925) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9326977925 : Int) * (9326977925 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (86992517213437305625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanDown) = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P02AtanDown ^ 2) = (q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanDown) := pow_two q11EdgeS001G033082P02AtanDown
  have hBridge8 : (q11EdgeS001G033082P02AtanDown ^ 2) = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P02AtanDown ^ 2)) = N3.frac (-86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G033082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G033082P02AtanH5_exact : hsum (-q11EdgeS001G033082P02AtanDown ^ 2) 5 1 = q11EdgeS001G033082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G033082P02AtanDown = N3.frac (9326977925) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9326977925 : Int) * (9326977925 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (86992517213437305625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanDown) = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P02AtanDown ^ 2) = (q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanDown) := pow_two q11EdgeS001G033082P02AtanDown
  have hBridge8 : (q11EdgeS001G033082P02AtanDown ^ 2) = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P02AtanDown ^ 2)) = N3.frac (-86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-86992517213437305625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P02AtanDown ^ 2)) * q11EdgeS001G033082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082P02AtanDown ^ 2)) * q11EdgeS001G033082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G033082P02AtanDown ^ 2)) * q11EdgeS001G033082P02AtanH6)) = q11EdgeS001G033082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P02AtanDown ^ 2) 5 0 q11EdgeS001G033082P02AtanH6 q11EdgeS001G033082P02AtanH5 q11EdgeS001G033082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4ea9fb341a191aae : q11EdgeS001G033082P02AtanH4 = N3.frac (207001192591343453651999) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G033082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P02AtanH4_exact : hsum (-q11EdgeS001G033082P02AtanDown ^ 2) 4 2 = q11EdgeS001G033082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G033082P02AtanDown = N3.frac (9326977925) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9326977925 : Int) * (9326977925 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (86992517213437305625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanDown) = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P02AtanDown ^ 2) = (q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanDown) := pow_two q11EdgeS001G033082P02AtanDown
  have hBridge8 : (q11EdgeS001G033082P02AtanDown ^ 2) = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P02AtanDown ^ 2)) = N3.frac (-86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P02AtanH4 = N3.frac (207001192591343453651999) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4ea9fb341a191aae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-86992517213437305625 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-86992517213437305625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P02AtanDown ^ 2)) * q11EdgeS001G033082P02AtanH5) = N3.frac (-86992517213437305625) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-86992517213437305625 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207001192591343453651999 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082P02AtanDown ^ 2)) * q11EdgeS001G033082P02AtanH5)) = N3.frac (207001192591343453651999) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207001192591343453651999 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207001192591343453651999 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G033082P02AtanDown ^ 2)) * q11EdgeS001G033082P02AtanH5)) = q11EdgeS001G033082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P02AtanDown ^ 2) 4 1 q11EdgeS001G033082P02AtanH5 q11EdgeS001G033082P02AtanH4 q11EdgeS001G033082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_04ca80fb60d90c99 : q11EdgeS001G033082P02AtanH3 = N3.frac (35198327510804575582424949689109370494786618319) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G033082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P02AtanH3_exact : hsum (-q11EdgeS001G033082P02AtanDown ^ 2) 3 3 = q11EdgeS001G033082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G033082P02AtanDown = N3.frac (9326977925) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9326977925 : Int) * (9326977925 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (86992517213437305625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanDown) = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P02AtanDown ^ 2) = (q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanDown) := pow_two q11EdgeS001G033082P02AtanDown
  have hBridge8 : (q11EdgeS001G033082P02AtanDown ^ 2) = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P02AtanDown ^ 2)) = N3.frac (-86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P02AtanH3 = N3.frac (35198327510804575582424949689109370494786618319) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_04ca80fb60d90c99
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P02AtanH4 = N3.frac (207001192591343453651999) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4ea9fb341a191aae
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-86992517213437305625 : Int) * (207001192591343453651999 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-18007554809704496252518293537947732955194375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P02AtanDown ^ 2)) * q11EdgeS001G033082P02AtanH4) = N3.frac (-18007554809704496252518293537947732955194375) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-18007554809704496252518293537947732955194375 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35198327510804575582424949689109370494786618319 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082P02AtanDown ^ 2)) * q11EdgeS001G033082P02AtanH4)) = N3.frac (35198327510804575582424949689109370494786618319) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35198327510804575582424949689109370494786618319 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35198327510804575582424949689109370494786618319 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G033082P02AtanDown ^ 2)) * q11EdgeS001G033082P02AtanH4)) = q11EdgeS001G033082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P02AtanDown ^ 2) 3 2 q11EdgeS001G033082P02AtanH4 q11EdgeS001G033082P02AtanH3 q11EdgeS001G033082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e5a9428a750a8502 : q11EdgeS001G033082P02AtanH2 = N3.frac (4655500804524508989868838718699708824242401727455977943119637341954797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G033082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P02AtanH2_exact : hsum (-q11EdgeS001G033082P02AtanDown ^ 2) 2 4 = q11EdgeS001G033082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G033082P02AtanDown = N3.frac (9326977925) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9326977925 : Int) * (9326977925 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (86992517213437305625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanDown) = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P02AtanDown ^ 2) = (q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanDown) := pow_two q11EdgeS001G033082P02AtanDown
  have hBridge8 : (q11EdgeS001G033082P02AtanDown ^ 2) = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P02AtanDown ^ 2)) = N3.frac (-86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P02AtanH2 = N3.frac (4655500804524508989868838718699708824242401727455977943119637341954797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e5a9428a750a8502
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P02AtanH3 = N3.frac (35198327510804575582424949689109370494786618319) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_04ca80fb60d90c99
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-86992517213437305625 : Int) * (35198327510804575582424949689109370494786618319 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-3061991111867870911444329025288437993046708749835247846312626744375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P02AtanDown ^ 2)) * q11EdgeS001G033082P02AtanH3) = N3.frac (-3061991111867870911444329025288437993046708749835247846312626744375) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-3061991111867870911444329025288437993046708749835247846312626744375 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4655500804524508989868838718699708824242401727455977943119637341954797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082P02AtanDown ^ 2)) * q11EdgeS001G033082P02AtanH3)) = N3.frac (4655500804524508989868838718699708824242401727455977943119637341954797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4655500804524508989868838718699708824242401727455977943119637341954797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4655500804524508989868838718699708824242401727455977943119637341954797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G033082P02AtanDown ^ 2)) * q11EdgeS001G033082P02AtanH3)) = q11EdgeS001G033082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P02AtanDown ^ 2) 2 3 q11EdgeS001G033082P02AtanH3 q11EdgeS001G033082P02AtanH2 q11EdgeS001G033082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c1bc7754853107a9 : q11EdgeS001G033082P02AtanH1 = N3.frac (29328708161554188955846574868794309600969594873688978931648175817057335536823570167078032991) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G033082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P02AtanH1_exact : hsum (-q11EdgeS001G033082P02AtanDown ^ 2) 1 5 = q11EdgeS001G033082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G033082P02AtanDown = N3.frac (9326977925) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9326977925 : Int) * (9326977925 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (86992517213437305625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanDown) = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P02AtanDown ^ 2) = (q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanDown) := pow_two q11EdgeS001G033082P02AtanDown
  have hBridge8 : (q11EdgeS001G033082P02AtanDown ^ 2) = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P02AtanDown ^ 2)) = N3.frac (-86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P02AtanH1 = N3.frac (29328708161554188955846574868794309600969594873688978931648175817057335536823570167078032991) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c1bc7754853107a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P02AtanH2 = N3.frac (4655500804524508989868838718699708824242401727455977943119637341954797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e5a9428a750a8502
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-86992517213437305625 : Int) * (4655500804524508989868838718699708824242401727455977943119637341954797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-80998746774953914654109757616087599210980059862975686911101920496544478509603528444766625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P02AtanDown ^ 2)) * q11EdgeS001G033082P02AtanH2) = N3.frac (-80998746774953914654109757616087599210980059862975686911101920496544478509603528444766625) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-80998746774953914654109757616087599210980059862975686911101920496544478509603528444766625 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29328708161554188955846574868794309600969594873688978931648175817057335536823570167078032991 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082P02AtanDown ^ 2)) * q11EdgeS001G033082P02AtanH2)) = N3.frac (29328708161554188955846574868794309600969594873688978931648175817057335536823570167078032991) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29328708161554188955846574868794309600969594873688978931648175817057335536823570167078032991 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29328708161554188955846574868794309600969594873688978931648175817057335536823570167078032991 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G033082P02AtanDown ^ 2)) * q11EdgeS001G033082P02AtanH2)) = q11EdgeS001G033082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P02AtanDown ^ 2) 1 4 q11EdgeS001G033082P02AtanH2 q11EdgeS001G033082P02AtanH1 q11EdgeS001G033082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5631624bbc2f2195 : q11EdgeS001G033082P02AtanH0 = N3.frac (1664049591949368939197041126143977426632314452514813325919944273070131828071628989785150233209029789482234181014457) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G033082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P02AtanH0_exact : hsum (-q11EdgeS001G033082P02AtanDown ^ 2) 0 6 = q11EdgeS001G033082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G033082P02AtanDown = N3.frac (9326977925) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9326977925 : Int) * (9326977925 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (86992517213437305625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanDown) = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G033082P02AtanDown ^ 2) = (q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanDown) := pow_two q11EdgeS001G033082P02AtanDown
  have hBridge8 : (q11EdgeS001G033082P02AtanDown ^ 2) = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G033082P02AtanDown ^ 2)) = N3.frac (-86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G033082P02AtanH0 = N3.frac (1664049591949368939197041126143977426632314452514813325919944273070131828071628989785150233209029789482234181014457) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_5631624bbc2f2195
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G033082P02AtanH1 = N3.frac (29328708161554188955846574868794309600969594873688978931648175817057335536823570167078032991) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c1bc7754853107a9
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-86992517213437305625 : Int) * (29328708161554188955846574868794309600969594873688978931648175817057335536823570167078032991 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-2551378149591881976626768716833386778345906032095520569812033640212726838500829166881414412750394787723899874375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G033082P02AtanDown ^ 2)) * q11EdgeS001G033082P02AtanH1) = N3.frac (-2551378149591881976626768716833386778345906032095520569812033640212726838500829166881414412750394787723899874375) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-2551378149591881976626768716833386778345906032095520569812033640212726838500829166881414412750394787723899874375 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1664049591949368939197041126143977426632314452514813325919944273070131828071628989785150233209029789482234181014457 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082P02AtanDown ^ 2)) * q11EdgeS001G033082P02AtanH1)) = N3.frac (1664049591949368939197041126143977426632314452514813325919944273070131828071628989785150233209029789482234181014457) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1664049591949368939197041126143977426632314452514813325919944273070131828071628989785150233209029789482234181014457 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1664049591949368939197041126143977426632314452514813325919944273070131828071628989785150233209029789482234181014457 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G033082P02AtanDown ^ 2)) * q11EdgeS001G033082P02AtanH1)) = q11EdgeS001G033082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G033082P02AtanDown ^ 2) 0 5 q11EdgeS001G033082P02AtanH1 q11EdgeS001G033082P02AtanH0 q11EdgeS001G033082P02AtanH1_exact hBridge33
theorem q11EdgeS001G033082P02AtanP0_exact : (q11EdgeS001G033082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G033082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G033082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G033082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2fb5c32881a25d5f : q11EdgeS001G033082P02AtanP1 = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G033082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P02AtanP1_exact : (q11EdgeS001G033082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G033082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G033082P02AtanP1 = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2fb5c32881a25d5f
  have hBridge2 : q11EdgeS001G033082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G033082P02AtanDown = N3.frac (9326977925) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9326977925 : Int) * (9326977925 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (86992517213437305625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanDown) = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P02AtanDown ^ 2) = (q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanDown) := pow_two q11EdgeS001G033082P02AtanDown
  have hBridge10 : (q11EdgeS001G033082P02AtanDown ^ 2) = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (86992517213437305625 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (86992517213437305625 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P02AtanP0 * (q11EdgeS001G033082P02AtanDown ^ 2)) = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86992517213437305625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (86992517213437305625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P02AtanP0 * (q11EdgeS001G033082P02AtanDown ^ 2)) = q11EdgeS001G033082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P02AtanDown ^ 2) 0 q11EdgeS001G033082P02AtanP0 q11EdgeS001G033082P02AtanP1 q11EdgeS001G033082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3bc3278593ef7cc4 : q11EdgeS001G033082P02AtanP2 = N3.frac (7567698051130185921589499682459656640625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G033082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P02AtanP2_exact : (q11EdgeS001G033082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G033082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G033082P02AtanP2 = N3.frac (7567698051130185921589499682459656640625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_3bc3278593ef7cc4
  have hBridge2 : q11EdgeS001G033082P02AtanP1 = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2fb5c32881a25d5f
  have hBridge3 : q11EdgeS001G033082P02AtanDown = N3.frac (9326977925) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9326977925 : Int) * (9326977925 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (86992517213437305625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanDown) = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P02AtanDown ^ 2) = (q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanDown) := pow_two q11EdgeS001G033082P02AtanDown
  have hBridge10 : (q11EdgeS001G033082P02AtanDown ^ 2) = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (86992517213437305625 : Int) * (86992517213437305625 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (7567698051130185921589499682459656640625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P02AtanP1 * (q11EdgeS001G033082P02AtanDown ^ 2)) = N3.frac (7567698051130185921589499682459656640625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7567698051130185921589499682459656640625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (7567698051130185921589499682459656640625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P02AtanP1 * (q11EdgeS001G033082P02AtanDown ^ 2)) = q11EdgeS001G033082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P02AtanDown ^ 2) 1 q11EdgeS001G033082P02AtanP1 q11EdgeS001G033082P02AtanP2 q11EdgeS001G033082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_255b289e99f43329 : q11EdgeS001G033082P02AtanP3 = N3.frac (658333102979038649813825587357236611639715389262638916015625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G033082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P02AtanP3_exact : (q11EdgeS001G033082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G033082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G033082P02AtanP3 = N3.frac (658333102979038649813825587357236611639715389262638916015625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_255b289e99f43329
  have hBridge2 : q11EdgeS001G033082P02AtanP2 = N3.frac (7567698051130185921589499682459656640625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_3bc3278593ef7cc4
  have hBridge3 : q11EdgeS001G033082P02AtanDown = N3.frac (9326977925) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9326977925 : Int) * (9326977925 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (86992517213437305625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanDown) = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P02AtanDown ^ 2) = (q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanDown) := pow_two q11EdgeS001G033082P02AtanDown
  have hBridge10 : (q11EdgeS001G033082P02AtanDown ^ 2) = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7567698051130185921589499682459656640625 : Int) * (86992517213437305625 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (658333102979038649813825587357236611639715389262638916015625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P02AtanP2 * (q11EdgeS001G033082P02AtanDown ^ 2)) = N3.frac (658333102979038649813825587357236611639715389262638916015625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (658333102979038649813825587357236611639715389262638916015625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (658333102979038649813825587357236611639715389262638916015625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P02AtanP2 * (q11EdgeS001G033082P02AtanDown ^ 2)) = q11EdgeS001G033082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P02AtanDown ^ 2) 2 q11EdgeS001G033082P02AtanP2 q11EdgeS001G033082P02AtanP3 q11EdgeS001G033082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a78ee3fe0847563a : q11EdgeS001G033082P02AtanP4 = N3.frac (57270053793079614091177939512210232250301985609577099292416535789770660400390625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G033082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P02AtanP4_exact : (q11EdgeS001G033082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G033082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G033082P02AtanP4 = N3.frac (57270053793079614091177939512210232250301985609577099292416535789770660400390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_a78ee3fe0847563a
  have hBridge2 : q11EdgeS001G033082P02AtanP3 = N3.frac (658333102979038649813825587357236611639715389262638916015625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_255b289e99f43329
  have hBridge3 : q11EdgeS001G033082P02AtanDown = N3.frac (9326977925) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9326977925 : Int) * (9326977925 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (86992517213437305625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanDown) = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P02AtanDown ^ 2) = (q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanDown) := pow_two q11EdgeS001G033082P02AtanDown
  have hBridge10 : (q11EdgeS001G033082P02AtanDown ^ 2) = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (658333102979038649813825587357236611639715389262638916015625 : Int) * (86992517213437305625 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (57270053793079614091177939512210232250301985609577099292416535789770660400390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P02AtanP3 * (q11EdgeS001G033082P02AtanDown ^ 2)) = N3.frac (57270053793079614091177939512210232250301985609577099292416535789770660400390625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57270053793079614091177939512210232250301985609577099292416535789770660400390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (57270053793079614091177939512210232250301985609577099292416535789770660400390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P02AtanP3 * (q11EdgeS001G033082P02AtanDown ^ 2)) = q11EdgeS001G033082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P02AtanDown ^ 2) 3 q11EdgeS001G033082P02AtanP3 q11EdgeS001G033082P02AtanP4 q11EdgeS001G033082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_32f0e123a430765a : q11EdgeS001G033082P02AtanP5 = N3.frac (4982066140408958785773960555776722828533722498334827574101892729449211995147239444489383697509765625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G033082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P02AtanP5_exact : (q11EdgeS001G033082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G033082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G033082P02AtanP5 = N3.frac (4982066140408958785773960555776722828533722498334827574101892729449211995147239444489383697509765625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_32f0e123a430765a
  have hBridge2 : q11EdgeS001G033082P02AtanP4 = N3.frac (57270053793079614091177939512210232250301985609577099292416535789770660400390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_a78ee3fe0847563a
  have hBridge3 : q11EdgeS001G033082P02AtanDown = N3.frac (9326977925) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9326977925 : Int) * (9326977925 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (86992517213437305625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanDown) = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P02AtanDown ^ 2) = (q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanDown) := pow_two q11EdgeS001G033082P02AtanDown
  have hBridge10 : (q11EdgeS001G033082P02AtanDown ^ 2) = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57270053793079614091177939512210232250301985609577099292416535789770660400390625 : Int) * (86992517213437305625 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (4982066140408958785773960555776722828533722498334827574101892729449211995147239444489383697509765625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P02AtanP4 * (q11EdgeS001G033082P02AtanDown ^ 2)) = N3.frac (4982066140408958785773960555776722828533722498334827574101892729449211995147239444489383697509765625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4982066140408958785773960555776722828533722498334827574101892729449211995147239444489383697509765625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (4982066140408958785773960555776722828533722498334827574101892729449211995147239444489383697509765625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P02AtanP4 * (q11EdgeS001G033082P02AtanDown ^ 2)) = q11EdgeS001G033082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P02AtanDown ^ 2) 4 q11EdgeS001G033082P02AtanP4 q11EdgeS001G033082P02AtanP5 q11EdgeS001G033082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e2c6e93d0f654db6 : q11EdgeS001G033082P02AtanP6 = N3.frac (433402474478009507578171720653001730175519189124341558928156809514049988510867043401470629813676954112112522125244140625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G033082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P02AtanP6_exact : (q11EdgeS001G033082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G033082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G033082P02AtanP6 = N3.frac (433402474478009507578171720653001730175519189124341558928156809514049988510867043401470629813676954112112522125244140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_e2c6e93d0f654db6
  have hBridge2 : q11EdgeS001G033082P02AtanP5 = N3.frac (4982066140408958785773960555776722828533722498334827574101892729449211995147239444489383697509765625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_32f0e123a430765a
  have hBridge3 : q11EdgeS001G033082P02AtanDown = N3.frac (9326977925) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9326977925 : Int) * (9326977925 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (86992517213437305625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanDown) = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G033082P02AtanDown ^ 2) = (q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanDown) := pow_two q11EdgeS001G033082P02AtanDown
  have hBridge10 : (q11EdgeS001G033082P02AtanDown ^ 2) = N3.frac (86992517213437305625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4982066140408958785773960555776722828533722498334827574101892729449211995147239444489383697509765625 : Int) * (86992517213437305625 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (433402474478009507578171720653001730175519189124341558928156809514049988510867043401470629813676954112112522125244140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G033082P02AtanP5 * (q11EdgeS001G033082P02AtanDown ^ 2)) = N3.frac (433402474478009507578171720653001730175519189124341558928156809514049988510867043401470629813676954112112522125244140625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (433402474478009507578171720653001730175519189124341558928156809514049988510867043401470629813676954112112522125244140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (433402474478009507578171720653001730175519189124341558928156809514049988510867043401470629813676954112112522125244140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G033082P02AtanP5 * (q11EdgeS001G033082P02AtanDown ^ 2)) = q11EdgeS001G033082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G033082P02AtanDown ^ 2) 5 q11EdgeS001G033082P02AtanP5 q11EdgeS001G033082P02AtanP6 q11EdgeS001G033082P02AtanP5_exact hBridge19
def q11EdgeS001G033082P02AtanSeries : QI := ⟨((3811274641665065869910067673340331123322628454767797853138833823870348536514647963322040158828974047617324475570397164109449307877585017047904385575 : Rat) / (9009 * 2 ^ 481)), ((3811274641716228426236647133815589321609796539190179156469493596049451550669406012467728103286034200608288143678966091711986342925664815505987896793 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS001G033082P02AtanShifted : QI := ⟨((3811274641665065869910067673340331123322628454767797853138833823870348536514647963322040158828974047617324475570397164109449307877585017047904385575 : Rat) / (9009 * 2 ^ 481)), ((3811274641716228426236647133815589321609796539190179156469493596049451550669406012467728103286034200608288143678966091711986342925664815505987896793 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS001G033082P02AtanPositive : QI := ⟨((8062586930021075366459841098410268244990349307031449364547095100508096848674911919397806134581359657023283121402082254376903535587126177419523475968784897174731639 : Rat) / (859165191650390625 * 2 ^ 481)), ((8062586930025954608079696768135040310955270893912557424984826936717564761838636770971591695609585826390844656754174894231747232493483687138869943878306675436225673 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS001G033082P02AtanValue : QI := ⟨((1652607231189 : Rat) / 1099511627776), ((1652607231191 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ec7348601aa617a3 : q11EdgeS001G033082P02AtanSeries.lo = N3.frac (3811274641665065869910067673340331123322628454767797853138833823870348536514647963322040158828974047617324475570397164109449307877585017047904385575) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G033082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b1916f9d52b3a553 : q11EdgeS001G033082P02AtanSeries.hi = N3.frac (3811274641716228426236647133815589321609796539190179156469493596049451550669406012467728103286034200608288143678966091711986342925664815505987896793) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G033082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P02AtanSeries_exact : atser q11EdgeS001G033082P02AtanRatio = q11EdgeS001G033082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G033082P02AtanRatio q11EdgeS001G033082P02AtanDown q11EdgeS001G033082P02AtanUp q11EdgeS001G033082P02AtanH0 q11EdgeS001G033082P02AtanP6 q11EdgeS001G033082P02AtanSeries
    q11EdgeS001G033082P02AtanDown_exact q11EdgeS001G033082P02AtanUp_exact q11EdgeS001G033082P02AtanH0_exact q11EdgeS001G033082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P02AtanDown = N3.frac (9326977925) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G033082P02AtanUp = N3.frac (74615823401) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G033082P02AtanH0 = N3.frac (1664049591949368939197041126143977426632314452514813325919944273070131828071628989785150233209029789482234181014457) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_5631624bbc2f2195
  have hBridge7 : q11EdgeS001G033082P02AtanP6 = N3.frac (433402474478009507578171720653001730175519189124341558928156809514049988510867043401470629813676954112112522125244140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_e2c6e93d0f654db6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (9326977925 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9326977925 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G033082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (9326977925 : Int) * (1664049591949368939197041126143977426632314452514813325919944273070131828071628989785150233209029789482234181014457 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (15520553810217021813571469808862017829897903990264124626351150552155291537263978906516146717949222757168195386002294544861725 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanH0) = N3.frac (15520553810217021813571469808862017829897903990264124626351150552155291537263978906516146717949222757168195386002294544861725) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9326977925 : Int) * (433402474478009507578171720653001730175519189124341558928156809514049988510867043401470629813676954112112522125244140625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (4042335312096770575121727850389813722333873852376633800283005223275974220187360536415533476808011814084911468978226184844970703125 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanP6) = N3.frac (4042335312096770575121727850389813722333873852376633800283005223275974220187360536415533476808011814084911468978226184844970703125) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4042335312096770575121727850389813722333873852376633800283005223275974220187360536415533476808011814084911468978226184844970703125 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (4042335312096770575121727850389813722333873852376633800283005223275974220187360536415533476808011814084911468978226184844970703125 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanP6) / (13 : Rat)) = N3.frac (4042335312096770575121727850389813722333873852376633800283005223275974220187360536415533476808011814084911468978226184844970703125) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((15520553810217021813571469808862017829897903990264124626351150552155291537263978906516146717949222757168195386002294544861725 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (4042335312096770575121727850389813722333873852376633800283005223275974220187360536415533476808011814084911468978226184844970703125 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (3811274641665065869910067673340331123322628454767797853138833823870348536514647963322040158828974047617324475570397164109449307877585017047904385575 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanH0) - ((q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanP6) / (13 : Rat))) = N3.frac (3811274641665065869910067673340331123322628454767797853138833823870348536514647963322040158828974047617324475570397164109449307877585017047904385575) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((15520553810217021813571469808862017829897903990264124626351150552155291537263978906516146717949222757168195386002294544861725 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (4042335312096770575121727850389813722333873852376633800283005223275974220187360536415533476808011814084911468978226184844970703125 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (3811274641665071472586810239464348242037429095049617007887993217884795728759887423822309338510677519546723331474771485796745311699077212177298916825 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanH0) + ((q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanP6) / (13 : Rat))) = N3.frac (3811274641665071472586810239464348242037429095049617007887993217884795728759887423822309338510677519546723331474771485796745311699077212177298916825) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((74615823401 : Int) * 137438953472 - (9326977925 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G033082P02AtanUp - q11EdgeS001G033082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((3811274641665071472586810239464348242037429095049617007887993217884795728759887423822309338510677519546723331474771485796745311699077212177298916825 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 481 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (3811274641716228426236647133815589321609796539190179156469493596049451550669406012467728103286034200608288143678966091711986342925664815505987896793 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanH0) + ((q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G033082P02AtanUp - q11EdgeS001G033082P02AtanDown)) = N3.frac (3811274641716228426236647133815589321609796539190179156469493596049451550669406012467728103286034200608288143678966091711986342925664815505987896793) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G033082P02AtanSeries.lo = N3.frac (3811274641665065869910067673340331123322628454767797853138833823870348536514647963322040158828974047617324475570397164109449307877585017047904385575) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ec7348601aa617a3
  have hBridge52 : q11EdgeS001G033082P02AtanSeries.hi = N3.frac (3811274641716228426236647133815589321609796539190179156469493596049451550669406012467728103286034200608288143678966091711986342925664815505987896793) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b1916f9d52b3a553
  have hInt53 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (3811274641665065869910067673340331123322628454767797853138833823870348536514647963322040158828974047617324475570397164109449307877585017047904385575 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (3811274641665065869910067673340331123322628454767797853138833823870348536514647963322040158828974047617324475570397164109449307877585017047904385575 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanH0) - ((q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanP6) / (13 : Rat))) = q11EdgeS001G033082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (3811274641716228426236647133815589321609796539190179156469493596049451550669406012467728103286034200608288143678966091711986342925664815505987896793 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (3811274641716228426236647133815589321609796539190179156469493596049451550669406012467728103286034200608288143678966091711986342925664815505987896793 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanH0) + ((q11EdgeS001G033082P02AtanDown * q11EdgeS001G033082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G033082P02AtanUp - q11EdgeS001G033082P02AtanDown)) = q11EdgeS001G033082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f2a1fefd04de1bc7 : q11EdgeS001G033082P02AtanShifted.lo = N3.frac (3811274641665065869910067673340331123322628454767797853138833823870348536514647963322040158828974047617324475570397164109449307877585017047904385575) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G033082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9c3bae46e84482d6 : q11EdgeS001G033082P02AtanShifted.hi = N3.frac (3811274641716228426236647133815589321609796539190179156469493596049451550669406012467728103286034200608288143678966091711986342925664815505987896793) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G033082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P02AtanShifted_exact : atanS q11EdgeS001G033082P02AtanReduced = q11EdgeS001G033082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G033082P02AtanReduced q11EdgeS001G033082P02AtanRatio q11EdgeS001G033082P02AtanIndex q11EdgeS001G033082P02AtanSeries q11EdgeS001G033082P02AtanShifted
    q11EdgeS001G033082P02AtanIndex_exact q11EdgeS001G033082P02AtanRatio_exact q11EdgeS001G033082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P02AtanSeries.lo = N3.frac (3811274641665065869910067673340331123322628454767797853138833823870348536514647963322040158828974047617324475570397164109449307877585017047904385575) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ec7348601aa617a3
  have hBridge5 : q11EdgeS001G033082P02AtanSeries.hi = N3.frac (3811274641716228426236647133815589321609796539190179156469493596049451550669406012467728103286034200608288143678966091711986342925664815505987896793) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b1916f9d52b3a553
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (3811274641665065869910067673340331123322628454767797853138833823870348536514647963322040158828974047617324475570397164109449307877585017047904385575 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (3811274641665065869910067673340331123322628454767797853138833823870348536514647963322040158828974047617324475570397164109449307877585017047904385575 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G033082P02AtanSeries.lo) = N3.frac (3811274641665065869910067673340331123322628454767797853138833823870348536514647963322040158828974047617324475570397164109449307877585017047904385575) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (3811274641716228426236647133815589321609796539190179156469493596049451550669406012467728103286034200608288143678966091711986342925664815505987896793 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (3811274641716228426236647133815589321609796539190179156469493596049451550669406012467728103286034200608288143678966091711986342925664815505987896793 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G033082P02AtanSeries.hi) = N3.frac (3811274641716228426236647133815589321609796539190179156469493596049451550669406012467728103286034200608288143678966091711986342925664815505987896793) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G033082P02AtanShifted.lo = N3.frac (3811274641665065869910067673340331123322628454767797853138833823870348536514647963322040158828974047617324475570397164109449307877585017047904385575) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f2a1fefd04de1bc7
  have hBridge17 : q11EdgeS001G033082P02AtanShifted.hi = N3.frac (3811274641716228426236647133815589321609796539190179156469493596049451550669406012467728103286034200608288143678966091711986342925664815505987896793) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9c3bae46e84482d6
  have hInt18 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (3811274641665065869910067673340331123322628454767797853138833823870348536514647963322040158828974047617324475570397164109449307877585017047904385575 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (3811274641665065869910067673340331123322628454767797853138833823870348536514647963322040158828974047617324475570397164109449307877585017047904385575 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G033082P02AtanSeries.lo) = q11EdgeS001G033082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (3811274641716228426236647133815589321609796539190179156469493596049451550669406012467728103286034200608288143678966091711986342925664815505987896793 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (3811274641716228426236647133815589321609796539190179156469493596049451550669406012467728103286034200608288143678966091711986342925664815505987896793 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G033082P02AtanSeries.hi) = q11EdgeS001G033082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G033082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_71e3f7d88f479120 : q11EdgeS001G033082P02AtanPositive.lo = N3.frac (8062586930021075366459841098410268244990349307031449364547095100508096848674911919397806134581359657023283121402082254376903535587126177419523475968784897174731639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G033082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9d0b91ae80a2aa89 : q11EdgeS001G033082P02AtanPositive.hi = N3.frac (8062586930025954608079696768135040310955270893912557424984826936717564761838636770971591695609585826390844656754174894231747232493483687138869943878306675436225673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G033082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G033082P02AtanPositive_exact : atanP q11EdgeS001G033082P02AtanMagnitude = q11EdgeS001G033082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G033082P02AtanMagnitude q11EdgeS001G033082P02AtanReduced q11EdgeS001G033082P02AtanShifted q11EdgeS001G033082P02AtanPositive
    q11EdgeS001G033082P02AtanReduced_exact q11EdgeS001G033082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P02AtanMagnitude = N3.frac (9521646377855914585829) (646164594050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt7 : (1 : Int) * 646164594050000000000 < (9521646377855914585829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8875481783805914585828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G033082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G033082P02AtanShifted.lo = N3.frac (3811274641665065869910067673340331123322628454767797853138833823870348536514647963322040158828974047617324475570397164109449307877585017047904385575) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f2a1fefd04de1bc7
  have hBridge24 : q11EdgeS001G033082P02AtanShifted.hi = N3.frac (3811274641716228426236647133815589321609796539190179156469493596049451550669406012467728103286034200608288143678966091711986342925664815505987896793) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9c3bae46e84482d6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (3811274641716228426236647133815589321609796539190179156469493596049451550669406012467728103286034200608288143678966091711986342925664815505987896793 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8062586930021075366459841098410268244990349307031449364547095100508096848674911919397806134581359657023283121402082254376903535587126177419523475968784897174731639 : Int) * 100000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082P02AtanShifted.hi) = N3.frac (8062586930021075366459841098410268244990349307031449364547095100508096848674911919397806134581359657023283121402082254376903535587126177419523475968784897174731639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (3811274641665065869910067673340331123322628454767797853138833823870348536514647963322040158828974047617324475570397164109449307877585017047904385575 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8062586930025954608079696768135040310955270893912557424984826936717564761838636770971591695609585826390844656754174894231747232493483687138869943878306675436225673 : Int) * 200000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082P02AtanShifted.lo) = N3.frac (8062586930025954608079696768135040310955270893912557424984826936717564761838636770971591695609585826390844656754174894231747232493483687138869943878306675436225673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G033082P02AtanPositive.lo = N3.frac (8062586930021075366459841098410268244990349307031449364547095100508096848674911919397806134581359657023283121402082254376903535587126177419523475968784897174731639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_71e3f7d88f479120
  have hBridge46 : q11EdgeS001G033082P02AtanPositive.hi = N3.frac (8062586930025954608079696768135040310955270893912557424984826936717564761838636770971591695609585826390844656754174894231747232493483687138869943878306675436225673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9d0b91ae80a2aa89
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8062586930021075366459841098410268244990349307031449364547095100508096848674911919397806134581359657023283121402082254376903535587126177419523475968784897174731639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8062586930021075366459841098410268244990349307031449364547095100508096848674911919397806134581359657023283121402082254376903535587126177419523475968784897174731639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G033082P02AtanShifted.hi) = q11EdgeS001G033082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8062586930025954608079696768135040310955270893912557424984826936717564761838636770971591695609585826390844656754174894231747232493483687138869943878306675436225673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8062586930025954608079696768135040310955270893912557424984826936717564761838636770971591695609585826390844656754174894231747232493483687138869943878306675436225673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G033082P02AtanShifted.lo) = q11EdgeS001G033082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G033082P02AtanValue_exact : atanI q11EdgeS001G033082P02AtanArgument = q11EdgeS001G033082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G033082P02AtanArgument q11EdgeS001G033082P02AtanMagnitude q11EdgeS001G033082P02AtanPositive q11EdgeS001G033082P02AtanValue
    q11EdgeS001G033082P02AtanMagnitude_exact q11EdgeS001G033082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P02AtanArgument = N3.frac (9521646377855914585829) (646164594050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (646164594050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646164594049999999999 rfl
  have hInt7 : (0 : Int) * 646164594050000000000 ≤ (9521646377855914585829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9521646377855914585829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G033082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G033082P02AtanPositive.lo = N3.frac (8062586930021075366459841098410268244990349307031449364547095100508096848674911919397806134581359657023283121402082254376903535587126177419523475968784897174731639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_71e3f7d88f479120
  have hBridge10 : q11EdgeS001G033082P02AtanPositive.hi = N3.frac (8062586930025954608079696768135040310955270893912557424984826936717564761838636770971591695609585826390844656754174894231747232493483687138869943878306675436225673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9d0b91ae80a2aa89
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1652607231189 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8062586930021075366459841098410268244990349307031449364547095100508096848674911919397806134581359657023283121402082254376903535587126177419523475968784897174731639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1765111952489414723220467900059070648594110637152040026393432212518780337447384876597671916591639403704215270235297498207786042432071812770265657393967892858404864 rfl
  have hInt13 : (8062586930021075366459841098410268244990349307031449364547095100508096848674911919397806134581359657023283121402082254376903535587126177419523475968784897174731639 : Int) * 1099511627776 < ((1652607231189 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3599083430543722409904228725308405862119298913947494027044782098940756023298477792710768803489499048478341038982680457737246232366265773122291142606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS001G033082P02AtanPositive.lo) = N3.frac (1652607231189) 1099511627776 := root129_rdn_cert (1652607231189 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1652607231191 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8062586930025954608079696768135040310955270893912557424984826936717564761838636770971591695609585826390844656754174894231747232493483687138869943878306675436225673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1765699465216192011362547434356976245728831600497224293004700806548173525978479783799574959719153138346806695765445085825474722154110076992147163411404597911093247 rfl
  have hInt17 : (8062586930025954608079696768135040310955270893912557424984826936717564761838636770971591695609585826390844656754174894231747232493483687138869943878306675436225673 : Int) * 1099511627776 ≤ (1652607231191 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3598495917816945121762149191010500264984577950602309760433513504911362834767382885508865760361985313835749613452532870119557552644227508900409636588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS001G033082P02AtanPositive.hi) = N3.frac (1652607231191) 1099511627776 := root129_rup_cert (1652607231191 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G033082P02AtanValue.lo = N3.frac (1652607231189) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G033082P02AtanValue.hi = N3.frac (1652607231191) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1652607231189 : Int) * 1099511627776 = (1652607231189 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G033082P02AtanPositive.lo) = q11EdgeS001G033082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1652607231191 : Int) * 1099511627776 = (1652607231191 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G033082P02AtanPositive.hi) = q11EdgeS001G033082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G033082P02 : EV := ⟨⟨((-531715109053 : Rat) / 1099511627776), ((-531715109049 : Rat) / 1099511627776)⟩, ⟨((176814542267 : Rat) / 274877906944), ((1414516338139 : Rat) / 2199023255552)⟩, ⟨((1652607231189 : Rat) / 1099511627776), ((1652607231191 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G033082P02AtU_exact : edge q11EdgeS001G033082P02U q11EdgeS001G033082Y = q11EdgeS001G033082P02 := by
  refine q11Edge082_exact q11EdgeS001G033082P02U q11EdgeS001G033082Y q11EdgeS001G033082P02LogArgument q11EdgeS001G033082P02AtanArgument q11EdgeS001G033082P02LogValue q11EdgeS001G033082P02AtanValue q11EdgeS001G033082P02
    q11EdgeS001G033082P02LogArgument_exact q11EdgeS001G033082P02AtanArgument_exact q11EdgeS001G033082P02LogValue_exact q11EdgeS001G033082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G033082P02U = N3.frac (9521646377855914585829) (5015923749837104605000) := rfl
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
  have hInt18 : (0 : Int) * 5015923749837104605000 ≤ (9521646377855914585829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9521646377855914585829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G033082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003184749967420921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003184749967420920 rfl
  have hInt22 : (0 : Int) * 1003184749967420921 ≤ (129232918810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129232918810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G033082P02LogValue.lo = N3.frac (176814542267) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G033082P02LogValue.hi = N3.frac (1414516338139) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (176814542267 : Int) * (274877906944 : Int) = (176814542267 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P02LogValue.lo) = N3.frac (176814542267) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1414516338139 : Int) * (2199023255552 : Int) = (1414516338139 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P02LogValue.hi) = N3.frac (1414516338139) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G033082P02AtanValue.lo = N3.frac (1652607231189) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G033082P02AtanValue.hi = N3.frac (1652607231191) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((176814542267 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-98063364677 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P02LogValue.lo) - (1 : Rat)) = N3.frac (-98063364677) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1378766621745923174771583877120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9521646377855914585829 : Int) * (-98063364677 : Int) * (1378766621745923174771583877120000 : Int) = (-933724681077120689391512643362233 : Int) * 5015923749837104605000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P02LogValue.lo) - (1 : Rat))) = N3.frac (-933724681077120689391512643362233) (1378766621745923174771583877120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (129232918810000000 : Int) * (1652607231189 : Int) * (8617291385912019842322399232 : Int) = (1668525438539585443477265625 : Int) * 1003184749967420921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G033082Y * q11EdgeS001G033082P02AtanValue.lo) = N3.frac (1668525438539585443477265625) (8617291385912019842322399232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1378766621745923174771583877120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1378766621745923174771583877120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-933724681077120689391512643362233 : Int) * 8617291385912019842322399232 + (1668525438539585443477265625 : Int) * 1378766621745923174771583877120000) * (1378766621745923174771583877120000 : Int) = (-666760610910787018435150143362233 : Int) * 1378766621745923174771583877120000 * 8617291385912019842322399232 := rfl
  have hBridge57 : ((q11EdgeS001G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P02AtanValue.lo)) = N3.frac (-666760610910787018435150143362233) (1378766621745923174771583877120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1414516338139 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-784506917413 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P02LogValue.hi) - (1 : Rat)) = N3.frac (-784506917413) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5015923749837104605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9521646377855914585829 : Int) * (-784506917413 : Int) * (11030132973967385398172671016960000 : Int) = (-7469797448588400575998533403140377 : Int) * 5015923749837104605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P02LogValue.hi) - (1 : Rat))) = N3.frac (-7469797448588400575998533403140377) (11030132973967385398172671016960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003184749967420921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (129232918810000000 : Int) * (1652607231191 : Int) * (8617291385912019842322399232 : Int) = (1668525438541604707833671875 : Int) * 1003184749967420921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G033082Y * q11EdgeS001G033082P02AtanValue.hi) = N3.frac (1668525438541604707833671875) (8617291385912019842322399232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8617291385912019842322399232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11030132973967385398172671016960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7469797448588400575998533403140377 : Int) * 8617291385912019842322399232 + (1668525438541604707833671875 : Int) * 11030132973967385398172671016960000) * (11030132973967385398172671016960000 : Int) = (-5334084887255146549971433403140377 : Int) * 11030132973967385398172671016960000 * 8617291385912019842322399232 := rfl
  have hBridge77 : ((q11EdgeS001G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P02AtanValue.hi)) = N3.frac (-5334084887255146549971433403140377) (11030132973967385398172671016960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1378766621745923174771583877120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-531715109053 : Int) * 1378766621745923174771583877120000 ≤ (-666760610910787018435150143362233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 830321574951045165228784135176192 rfl
  have hInt80 : (-666760610910787018435150143362233 : Int) * 1099511627776 < ((-531715109053 : Int)+1) * 1378766621745923174771583877120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 548445046794878009542799741943807 rfl
  have hBridge81 : (rdn ((q11EdgeS001G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P02AtanValue.lo))) = N3.frac (-531715109053) 1099511627776 := root129_rdn_cert (-531715109053 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11030132973967385398172671016960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-531715109049 : Int)-1) * 11030132973967385398172671016960000 < (-5334084887255146549971433403140377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7801518340238173125805653987688447 rfl
  have hInt84 : (-5334084887255146549971433403140377 : Int) * 1099511627776 ≤ (-531715109049 : Int) * 11030132973967385398172671016960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3228614633729212272367017029271552 rfl
  have hBridge85 : (rup ((q11EdgeS001G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P02AtanValue.hi))) = N3.frac (-531715109049) 1099511627776 := root129_rup_cert (-531715109049 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G033082P02.g.lo = N3.frac (-531715109053) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-531715109053 : Int) * 1099511627776 = (-531715109053 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P02AtanValue.lo))) = q11EdgeS001G033082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G033082P02.g.hi = N3.frac (-531715109049) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-531715109049 : Int) * 1099511627776 = (-531715109049 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G033082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G033082Y * q11EdgeS001G033082P02AtanValue.hi))) = q11EdgeS001G033082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G033082P02.l.lo = N3.frac (176814542267) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (176814542267 : Int) * 274877906944 = (176814542267 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P02LogValue.lo) = q11EdgeS001G033082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G033082P02.l.hi = N3.frac (1414516338139) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1414516338139 : Int) * 2199023255552 = (1414516338139 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G033082P02LogValue.hi) = q11EdgeS001G033082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G033082P02.a.lo = N3.frac (1652607231189) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1652607231189 : Int) * 1099511627776 = (1652607231189 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G033082P02AtanValue.lo = q11EdgeS001G033082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G033082P02.a.hi = N3.frac (1652607231191) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1652607231191 : Int) * 1099511627776 = (1652607231191 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G033082P02AtanValue.hi = q11EdgeS001G033082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G033082P02_exact : edge (q11EdgeS001G033082X - pinnedEdge 2) q11EdgeS001G033082Y = q11EdgeS001G033082P02 := by
  rw [q11EdgeS001G033082P02U_exact]
  exact q11EdgeS001G033082P02AtU_exact

end Li2Lean.P0.Q11Data
end
