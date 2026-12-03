/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G037.Coordinates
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
def q11EdgeS004G037082P02U : Rat := ((8263379114096377199221 : Rat) / 6951124093976657645000)
def q11EdgeS004G037082P02LogArgument : Rat := ((119442883689399179446949045504917684323006841 : Rat) / 48318126169862809623498142125536946025000000)
def q11EdgeS004G037082P02AtanArgument : Rat := ((8263379114096377199221 : Rat) / 7152583400850000000000)
theorem q11EdgeS004G037082P02U_exact : q11EdgeS004G037082X - pinnedEdge 2 = q11EdgeS004G037082P02U := by
  have hBridge1 : q11EdgeS004G037082X = N3.frac (11738941161084706021721) (6951124093976657645000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11738941161084706021721 : Int) * 32 - (16 : Int) * 6951124093976657645000) * (6951124093976657645000 : Int) = (8263379114096377199221 : Int) * 6951124093976657645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G037082X - pinnedEdge 2) = N3.frac (8263379114096377199221) (6951124093976657645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G037082P02U = N3.frac (8263379114096377199221) (6951124093976657645000) := rfl
  have hInt9 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8263379114096377199221 : Int) * 6951124093976657645000 = (8263379114096377199221 : Int) * 6951124093976657645000 := rfl
  have hBridge12 : (q11EdgeS004G037082X - pinnedEdge 2) = q11EdgeS004G037082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G037082P02LogArgument_exact : q11EdgeS004G037082P02U ^ 2 + q11EdgeS004G037082Y ^ 2 = q11EdgeS004G037082P02LogArgument := by
  have hBridge1 : q11EdgeS004G037082P02U = N3.frac (8263379114096377199221) (6951124093976657645000) := rfl
  have hInt2 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8263379114096377199221 : Int) * (8263379114096377199221 : Int) * (48318126169862809623498142125536946025000000 : Int) = (68283434383284227666226545504917684323006841 : Int) * 6951124093976657645000 * 6951124093976657645000 := rfl
  have hBridge6 : (q11EdgeS004G037082P02U * q11EdgeS004G037082P02U) = N3.frac (68283434383284227666226545504917684323006841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P02U ^ 2) = (q11EdgeS004G037082P02U * q11EdgeS004G037082P02U) := pow_two q11EdgeS004G037082P02U
  have hBridge8 : (q11EdgeS004G037082P02U ^ 2) = N3.frac (68283434383284227666226545504917684323006841) (48318126169862809623498142125536946025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
  have hInt10 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1932725046794512384939925685021477841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1430516680170000000 : Int) * (1430516680170000000 : Int) * (1932725046794512384939925685021477841 : Int) = (2046377972244598071228900000000000000 : Int) * 1390224818795331529 * 1390224818795331529 := rfl
  have hBridge14 : (q11EdgeS004G037082Y * q11EdgeS004G037082Y) = N3.frac (2046377972244598071228900000000000000) (1932725046794512384939925685021477841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G037082Y ^ 2) = (q11EdgeS004G037082Y * q11EdgeS004G037082Y) := pow_two q11EdgeS004G037082Y
  have hBridge16 : (q11EdgeS004G037082Y ^ 2) = N3.frac (2046377972244598071228900000000000000) (1932725046794512384939925685021477841) := hBridge15.trans hBridge14
  have hInt17 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1932725046794512384939925685021477841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((68283434383284227666226545504917684323006841 : Int) * 1932725046794512384939925685021477841 + (2046377972244598071228900000000000000 : Int) * 48318126169862809623498142125536946025000000) * (48318126169862809623498142125536946025000000 : Int) = (119442883689399179446949045504917684323006841 : Int) * 48318126169862809623498142125536946025000000 * 1932725046794512384939925685021477841 := rfl
  have hBridge21 : ((q11EdgeS004G037082P02U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = N3.frac (119442883689399179446949045504917684323006841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G037082P02LogArgument = N3.frac (119442883689399179446949045504917684323006841) (48318126169862809623498142125536946025000000) := rfl
  have hInt23 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119442883689399179446949045504917684323006841 : Int) * 48318126169862809623498142125536946025000000 = (119442883689399179446949045504917684323006841 : Int) * 48318126169862809623498142125536946025000000 := rfl
  have hBridge26 : ((q11EdgeS004G037082P02U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = q11EdgeS004G037082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G037082P02AtanArgument_exact : q11EdgeS004G037082P02U / q11EdgeS004G037082Y = q11EdgeS004G037082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G037082P02U = N3.frac (8263379114096377199221) (6951124093976657645000) := rfl
  have hBridge2 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1430516680170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8263379114096377199221 : Int) * 1390224818795331529 * (7152583400850000000000 : Int) = (8263379114096377199221 : Int) * 6951124093976657645000 * (1430516680170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G037082P02U / q11EdgeS004G037082Y) = N3.frac (8263379114096377199221) (7152583400850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G037082P02AtanArgument = N3.frac (8263379114096377199221) (7152583400850000000000) := rfl
  have hInt10 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8263379114096377199221 : Int) * 7152583400850000000000 = (8263379114096377199221 : Int) * 7152583400850000000000 := rfl
  have hBridge13 : (q11EdgeS004G037082P02U / q11EdgeS004G037082Y) = q11EdgeS004G037082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G037082P02LogK : Int := 1
def q11EdgeS004G037082P02LogDown : Rat := ((679500892739 : Rat) / 549755813888)
def q11EdgeS004G037082P02LogUp : Rat := ((1359001785479 : Rat) / 1099511627776)
def q11EdgeS004G037082P02LogY : Rat := ((129745078851 : Rat) / 1229256706627)
theorem q11EdgeS004G037082P02LogK_exact : logRed q11EdgeS004G037082P02LogArgument = q11EdgeS004G037082P02LogK := by
  have hBridge1 : q11EdgeS004G037082P02LogArgument = N3.frac (119442883689399179446949045504917684323006841) (48318126169862809623498142125536946025000000) := rfl
  have hInt2 : (48318126169862809623498142125536946025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (22617690645578012409660795015903679676234761 : Int) * 119442883689399179446949045504917684323006841 + (-55911153996439362498016016537005968685426197 : Int) * 48318126169862809623498142125536946025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G037082P02LogArgument.num = (119442883689399179446949045504917684323006841 : Int) ∧ q11EdgeS004G037082P02LogArgument.den = (48318126169862809623498142125536946025000000 : Nat) := N3.canonical hInt2 (22617690645578012409660795015903679676234761) (-55911153996439362498016016537005968685426197) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 119442883689399179446949045504917684323006841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (119442883689399179446949045504917684323006841 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 119442883689399179446949045504917684323006841 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 48318126169862809623498142125536946025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (48318126169862809623498142125536946025000000 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 48318126169862809623498142125536946025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (96636252339725619246996284251073892050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119442883689399179446949045504917684323006841 : Int) * 1 * (96636252339725619246996284251073892050000000 : Int) = (119442883689399179446949045504917684323006841 : Int) * 48318126169862809623498142125536946025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G037082P02LogArgument / pow2z (1 : Int)) = N3.frac (119442883689399179446949045504917684323006841) (96636252339725619246996284251073892050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (96636252339725619246996284251073892050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96636252339725619246996284251073892049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (119442883689399179446949045504917684323006841 : Int) * 3 ≤ (4 : Int) * 96636252339725619246996284251073892050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28216358290704938647138000489542515230979477 rfl
  have hBridge42 : (q11EdgeS004G037082P02LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (96636252339725619246996284251073892050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96636252339725619246996284251073892049999999 rfl
  have hInt45 : (2 : Int) * 96636252339725619246996284251073892050000000 ≤ (119442883689399179446949045504917684323006841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165056146388746299846854568012605268869020523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G037082P02LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 145 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G037082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G037082P02LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 119442883689399179446949045504917684323006841 : Int) - (Nat.log2 48318126169862809623498142125536946025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G037082P02LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G037082P02LogDown_exact : rdn (q11EdgeS004G037082P02LogArgument / pow2z q11EdgeS004G037082P02LogK) = q11EdgeS004G037082P02LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G037082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G037082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P02LogArgument = N3.frac (119442883689399179446949045504917684323006841) (48318126169862809623498142125536946025000000) := rfl
  have hInt10 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96636252339725619246996284251073892050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119442883689399179446949045504917684323006841 : Int) * 1 * (96636252339725619246996284251073892050000000 : Int) = (119442883689399179446949045504917684323006841 : Int) * 48318126169862809623498142125536946025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P02LogArgument / pow2z q11EdgeS004G037082P02LogK) = N3.frac (119442883689399179446949045504917684323006841) (96636252339725619246996284251073892050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (96636252339725619246996284251073892050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1359001785478 : Int) * 96636252339725619246996284251073892050000000 ≤ (119442883689399179446949045504917684323006841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1060603866516274400507568017138664793615616 rfl
  have hInt18 : (119442883689399179446949045504917684323006841 : Int) * 1099511627776 < ((1359001785478 : Int)+1) * 96636252339725619246996284251073892050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95575648473209344846488716233935227256384383 rfl
  have hBridge19 : (rdn (q11EdgeS004G037082P02LogArgument / pow2z q11EdgeS004G037082P02LogK)) = N3.frac (1359001785478) 1099511627776 := root129_rdn_cert (1359001785478 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082P02LogDown = N3.frac (679500892739) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1359001785478 : Int) * 549755813888 = (679500892739 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G037082P02LogArgument / pow2z q11EdgeS004G037082P02LogK)) = q11EdgeS004G037082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082P02LogUp_exact : rup (q11EdgeS004G037082P02LogArgument / pow2z q11EdgeS004G037082P02LogK) = q11EdgeS004G037082P02LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082P02LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G037082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G037082P02LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P02LogArgument = N3.frac (119442883689399179446949045504917684323006841) (48318126169862809623498142125536946025000000) := rfl
  have hInt10 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96636252339725619246996284251073892050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119442883689399179446949045504917684323006841 : Int) * 1 * (96636252339725619246996284251073892050000000 : Int) = (119442883689399179446949045504917684323006841 : Int) * 48318126169862809623498142125536946025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P02LogArgument / pow2z q11EdgeS004G037082P02LogK) = N3.frac (119442883689399179446949045504917684323006841) (96636252339725619246996284251073892050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (96636252339725619246996284251073892050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1359001785479 : Int)-1) * 96636252339725619246996284251073892050000000 < (119442883689399179446949045504917684323006841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1060603866516274400507568017138664793615615 rfl
  have hInt18 : (119442883689399179446949045504917684323006841 : Int) * 1099511627776 ≤ (1359001785479 : Int) * 96636252339725619246996284251073892050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95575648473209344846488716233935227256384384 rfl
  have hBridge19 : (rup (q11EdgeS004G037082P02LogArgument / pow2z q11EdgeS004G037082P02LogK)) = N3.frac (1359001785479) 1099511627776 := root129_rup_cert (1359001785479 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082P02LogUp = N3.frac (1359001785479) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1359001785479 : Int) * 1099511627776 = (1359001785479 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G037082P02LogArgument / pow2z q11EdgeS004G037082P02LogK)) = q11EdgeS004G037082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082P02LogY_exact : logCoordinate q11EdgeS004G037082P02LogDown = q11EdgeS004G037082P02LogY := by
  have hBridge1 : q11EdgeS004G037082P02LogDown = N3.frac (679500892739) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((679500892739 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (129745078851 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G037082P02LogDown - (1 : Rat)) = N3.frac (129745078851) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((679500892739 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1229256706627 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G037082P02LogDown + (1 : Rat)) = N3.frac (1229256706627) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (129745078851 : Int) * 549755813888 * (1229256706627 : Int) = (129745078851 : Int) * 549755813888 * (1229256706627 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G037082P02LogDown - (1 : Rat)) / (q11EdgeS004G037082P02LogDown + (1 : Rat))) = N3.frac (129745078851) (1229256706627) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G037082P02LogDown = ((q11EdgeS004G037082P02LogDown - (1 : Rat)) / (q11EdgeS004G037082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G037082P02LogDown = N3.frac (129745078851) (1229256706627) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G037082P02LogY = N3.frac (129745078851) (1229256706627) := rfl
  have hInt23 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129745078851 : Int) * 1229256706627 = (129745078851 : Int) * 1229256706627 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G037082P02LogDown = q11EdgeS004G037082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G037082P02LogH0 : Rat := ((3044438147722401106973328914440393266703300143718266284601846674200136679729942400694273466447254236819705440707287751946988 : Rat) / 3033099054058607826998691633104298698358004186819297721172847204890868537287050449540104798563228520612566298743266778109865)
def q11EdgeS004G037082P02LogH1 : Rat := ((2020774294621086891871702913155395336503051621008334826473535729816970262502664749839535290929877569 : Rat) / 6021749364918732159577697114521283979474051192110071113033968896998568233877561469465225479695987555)
def q11EdgeS004G037082P02LogH2 : Rat := ((267804812847922145920109437576010440116732053030938108269425601431377970528 : Rat) / 1328361402264183750107167842963432618828605393394959200497762833439851010265)
def q11EdgeS004G037082P02LogH3 : Rat := ((25336338007304724506116448647417226343407760014695 : Rat) / 175817083185668162247615168834691224150290868203357)
def q11EdgeS004G037082P02LogH4 : Rat := ((16773296628036511670210228 : Rat) / 149596133027958376225995771)
def q11EdgeS004G037082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082P02LogP1 : Rat := ((16833785486052207480201 : Rat) / 1511072050787458345717129)
def q11EdgeS004G037082P02LogP2 : Rat := ((283376333790421955240939177946360937807000401 : Rat) / 2283338742671015094124872322528457456497284002641)
def q11EdgeS004G037082P02LogP3 : Rat := ((4770296414851890840286458988233899081690111874050538651794406560601 : Rat) / 3450289356530347402875760631073850957996377645181712209085098268674937689)
def q11EdgeS004G037082P02LogP4 : Rat := ((80302146552500640022501818771857723695340353393372586184340657518165234950721121214160801 : Rat) / 5213635813782452086214456376208903878332511854640754210419020690042050418941611661874654094974881)
def q11EdgeS004G037082P02LogP5 : Rat := ((1351789109134322583742739307821315486297636979029279699955978723466821844476848068830123075690395107099037801001 : Rat) / 7878179361191189161035562683387788826903906978751422652397005726989268928018312855948324152112281871720951425307186436649)
def q11EdgeS004G037082P02LogP6 : Rat := ((22755727885548803037801602092424443141554779026376633551529146046155336147879085639625574177906986319195697626015730362027910285481201 : Rat) / 11904496643786598734530229759332965976305361085809662344944298213760500315083238307586501078914953020498446585948363386142561883139186188032660721)
theorem q11EdgeS004G037082P02LogH6_exact : hsum (q11EdgeS004G037082P02LogY ^ 2) 6 0 = q11EdgeS004G037082P02LogH6 := by
  have hBridge1 : q11EdgeS004G037082P02LogY = N3.frac (129745078851) (1229256706627) := rfl
  have hInt2 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129745078851 : Int) * (129745078851 : Int) * (1511072050787458345717129 : Int) = (16833785486052207480201 : Int) * 1229256706627 * 1229256706627 := rfl
  have hBridge6 : (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogY) = N3.frac (16833785486052207480201) (1511072050787458345717129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P02LogY ^ 2) = (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogY) := pow_two q11EdgeS004G037082P02LogY
  have hBridge8 : (q11EdgeS004G037082P02LogY ^ 2) = N3.frac (16833785486052207480201) (1511072050787458345717129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G037082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G037082P02LogH5_exact : hsum (q11EdgeS004G037082P02LogY ^ 2) 5 1 = q11EdgeS004G037082P02LogH5 := by
  have hBridge1 : q11EdgeS004G037082P02LogY = N3.frac (129745078851) (1229256706627) := rfl
  have hInt2 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129745078851 : Int) * (129745078851 : Int) * (1511072050787458345717129 : Int) = (16833785486052207480201 : Int) * 1229256706627 * 1229256706627 := rfl
  have hBridge6 : (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogY) = N3.frac (16833785486052207480201) (1511072050787458345717129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P02LogY ^ 2) = (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogY) := pow_two q11EdgeS004G037082P02LogY
  have hBridge8 : (q11EdgeS004G037082P02LogY ^ 2) = N3.frac (16833785486052207480201) (1511072050787458345717129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16833785486052207480201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1511072050787458345717129 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G037082P02LogY ^ 2) * q11EdgeS004G037082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082P02LogY ^ 2) * q11EdgeS004G037082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082P02LogY ^ 2) * q11EdgeS004G037082P02LogH6)) = q11EdgeS004G037082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P02LogY ^ 2) 5 0 q11EdgeS004G037082P02LogH6 q11EdgeS004G037082P02LogH5 q11EdgeS004G037082P02LogH6_exact hBridge32
theorem q11EdgeS004G037082P02LogH4_exact : hsum (q11EdgeS004G037082P02LogY ^ 2) 4 2 = q11EdgeS004G037082P02LogH4 := by
  have hBridge1 : q11EdgeS004G037082P02LogY = N3.frac (129745078851) (1229256706627) := rfl
  have hInt2 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129745078851 : Int) * (129745078851 : Int) * (1511072050787458345717129 : Int) = (16833785486052207480201 : Int) * 1229256706627 * 1229256706627 := rfl
  have hBridge6 : (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogY) = N3.frac (16833785486052207480201) (1511072050787458345717129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P02LogY ^ 2) = (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogY) := pow_two q11EdgeS004G037082P02LogY
  have hBridge8 : (q11EdgeS004G037082P02LogY ^ 2) = N3.frac (16833785486052207480201) (1511072050787458345717129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P02LogH4 = N3.frac (16773296628036511670210228) (149596133027958376225995771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16621792558662041802888419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16833785486052207480201 : Int) * (1 : Int) * (16621792558662041802888419 : Int) = (16833785486052207480201 : Int) * 1511072050787458345717129 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G037082P02LogY ^ 2) * q11EdgeS004G037082P02LogH5) = N3.frac (16833785486052207480201) (16621792558662041802888419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16621792558662041802888419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (149596133027958376225995771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16621792558662041802888419 + (16833785486052207480201 : Int) * 9) * (149596133027958376225995771 : Int) = (16773296628036511670210228 : Int) * 9 * 16621792558662041802888419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082P02LogY ^ 2) * q11EdgeS004G037082P02LogH5)) = N3.frac (16773296628036511670210228) (149596133027958376225995771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (149596133027958376225995771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (149596133027958376225995771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16773296628036511670210228 : Int) * 149596133027958376225995771 = (16773296628036511670210228 : Int) * 149596133027958376225995771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082P02LogY ^ 2) * q11EdgeS004G037082P02LogH5)) = q11EdgeS004G037082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P02LogY ^ 2) 4 1 q11EdgeS004G037082P02LogH5 q11EdgeS004G037082P02LogH4 q11EdgeS004G037082P02LogH5_exact hBridge32
theorem q11EdgeS004G037082P02LogH3_exact : hsum (q11EdgeS004G037082P02LogY ^ 2) 3 3 = q11EdgeS004G037082P02LogH3 := by
  have hBridge1 : q11EdgeS004G037082P02LogY = N3.frac (129745078851) (1229256706627) := rfl
  have hInt2 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129745078851 : Int) * (129745078851 : Int) * (1511072050787458345717129 : Int) = (16833785486052207480201 : Int) * 1229256706627 * 1229256706627 := rfl
  have hBridge6 : (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogY) = N3.frac (16833785486052207480201) (1511072050787458345717129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P02LogY ^ 2) = (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogY) := pow_two q11EdgeS004G037082P02LogY
  have hBridge8 : (q11EdgeS004G037082P02LogY ^ 2) = N3.frac (16833785486052207480201) (1511072050787458345717129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P02LogH3 = N3.frac (25336338007304724506116448647417226343407760014695) (175817083185668162247615168834691224150290868203357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P02LogH4 = N3.frac (16773296628036511670210228) (149596133027958376225995771) := rfl
  have hInt19 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (149596133027958376225995771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25116726169381166035373595547813032021470124029051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16833785486052207480201 : Int) * (16773296628036511670210228 : Int) * (25116726169381166035373595547813032021470124029051 : Int) = (31373119703365495820407585657742045991090855092 : Int) * 1511072050787458345717129 * 149596133027958376225995771 := rfl
  have hBridge23 : ((q11EdgeS004G037082P02LogY ^ 2) * q11EdgeS004G037082P02LogH4) = N3.frac (31373119703365495820407585657742045991090855092) (25116726169381166035373595547813032021470124029051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25116726169381166035373595547813032021470124029051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (175817083185668162247615168834691224150290868203357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25116726169381166035373595547813032021470124029051 + (31373119703365495820407585657742045991090855092 : Int) * 7) * (175817083185668162247615168834691224150290868203357 : Int) = (25336338007304724506116448647417226343407760014695 : Int) * 7 * 25116726169381166035373595547813032021470124029051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082P02LogY ^ 2) * q11EdgeS004G037082P02LogH4)) = N3.frac (25336338007304724506116448647417226343407760014695) (175817083185668162247615168834691224150290868203357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (175817083185668162247615168834691224150290868203357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (175817083185668162247615168834691224150290868203357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25336338007304724506116448647417226343407760014695 : Int) * 175817083185668162247615168834691224150290868203357 = (25336338007304724506116448647417226343407760014695 : Int) * 175817083185668162247615168834691224150290868203357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082P02LogY ^ 2) * q11EdgeS004G037082P02LogH4)) = q11EdgeS004G037082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P02LogY ^ 2) 3 2 q11EdgeS004G037082P02LogH4 q11EdgeS004G037082P02LogH3 q11EdgeS004G037082P02LogH4_exact hBridge32
theorem q11EdgeS004G037082P02LogH2_exact : hsum (q11EdgeS004G037082P02LogY ^ 2) 2 4 = q11EdgeS004G037082P02LogH2 := by
  have hBridge1 : q11EdgeS004G037082P02LogY = N3.frac (129745078851) (1229256706627) := rfl
  have hInt2 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129745078851 : Int) * (129745078851 : Int) * (1511072050787458345717129 : Int) = (16833785486052207480201 : Int) * 1229256706627 * 1229256706627 := rfl
  have hBridge6 : (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogY) = N3.frac (16833785486052207480201) (1511072050787458345717129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P02LogY ^ 2) = (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogY) := pow_two q11EdgeS004G037082P02LogY
  have hBridge8 : (q11EdgeS004G037082P02LogY ^ 2) = N3.frac (16833785486052207480201) (1511072050787458345717129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P02LogH2 = N3.frac (267804812847922145920109437576010440116732053030938108269425601431377970528) (1328361402264183750107167842963432618828605393394959200497762833439851010265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P02LogH3 = N3.frac (25336338007304724506116448647417226343407760014695) (175817083185668162247615168834691224150290868203357) := rfl
  have hInt19 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (175817083185668162247615168834691224150290868203357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (265672280452836750021433568592686523765721078678991840099552566687970202053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16833785486052207480201 : Int) * (25336338007304724506116448647417226343407760014695 : Int) * (265672280452836750021433568592686523765721078678991840099552566687970202053 : Int) = (426506479017079179735173796664783270202194870389253633974606948681553695 : Int) * 1511072050787458345717129 * 175817083185668162247615168834691224150290868203357 := rfl
  have hBridge23 : ((q11EdgeS004G037082P02LogY ^ 2) * q11EdgeS004G037082P02LogH3) = N3.frac (426506479017079179735173796664783270202194870389253633974606948681553695) (265672280452836750021433568592686523765721078678991840099552566687970202053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (265672280452836750021433568592686523765721078678991840099552566687970202053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1328361402264183750107167842963432618828605393394959200497762833439851010265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 265672280452836750021433568592686523765721078678991840099552566687970202053 + (426506479017079179735173796664783270202194870389253633974606948681553695 : Int) * 5) * (1328361402264183750107167842963432618828605393394959200497762833439851010265 : Int) = (267804812847922145920109437576010440116732053030938108269425601431377970528 : Int) * 5 * 265672280452836750021433568592686523765721078678991840099552566687970202053 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082P02LogY ^ 2) * q11EdgeS004G037082P02LogH3)) = N3.frac (267804812847922145920109437576010440116732053030938108269425601431377970528) (1328361402264183750107167842963432618828605393394959200497762833439851010265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1328361402264183750107167842963432618828605393394959200497762833439851010265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1328361402264183750107167842963432618828605393394959200497762833439851010265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (267804812847922145920109437576010440116732053030938108269425601431377970528 : Int) * 1328361402264183750107167842963432618828605393394959200497762833439851010265 = (267804812847922145920109437576010440116732053030938108269425601431377970528 : Int) * 1328361402264183750107167842963432618828605393394959200497762833439851010265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082P02LogY ^ 2) * q11EdgeS004G037082P02LogH3)) = q11EdgeS004G037082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P02LogY ^ 2) 2 3 q11EdgeS004G037082P02LogH3 q11EdgeS004G037082P02LogH2 q11EdgeS004G037082P02LogH3_exact hBridge32
theorem q11EdgeS004G037082P02LogH1_exact : hsum (q11EdgeS004G037082P02LogY ^ 2) 1 5 = q11EdgeS004G037082P02LogH1 := by
  have hBridge1 : q11EdgeS004G037082P02LogY = N3.frac (129745078851) (1229256706627) := rfl
  have hInt2 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129745078851 : Int) * (129745078851 : Int) * (1511072050787458345717129 : Int) = (16833785486052207480201 : Int) * 1229256706627 * 1229256706627 := rfl
  have hBridge6 : (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogY) = N3.frac (16833785486052207480201) (1511072050787458345717129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P02LogY ^ 2) = (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogY) := pow_two q11EdgeS004G037082P02LogY
  have hBridge8 : (q11EdgeS004G037082P02LogY ^ 2) = N3.frac (16833785486052207480201) (1511072050787458345717129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P02LogH1 = N3.frac (2020774294621086891871702913155395336503051621008334826473535729816970262502664749839535290929877569) (6021749364918732159577697114521283979474051192110071113033968896998568233877561469465225479695987555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P02LogH2 = N3.frac (267804812847922145920109437576010440116732053030938108269425601431377970528) (1328361402264183750107167842963432618828605393394959200497762833439851010265) := rfl
  have hInt19 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1328361402264183750107167842963432618828605393394959200497762833439851010265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2007249788306244053192565704840427993158017064036690371011322965666189411292520489821741826565329185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16833785486052207480201 : Int) * (267804812847922145920109437576010440116732053030938108269425601431377970528 : Int) * (2007249788306244053192565704840427993158017064036690371011322965666189411292520489821741826565329185 : Int) = (4508168771614279559712402771655781115011518990548151820737588050260283736714753339264488121516128 : Int) * 1511072050787458345717129 * 1328361402264183750107167842963432618828605393394959200497762833439851010265 := rfl
  have hBridge23 : ((q11EdgeS004G037082P02LogY ^ 2) * q11EdgeS004G037082P02LogH2) = N3.frac (4508168771614279559712402771655781115011518990548151820737588050260283736714753339264488121516128) (2007249788306244053192565704840427993158017064036690371011322965666189411292520489821741826565329185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2007249788306244053192565704840427993158017064036690371011322965666189411292520489821741826565329185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6021749364918732159577697114521283979474051192110071113033968896998568233877561469465225479695987555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2007249788306244053192565704840427993158017064036690371011322965666189411292520489821741826565329185 + (4508168771614279559712402771655781115011518990548151820737588050260283736714753339264488121516128 : Int) * 3) * (6021749364918732159577697114521283979474051192110071113033968896998568233877561469465225479695987555 : Int) = (2020774294621086891871702913155395336503051621008334826473535729816970262502664749839535290929877569 : Int) * 3 * 2007249788306244053192565704840427993158017064036690371011322965666189411292520489821741826565329185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082P02LogY ^ 2) * q11EdgeS004G037082P02LogH2)) = N3.frac (2020774294621086891871702913155395336503051621008334826473535729816970262502664749839535290929877569) (6021749364918732159577697114521283979474051192110071113033968896998568233877561469465225479695987555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6021749364918732159577697114521283979474051192110071113033968896998568233877561469465225479695987555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6021749364918732159577697114521283979474051192110071113033968896998568233877561469465225479695987555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2020774294621086891871702913155395336503051621008334826473535729816970262502664749839535290929877569 : Int) * 6021749364918732159577697114521283979474051192110071113033968896998568233877561469465225479695987555 = (2020774294621086891871702913155395336503051621008334826473535729816970262502664749839535290929877569 : Int) * 6021749364918732159577697114521283979474051192110071113033968896998568233877561469465225479695987555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082P02LogY ^ 2) * q11EdgeS004G037082P02LogH2)) = q11EdgeS004G037082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P02LogY ^ 2) 1 4 q11EdgeS004G037082P02LogH2 q11EdgeS004G037082P02LogH1 q11EdgeS004G037082P02LogH2_exact hBridge32
theorem q11EdgeS004G037082P02LogH0_exact : hsum (q11EdgeS004G037082P02LogY ^ 2) 0 6 = q11EdgeS004G037082P02LogH0 := by
  have hBridge1 : q11EdgeS004G037082P02LogY = N3.frac (129745078851) (1229256706627) := rfl
  have hInt2 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129745078851 : Int) * (129745078851 : Int) * (1511072050787458345717129 : Int) = (16833785486052207480201 : Int) * 1229256706627 * 1229256706627 := rfl
  have hBridge6 : (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogY) = N3.frac (16833785486052207480201) (1511072050787458345717129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P02LogY ^ 2) = (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogY) := pow_two q11EdgeS004G037082P02LogY
  have hBridge8 : (q11EdgeS004G037082P02LogY ^ 2) = N3.frac (16833785486052207480201) (1511072050787458345717129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P02LogH0 = N3.frac (3044438147722401106973328914440393266703300143718266284601846674200136679729942400694273466447254236819705440707287751946988) (3033099054058607826998691633104298698358004186819297721172847204890868537287050449540104798563228520612566298743266778109865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P02LogH1 = N3.frac (2020774294621086891871702913155395336503051621008334826473535729816970262502664749839535290929877569) (6021749364918732159577697114521283979474051192110071113033968896998568233877561469465225479695987555) := rfl
  have hInt19 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6021749364918732159577697114521283979474051192110071113033968896998568233877561469465225479695987555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3033099054058607826998691633104298698358004186819297721172847204890868537287050449540104798563228520612566298743266778109865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16833785486052207480201 : Int) * (2020774294621086891871702913155395336503051621008334826473535729816970262502664749839535290929877569 : Int) * (3033099054058607826998691633104298698358004186819297721172847204890868537287050449540104798563228520612566298743266778109865 : Int) = (11339093663793279974637281336094568345295956898968563428999469309268142442891951154168667884025716207139141964020973837123 : Int) * 1511072050787458345717129 * 6021749364918732159577697114521283979474051192110071113033968896998568233877561469465225479695987555 := rfl
  have hBridge23 : ((q11EdgeS004G037082P02LogY ^ 2) * q11EdgeS004G037082P02LogH1) = N3.frac (11339093663793279974637281336094568345295956898968563428999469309268142442891951154168667884025716207139141964020973837123) (3033099054058607826998691633104298698358004186819297721172847204890868537287050449540104798563228520612566298743266778109865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3033099054058607826998691633104298698358004186819297721172847204890868537287050449540104798563228520612566298743266778109865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3033099054058607826998691633104298698358004186819297721172847204890868537287050449540104798563228520612566298743266778109865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3033099054058607826998691633104298698358004186819297721172847204890868537287050449540104798563228520612566298743266778109865 + (11339093663793279974637281336094568345295956898968563428999469309268142442891951154168667884025716207139141964020973837123 : Int) * 1) * (3033099054058607826998691633104298698358004186819297721172847204890868537287050449540104798563228520612566298743266778109865 : Int) = (3044438147722401106973328914440393266703300143718266284601846674200136679729942400694273466447254236819705440707287751946988 : Int) * 1 * 3033099054058607826998691633104298698358004186819297721172847204890868537287050449540104798563228520612566298743266778109865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082P02LogY ^ 2) * q11EdgeS004G037082P02LogH1)) = N3.frac (3044438147722401106973328914440393266703300143718266284601846674200136679729942400694273466447254236819705440707287751946988) (3033099054058607826998691633104298698358004186819297721172847204890868537287050449540104798563228520612566298743266778109865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3033099054058607826998691633104298698358004186819297721172847204890868537287050449540104798563228520612566298743266778109865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3033099054058607826998691633104298698358004186819297721172847204890868537287050449540104798563228520612566298743266778109865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3044438147722401106973328914440393266703300143718266284601846674200136679729942400694273466447254236819705440707287751946988 : Int) * 3033099054058607826998691633104298698358004186819297721172847204890868537287050449540104798563228520612566298743266778109865 = (3044438147722401106973328914440393266703300143718266284601846674200136679729942400694273466447254236819705440707287751946988 : Int) * 3033099054058607826998691633104298698358004186819297721172847204890868537287050449540104798563228520612566298743266778109865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082P02LogY ^ 2) * q11EdgeS004G037082P02LogH1)) = q11EdgeS004G037082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P02LogY ^ 2) 0 5 q11EdgeS004G037082P02LogH1 q11EdgeS004G037082P02LogH0 q11EdgeS004G037082P02LogH1_exact hBridge32
theorem q11EdgeS004G037082P02LogP0_exact : (q11EdgeS004G037082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G037082P02LogP0 := by
  have hBridge1 : q11EdgeS004G037082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G037082P02LogP1_exact : (q11EdgeS004G037082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G037082P02LogP1 := by
  have hBridge1 : q11EdgeS004G037082P02LogP1 = N3.frac (16833785486052207480201) (1511072050787458345717129) := rfl
  have hBridge2 : q11EdgeS004G037082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082P02LogY = N3.frac (129745078851) (1229256706627) := rfl
  have hInt4 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (129745078851 : Int) * (129745078851 : Int) * (1511072050787458345717129 : Int) = (16833785486052207480201 : Int) * 1229256706627 * 1229256706627 := rfl
  have hBridge8 : (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogY) = N3.frac (16833785486052207480201) (1511072050787458345717129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P02LogY ^ 2) = (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogY) := pow_two q11EdgeS004G037082P02LogY
  have hBridge10 : (q11EdgeS004G037082P02LogY ^ 2) = N3.frac (16833785486052207480201) (1511072050787458345717129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (16833785486052207480201 : Int) * (1511072050787458345717129 : Int) = (16833785486052207480201 : Int) * 1 * 1511072050787458345717129 := rfl
  have hBridge15 : (q11EdgeS004G037082P02LogP0 * (q11EdgeS004G037082P02LogY ^ 2)) = N3.frac (16833785486052207480201) (1511072050787458345717129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16833785486052207480201 : Int) * 1511072050787458345717129 = (16833785486052207480201 : Int) * 1511072050787458345717129 := rfl
  have hBridge19 : (q11EdgeS004G037082P02LogP0 * (q11EdgeS004G037082P02LogY ^ 2)) = q11EdgeS004G037082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P02LogY ^ 2) 0 q11EdgeS004G037082P02LogP0 q11EdgeS004G037082P02LogP1 q11EdgeS004G037082P02LogP0_exact hBridge19
theorem q11EdgeS004G037082P02LogP2_exact : (q11EdgeS004G037082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G037082P02LogP2 := by
  have hBridge1 : q11EdgeS004G037082P02LogP2 = N3.frac (283376333790421955240939177946360937807000401) (2283338742671015094124872322528457456497284002641) := rfl
  have hBridge2 : q11EdgeS004G037082P02LogP1 = N3.frac (16833785486052207480201) (1511072050787458345717129) := rfl
  have hBridge3 : q11EdgeS004G037082P02LogY = N3.frac (129745078851) (1229256706627) := rfl
  have hInt4 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (129745078851 : Int) * (129745078851 : Int) * (1511072050787458345717129 : Int) = (16833785486052207480201 : Int) * 1229256706627 * 1229256706627 := rfl
  have hBridge8 : (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogY) = N3.frac (16833785486052207480201) (1511072050787458345717129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P02LogY ^ 2) = (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogY) := pow_two q11EdgeS004G037082P02LogY
  have hBridge10 : (q11EdgeS004G037082P02LogY ^ 2) = N3.frac (16833785486052207480201) (1511072050787458345717129) := hBridge9.trans hBridge8
  have hInt11 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2283338742671015094124872322528457456497284002641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16833785486052207480201 : Int) * (16833785486052207480201 : Int) * (2283338742671015094124872322528457456497284002641 : Int) = (283376333790421955240939177946360937807000401 : Int) * 1511072050787458345717129 * 1511072050787458345717129 := rfl
  have hBridge15 : (q11EdgeS004G037082P02LogP1 * (q11EdgeS004G037082P02LogY ^ 2)) = N3.frac (283376333790421955240939177946360937807000401) (2283338742671015094124872322528457456497284002641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2283338742671015094124872322528457456497284002641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2283338742671015094124872322528457456497284002641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (283376333790421955240939177946360937807000401 : Int) * 2283338742671015094124872322528457456497284002641 = (283376333790421955240939177946360937807000401 : Int) * 2283338742671015094124872322528457456497284002641 := rfl
  have hBridge19 : (q11EdgeS004G037082P02LogP1 * (q11EdgeS004G037082P02LogY ^ 2)) = q11EdgeS004G037082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P02LogY ^ 2) 1 q11EdgeS004G037082P02LogP1 q11EdgeS004G037082P02LogP2 q11EdgeS004G037082P02LogP1_exact hBridge19
theorem q11EdgeS004G037082P02LogP3_exact : (q11EdgeS004G037082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G037082P02LogP3 := by
  have hBridge1 : q11EdgeS004G037082P02LogP3 = N3.frac (4770296414851890840286458988233899081690111874050538651794406560601) (3450289356530347402875760631073850957996377645181712209085098268674937689) := rfl
  have hBridge2 : q11EdgeS004G037082P02LogP2 = N3.frac (283376333790421955240939177946360937807000401) (2283338742671015094124872322528457456497284002641) := rfl
  have hBridge3 : q11EdgeS004G037082P02LogY = N3.frac (129745078851) (1229256706627) := rfl
  have hInt4 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (129745078851 : Int) * (129745078851 : Int) * (1511072050787458345717129 : Int) = (16833785486052207480201 : Int) * 1229256706627 * 1229256706627 := rfl
  have hBridge8 : (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogY) = N3.frac (16833785486052207480201) (1511072050787458345717129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P02LogY ^ 2) = (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogY) := pow_two q11EdgeS004G037082P02LogY
  have hBridge10 : (q11EdgeS004G037082P02LogY ^ 2) = N3.frac (16833785486052207480201) (1511072050787458345717129) := hBridge9.trans hBridge8
  have hInt11 : (2283338742671015094124872322528457456497284002641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3450289356530347402875760631073850957996377645181712209085098268674937689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (283376333790421955240939177946360937807000401 : Int) * (16833785486052207480201 : Int) * (3450289356530347402875760631073850957996377645181712209085098268674937689 : Int) = (4770296414851890840286458988233899081690111874050538651794406560601 : Int) * 2283338742671015094124872322528457456497284002641 * 1511072050787458345717129 := rfl
  have hBridge15 : (q11EdgeS004G037082P02LogP2 * (q11EdgeS004G037082P02LogY ^ 2)) = N3.frac (4770296414851890840286458988233899081690111874050538651794406560601) (3450289356530347402875760631073850957996377645181712209085098268674937689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3450289356530347402875760631073850957996377645181712209085098268674937689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3450289356530347402875760631073850957996377645181712209085098268674937689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4770296414851890840286458988233899081690111874050538651794406560601 : Int) * 3450289356530347402875760631073850957996377645181712209085098268674937689 = (4770296414851890840286458988233899081690111874050538651794406560601 : Int) * 3450289356530347402875760631073850957996377645181712209085098268674937689 := rfl
  have hBridge19 : (q11EdgeS004G037082P02LogP2 * (q11EdgeS004G037082P02LogY ^ 2)) = q11EdgeS004G037082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P02LogY ^ 2) 2 q11EdgeS004G037082P02LogP2 q11EdgeS004G037082P02LogP3 q11EdgeS004G037082P02LogP2_exact hBridge19
theorem q11EdgeS004G037082P02LogP4_exact : (q11EdgeS004G037082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G037082P02LogP4 := by
  have hBridge1 : q11EdgeS004G037082P02LogP4 = N3.frac (80302146552500640022501818771857723695340353393372586184340657518165234950721121214160801) (5213635813782452086214456376208903878332511854640754210419020690042050418941611661874654094974881) := rfl
  have hBridge2 : q11EdgeS004G037082P02LogP3 = N3.frac (4770296414851890840286458988233899081690111874050538651794406560601) (3450289356530347402875760631073850957996377645181712209085098268674937689) := rfl
  have hBridge3 : q11EdgeS004G037082P02LogY = N3.frac (129745078851) (1229256706627) := rfl
  have hInt4 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (129745078851 : Int) * (129745078851 : Int) * (1511072050787458345717129 : Int) = (16833785486052207480201 : Int) * 1229256706627 * 1229256706627 := rfl
  have hBridge8 : (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogY) = N3.frac (16833785486052207480201) (1511072050787458345717129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P02LogY ^ 2) = (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogY) := pow_two q11EdgeS004G037082P02LogY
  have hBridge10 : (q11EdgeS004G037082P02LogY ^ 2) = N3.frac (16833785486052207480201) (1511072050787458345717129) := hBridge9.trans hBridge8
  have hInt11 : (3450289356530347402875760631073850957996377645181712209085098268674937689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5213635813782452086214456376208903878332511854640754210419020690042050418941611661874654094974881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4770296414851890840286458988233899081690111874050538651794406560601 : Int) * (16833785486052207480201 : Int) * (5213635813782452086214456376208903878332511854640754210419020690042050418941611661874654094974881 : Int) = (80302146552500640022501818771857723695340353393372586184340657518165234950721121214160801 : Int) * 3450289356530347402875760631073850957996377645181712209085098268674937689 * 1511072050787458345717129 := rfl
  have hBridge15 : (q11EdgeS004G037082P02LogP3 * (q11EdgeS004G037082P02LogY ^ 2)) = N3.frac (80302146552500640022501818771857723695340353393372586184340657518165234950721121214160801) (5213635813782452086214456376208903878332511854640754210419020690042050418941611661874654094974881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5213635813782452086214456376208903878332511854640754210419020690042050418941611661874654094974881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5213635813782452086214456376208903878332511854640754210419020690042050418941611661874654094974881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80302146552500640022501818771857723695340353393372586184340657518165234950721121214160801 : Int) * 5213635813782452086214456376208903878332511854640754210419020690042050418941611661874654094974881 = (80302146552500640022501818771857723695340353393372586184340657518165234950721121214160801 : Int) * 5213635813782452086214456376208903878332511854640754210419020690042050418941611661874654094974881 := rfl
  have hBridge19 : (q11EdgeS004G037082P02LogP3 * (q11EdgeS004G037082P02LogY ^ 2)) = q11EdgeS004G037082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P02LogY ^ 2) 3 q11EdgeS004G037082P02LogP3 q11EdgeS004G037082P02LogP4 q11EdgeS004G037082P02LogP3_exact hBridge19
theorem q11EdgeS004G037082P02LogP5_exact : (q11EdgeS004G037082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G037082P02LogP5 := by
  have hBridge1 : q11EdgeS004G037082P02LogP5 = N3.frac (1351789109134322583742739307821315486297636979029279699955978723466821844476848068830123075690395107099037801001) (7878179361191189161035562683387788826903906978751422652397005726989268928018312855948324152112281871720951425307186436649) := rfl
  have hBridge2 : q11EdgeS004G037082P02LogP4 = N3.frac (80302146552500640022501818771857723695340353393372586184340657518165234950721121214160801) (5213635813782452086214456376208903878332511854640754210419020690042050418941611661874654094974881) := rfl
  have hBridge3 : q11EdgeS004G037082P02LogY = N3.frac (129745078851) (1229256706627) := rfl
  have hInt4 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (129745078851 : Int) * (129745078851 : Int) * (1511072050787458345717129 : Int) = (16833785486052207480201 : Int) * 1229256706627 * 1229256706627 := rfl
  have hBridge8 : (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogY) = N3.frac (16833785486052207480201) (1511072050787458345717129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P02LogY ^ 2) = (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogY) := pow_two q11EdgeS004G037082P02LogY
  have hBridge10 : (q11EdgeS004G037082P02LogY ^ 2) = N3.frac (16833785486052207480201) (1511072050787458345717129) := hBridge9.trans hBridge8
  have hInt11 : (5213635813782452086214456376208903878332511854640754210419020690042050418941611661874654094974881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7878179361191189161035562683387788826903906978751422652397005726989268928018312855948324152112281871720951425307186436649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80302146552500640022501818771857723695340353393372586184340657518165234950721121214160801 : Int) * (16833785486052207480201 : Int) * (7878179361191189161035562683387788826903906978751422652397005726989268928018312855948324152112281871720951425307186436649 : Int) = (1351789109134322583742739307821315486297636979029279699955978723466821844476848068830123075690395107099037801001 : Int) * 5213635813782452086214456376208903878332511854640754210419020690042050418941611661874654094974881 * 1511072050787458345717129 := rfl
  have hBridge15 : (q11EdgeS004G037082P02LogP4 * (q11EdgeS004G037082P02LogY ^ 2)) = N3.frac (1351789109134322583742739307821315486297636979029279699955978723466821844476848068830123075690395107099037801001) (7878179361191189161035562683387788826903906978751422652397005726989268928018312855948324152112281871720951425307186436649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7878179361191189161035562683387788826903906978751422652397005726989268928018312855948324152112281871720951425307186436649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7878179361191189161035562683387788826903906978751422652397005726989268928018312855948324152112281871720951425307186436649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1351789109134322583742739307821315486297636979029279699955978723466821844476848068830123075690395107099037801001 : Int) * 7878179361191189161035562683387788826903906978751422652397005726989268928018312855948324152112281871720951425307186436649 = (1351789109134322583742739307821315486297636979029279699955978723466821844476848068830123075690395107099037801001 : Int) * 7878179361191189161035562683387788826903906978751422652397005726989268928018312855948324152112281871720951425307186436649 := rfl
  have hBridge19 : (q11EdgeS004G037082P02LogP4 * (q11EdgeS004G037082P02LogY ^ 2)) = q11EdgeS004G037082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P02LogY ^ 2) 4 q11EdgeS004G037082P02LogP4 q11EdgeS004G037082P02LogP5 q11EdgeS004G037082P02LogP4_exact hBridge19
theorem q11EdgeS004G037082P02LogP6_exact : (q11EdgeS004G037082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G037082P02LogP6 := by
  have hBridge1 : q11EdgeS004G037082P02LogP6 = N3.frac (22755727885548803037801602092424443141554779026376633551529146046155336147879085639625574177906986319195697626015730362027910285481201) (11904496643786598734530229759332965976305361085809662344944298213760500315083238307586501078914953020498446585948363386142561883139186188032660721) := rfl
  have hBridge2 : q11EdgeS004G037082P02LogP5 = N3.frac (1351789109134322583742739307821315486297636979029279699955978723466821844476848068830123075690395107099037801001) (7878179361191189161035562683387788826903906978751422652397005726989268928018312855948324152112281871720951425307186436649) := rfl
  have hBridge3 : q11EdgeS004G037082P02LogY = N3.frac (129745078851) (1229256706627) := rfl
  have hInt4 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (129745078851 : Int) * (129745078851 : Int) * (1511072050787458345717129 : Int) = (16833785486052207480201 : Int) * 1229256706627 * 1229256706627 := rfl
  have hBridge8 : (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogY) = N3.frac (16833785486052207480201) (1511072050787458345717129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P02LogY ^ 2) = (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogY) := pow_two q11EdgeS004G037082P02LogY
  have hBridge10 : (q11EdgeS004G037082P02LogY ^ 2) = N3.frac (16833785486052207480201) (1511072050787458345717129) := hBridge9.trans hBridge8
  have hInt11 : (7878179361191189161035562683387788826903906978751422652397005726989268928018312855948324152112281871720951425307186436649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11904496643786598734530229759332965976305361085809662344944298213760500315083238307586501078914953020498446585948363386142561883139186188032660721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1351789109134322583742739307821315486297636979029279699955978723466821844476848068830123075690395107099037801001 : Int) * (16833785486052207480201 : Int) * (11904496643786598734530229759332965976305361085809662344944298213760500315083238307586501078914953020498446585948363386142561883139186188032660721 : Int) = (22755727885548803037801602092424443141554779026376633551529146046155336147879085639625574177906986319195697626015730362027910285481201 : Int) * 7878179361191189161035562683387788826903906978751422652397005726989268928018312855948324152112281871720951425307186436649 * 1511072050787458345717129 := rfl
  have hBridge15 : (q11EdgeS004G037082P02LogP5 * (q11EdgeS004G037082P02LogY ^ 2)) = N3.frac (22755727885548803037801602092424443141554779026376633551529146046155336147879085639625574177906986319195697626015730362027910285481201) (11904496643786598734530229759332965976305361085809662344944298213760500315083238307586501078914953020498446585948363386142561883139186188032660721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11904496643786598734530229759332965976305361085809662344944298213760500315083238307586501078914953020498446585948363386142561883139186188032660721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11904496643786598734530229759332965976305361085809662344944298213760500315083238307586501078914953020498446585948363386142561883139186188032660721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22755727885548803037801602092424443141554779026376633551529146046155336147879085639625574177906986319195697626015730362027910285481201 : Int) * 11904496643786598734530229759332965976305361085809662344944298213760500315083238307586501078914953020498446585948363386142561883139186188032660721 = (22755727885548803037801602092424443141554779026376633551529146046155336147879085639625574177906986319195697626015730362027910285481201 : Int) * 11904496643786598734530229759332965976305361085809662344944298213760500315083238307586501078914953020498446585948363386142561883139186188032660721 := rfl
  have hBridge19 : (q11EdgeS004G037082P02LogP5 * (q11EdgeS004G037082P02LogY ^ 2)) = q11EdgeS004G037082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P02LogY ^ 2) 5 q11EdgeS004G037082P02LogP5 q11EdgeS004G037082P02LogP6 q11EdgeS004G037082P02LogP5_exact hBridge19
def q11EdgeS004G037082P02LogPositive : QI := ⟨((995092683125 : Rat) / 1099511627776), ((124386585391 : Rat) / 137438953472)⟩
theorem q11EdgeS004G037082P02LogPositive_exact : logPos q11EdgeS004G037082P02LogArgument q11EdgeS004G037082P02LogK = q11EdgeS004G037082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G037082P02LogArgument q11EdgeS004G037082P02LogK q11EdgeS004G037082P02LogDown q11EdgeS004G037082P02LogUp q11EdgeS004G037082P02LogY q11EdgeS004G037082P02LogH0 q11EdgeS004G037082P02LogP6 q11EdgeS004G037082P02LogPositive
    q11EdgeS004G037082P02LogDown_exact q11EdgeS004G037082P02LogUp_exact q11EdgeS004G037082P02LogY_exact q11EdgeS004G037082P02LogH0_exact q11EdgeS004G037082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P02LogDown = N3.frac (679500892739) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G037082P02LogUp = N3.frac (1359001785479) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G037082P02LogY = N3.frac (129745078851) (1229256706627) := rfl
  have hBridge7 : q11EdgeS004G037082P02LogH0 = N3.frac (3044438147722401106973328914440393266703300143718266284601846674200136679729942400694273466447254236819705440707287751946988) (3033099054058607826998691633104298698358004186819297721172847204890868537287050449540104798563228520612566298743266778109865) := rfl
  have hBridge8 : q11EdgeS004G037082P02LogP6 = N3.frac (22755727885548803037801602092424443141554779026376633551529146046155336147879085639625574177906986319195697626015730362027910285481201) (11904496643786598734530229759332965976305361085809662344944298213760500315083238307586501078914953020498446585948363386142561883139186188032660721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (679500892739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 679500892738 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G037082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1229256706627 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1229256706626 rfl
  have hInt15 : (0 : Int) * 1229256706627 ≤ (129745078851 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129745078851 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G037082P02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3033099054058607826998691633104298698358004186819297721172847204890868537287050449540104798563228520612566298743266778109865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3728457354065553295256976650747730426340043119294167159097940282900831345091092384936469071438273532672600633023839128650593825879575355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (129745078851 : Int) * (3044438147722401106973328914440393266703300143718266284601846674200136679729942400694273466447254236819705440707287751946988 : Int) * (3728457354065553295256976650747730426340043119294167159097940282900831345091092384936469071438273532672600633023839128650593825879575355 : Int) = (395000867533235317683304245958027056927869149968646091424681403884308840866538710163766748048356103788616509875160754586708486831950788 : Int) * 1229256706627 * 3033099054058607826998691633104298698358004186819297721172847204890868537287050449540104798563228520612566298743266778109865 := rfl
  have hBridge21 : (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogH0) = N3.frac (395000867533235317683304245958027056927869149968646091424681403884308840866538710163766748048356103788616509875160754586708486831950788) (3728457354065553295256976650747730426340043119294167159097940282900831345091092384936469071438273532672600633023839128650593825879575355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3728457354065553295256976650747730426340043119294167159097940282900831345091092384936469071438273532672600633023839128650593825879575355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3728457354065553295256976650747730426340043119294167159097940282900831345091092384936469071438273532672600633023839128650593825879575355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (395000867533235317683304245958027056927869149968646091424681403884308840866538710163766748048356103788616509875160754586708486831950788 : Int) * (3728457354065553295256976650747730426340043119294167159097940282900831345091092384936469071438273532672600633023839128650593825879575355 : Int) = (790001735066470635366608491916054113855738299937292182849362807768617681733077420327533496096712207577233019750321509173416973663901576 : Int) * 1 * 3728457354065553295256976650747730426340043119294167159097940282900831345091092384936469071438273532672600633023839128650593825879575355 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogH0)) = N3.frac (790001735066470635366608491916054113855738299937292182849362807768617681733077420327533496096712207577233019750321509173416973663901576) (3728457354065553295256976650747730426340043119294167159097940282900831345091092384936469071438273532672600633023839128650593825879575355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (11904496643786598734530229759332965976305361085809662344944298213760500315083238307586501078914953020498446585948363386142561883139186188032660721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14633682338393289123006596097931268572344971885626430277921122066008991470259017335353987545189177380602346472212357071530235509980219253749994878208523298067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129745078851 : Int) * (22755727885548803037801602092424443141554779026376633551529146046155336147879085639625574177906986319195697626015730362027910285481201 : Int) * (14633682338393289123006596097931268572344971885626430277921122066008991470259017335353987545189177380602346472212357071530235509980219253749994878208523298067 : Int) = (2952443708822428953548237197175735965160790959513117328967081225383118973900982562727001891828691442127824043387364444787665996252512344223180051 : Int) * 1229256706627 * 11904496643786598734530229759332965976305361085809662344944298213760500315083238307586501078914953020498446585948363386142561883139186188032660721 := rfl
  have hBridge31 : (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogP6) = N3.frac (2952443708822428953548237197175735965160790959513117328967081225383118973900982562727001891828691442127824043387364444787665996252512344223180051) (14633682338393289123006596097931268572344971885626430277921122066008991470259017335353987545189177380602346472212357071530235509980219253749994878208523298067) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1229256706627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (129745078851 : Int) * (129745078851 : Int) * (1511072050787458345717129 : Int) = (16833785486052207480201 : Int) * 1229256706627 * 1229256706627 := rfl
  have hBridge36 : (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogY) = N3.frac (16833785486052207480201) (1511072050787458345717129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G037082P02LogY ^ 2) = (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogY) := pow_two q11EdgeS004G037082P02LogY
  have hBridge38 : (q11EdgeS004G037082P02LogY ^ 2) = N3.frac (16833785486052207480201) (1511072050787458345717129) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1511072050787458345717129 - (16833785486052207480201 : Int) * 1) * (1511072050787458345717129 : Int) = (1494238265301406138236928 : Int) * 1 * 1511072050787458345717129 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G037082P02LogY ^ 2)) = N3.frac (1494238265301406138236928) (1511072050787458345717129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (14633682338393289123006596097931268572344971885626430277921122066008991470259017335353987545189177380602346472212357071530235509980219253749994878208523298067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1511072050787458345717129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14470658828543332428155299951427070456983765024872489626551447269905500200626114182552107177679843513800029760923729168828830249566082002415309687814350700544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1494238265301406138236928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2952443708822428953548237197175735965160790959513117328967081225383118973900982562727001891828691442127824043387364444787665996252512344223180051 : Int) * 1511072050787458345717129 * (14470658828543332428155299951427070456983765024872489626551447269905500200626114182552107177679843513800029760923729168828830249566082002415309687814350700544 : Int) = (2952443708822428953548237197175735965160790959513117328967081225383118973900982562727001891828691442127824043387364444787665996252512344223180051 : Int) * 14633682338393289123006596097931268572344971885626430277921122066008991470259017335353987545189177380602346472212357071530235509980219253749994878208523298067 * (1494238265301406138236928 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogP6) / ((1 : Rat) - (q11EdgeS004G037082P02LogY ^ 2))) = N3.frac (2952443708822428953548237197175735965160790959513117328967081225383118973900982562727001891828691442127824043387364444787665996252512344223180051) (14470658828543332428155299951427070456983765024872489626551447269905500200626114182552107177679843513800029760923729168828830249566082002415309687814350700544) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14470658828543332428155299951427070456983765024872489626551447269905500200626114182552107177679843513800029760923729168828830249566082002415309687814350700544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7235329414271666214077649975713535228491882512436244813275723634952750100313057091276053588839921756900014880461864584414415124783041001207654843907175350272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2952443708822428953548237197175735965160790959513117328967081225383118973900982562727001891828691442127824043387364444787665996252512344223180051 : Int) * (7235329414271666214077649975713535228491882512436244813275723634952750100313057091276053588839921756900014880461864584414415124783041001207654843907175350272 : Int) = (2952443708822428953548237197175735965160790959513117328967081225383118973900982562727001891828691442127824043387364444787665996252512344223180051 : Int) * 1 * 14470658828543332428155299951427070456983765024872489626551447269905500200626114182552107177679843513800029760923729168828830249566082002415309687814350700544 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogP6) / ((1 : Rat) - (q11EdgeS004G037082P02LogY ^ 2)))) = N3.frac (2952443708822428953548237197175735965160790959513117328967081225383118973900982562727001891828691442127824043387364444787665996252512344223180051) (7235329414271666214077649975713535228491882512436244813275723634952750100313057091276053588839921756900014880461864584414415124783041001207654843907175350272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G037082P02LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G037082P02LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G037082P02LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G037082P02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1359001785479 : Int) * 549755813888 - (679500892739 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G037082P02LogUp - q11EdgeS004G037082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1359001785478 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (679500892739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1359001785478 : Int) = (1 : Int) * 1099511627776 * (679500892739 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G037082P02LogUp - q11EdgeS004G037082P02LogDown) / q11EdgeS004G037082P02LogDown) = N3.frac (1) (1359001785478) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3728457354065553295256976650747730426340043119294167159097940282900831345091092384936469071438273532672600633023839128650593825879575355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (7235329414271666214077649975713535228491882512436244813275723634952750100313057091276053588839921756900014880461864584414415124783041001207654843907175350272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2785601824494591492419895240649711062969374767287954253111153599456808788620526980141280631703369876406505728977817864999549823041470785464947114904262509854720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((790001735066470635366608491916054113855738299937292182849362807768617681733077420327533496096712207577233019750321509173416973663901576 : Int) * 7235329414271666214077649975713535228491882512436244813275723634952750100313057091276053588839921756900014880461864584414415124783041001207654843907175350272 - (2952443708822428953548237197175735965160790959513117328967081225383118973900982562727001891828691442127824043387364444787665996252512344223180051 : Int) * 3728457354065553295256976650747730426340043119294167159097940282900831345091092384936469071438273532672600633023839128650593825879575355) * (2785601824494591492419895240649711062969374767287954253111153599456808788620526980141280631703369876406505728977817864999549823041470785464947114904262509854720 : Int) = (590225411094275366187356530091381758247323724164066255135233390415081097803060040209834344288607431482663192834251345835970343734153919028507413132731255979629 : Int) * 3728457354065553295256976650747730426340043119294167159097940282900831345091092384936469071438273532672600633023839128650593825879575355 * 7235329414271666214077649975713535228491882512436244813275723634952750100313057091276053588839921756900014880461864584414415124783041001207654843907175350272 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogH0)) - ((2 : Rat) * ((q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogP6) / ((1 : Rat) - (q11EdgeS004G037082P02LogY ^ 2))))) = N3.frac (590225411094275366187356530091381758247323724164066255135233390415081097803060040209834344288607431482663192834251345835970343734153919028507413132731255979629) (2785601824494591492419895240649711062969374767287954253111153599456808788620526980141280631703369876406505728977817864999549823041470785464947114904262509854720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G037082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2785601824494591492419895240649711062969374767287954253111153599456808788620526980141280631703369876406505728977817864999549823041470785464947114904262509854720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (265655691575488232843389057221385103508889652947230744658580169625931624280979822172287047548615443840647290132314478397326452545306280657286368837763072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((590225411094275366187356530091381758247323724164066255135233390415081097803060040209834344288607431482663192834251345835970343734153919028507413132731255979629 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2785601824494591492419895240649711062969374767287954253111153599456808788620526980141280631703369876406505728977817864999549823041470785464947114904262509854720) * (265655691575488232843389057221385103508889652947230744658580169625931624280979822172287047548615443840647290132314478397326452545306280657286368837763072000000000000000000000 : Int) = (240426775160345178598344998827860298154037133001222850657684483396595352037072228134174818442842755842643150113592908859090459098004501080950207678574812233711156950225277149 : Int) * 2785601824494591492419895240649711062969374767287954253111153599456808788620526980141280631703369876406505728977817864999549823041470785464947114904262509854720 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogH0)) - ((2 : Rat) * ((q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogP6) / ((1 : Rat) - (q11EdgeS004G037082P02LogY ^ 2))))) + ((q11EdgeS004G037082P02LogK : Rat) * L2.lo)) = N3.frac (240426775160345178598344998827860298154037133001222850657684483396595352037072228134174818442842755842643150113592908859090459098004501080950207678574812233711156950225277149) (265655691575488232843389057221385103508889652947230744658580169625931624280979822172287047548615443840647290132314478397326452545306280657286368837763072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3728457354065553295256976650747730426340043119294167159097940282900831345091092384936469071438273532672600633023839128650593825879575355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (7235329414271666214077649975713535228491882512436244813275723634952750100313057091276053588839921756900014880461864584414415124783041001207654843907175350272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2785601824494591492419895240649711062969374767287954253111153599456808788620526980141280631703369876406505728977817864999549823041470785464947114904262509854720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((790001735066470635366608491916054113855738299937292182849362807768617681733077420327533496096712207577233019750321509173416973663901576 : Int) * 7235329414271666214077649975713535228491882512436244813275723634952750100313057091276053588839921756900014880461864584414415124783041001207654843907175350272 + (2952443708822428953548237197175735965160790959513117328967081225383118973900982562727001891828691442127824043387364444787665996252512344223180051 : Int) * 3728457354065553295256976650747730426340043119294167159097940282900831345091092384936469071438273532672600633023839128650593825879575355) * (2785601824494591492419895240649711062969374767287954253111153599456808788620526980141280631703369876406505728977817864999549823041470785464947114904262509854720 : Int) = (590225411096548747843149800385613900889149040857240064174058490758385750346605041819738100861907222939371285244689770349378614356640421845621847637783104618899 : Int) * 3728457354065553295256976650747730426340043119294167159097940282900831345091092384936469071438273532672600633023839128650593825879575355 * 7235329414271666214077649975713535228491882512436244813275723634952750100313057091276053588839921756900014880461864584414415124783041001207654843907175350272 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogP6) / ((1 : Rat) - (q11EdgeS004G037082P02LogY ^ 2))))) = N3.frac (590225411096548747843149800385613900889149040857240064174058490758385750346605041819738100861907222939371285244689770349378614356640421845621847637783104618899) (2785601824494591492419895240649711062969374767287954253111153599456808788620526980141280631703369876406505728977817864999549823041470785464947114904262509854720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2785601824494591492419895240649711062969374767287954253111153599456808788620526980141280631703369876406505728977817864999549823041470785464947114904262509854720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1359001785478 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2785601824494591492419895240649711062969374767287954253111153599456808788620526980141280631703369876406505728977817864999549823041470785464947114904262509854720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((590225411096548747843149800385613900889149040857240064174058490758385750346605041819738100861907222939371285244689770349378614356640421845621847637783104618899 : Int) * 1359001785478 + (1 : Int) * 2785601824494591492419895240649711062969374767287954253111153599456808788620526980141280631703369876406505728977817864999549823041470785464947114904262509854720) * (2785601824494591492419895240649711062969374767287954253111153599456808788620526980141280631703369876406505728977817864999549823041470785464947114904262509854720 : Int) = (590225411098598488950380807623152940457891071721541455812151069901026759290735609325450476149486970484912772925397764870224219047318109793542781344546956149139 : Int) * 2785601824494591492419895240649711062969374767287954253111153599456808788620526980141280631703369876406505728977817864999549823041470785464947114904262509854720 * 1359001785478 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogP6) / ((1 : Rat) - (q11EdgeS004G037082P02LogY ^ 2))))) + ((q11EdgeS004G037082P02LogUp - q11EdgeS004G037082P02LogDown) / q11EdgeS004G037082P02LogDown)) = N3.frac (590225411098598488950380807623152940457891071721541455812151069901026759290735609325450476149486970484912772925397764870224219047318109793542781344546956149139) (2785601824494591492419895240649711062969374767287954253111153599456808788620526980141280631703369876406505728977817864999549823041470785464947114904262509854720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G037082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2785601824494591492419895240649711062969374767287954253111153599456808788620526980141280631703369876406505728977817864999549823041470785464947114904262509854720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (265655691575488232843389057221385103508889652947230744658580169625931624280979822172287047548615443840647290132314478397326452545306280657286368837763072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((590225411098598488950380807623152940457891071721541455812151069901026759290735609325450476149486970484912772925397764870224219047318109793542781344546956149139 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2785601824494591492419895240649711062969374767287954253111153599456808788620526980141280631703369876406505728977817864999549823041470785464947114904262509854720) * (265655691575488232843389057221385103508889652947230744658580169625931624280979822172287047548615443840647290132314478397326452545306280657286368837763072000000000000000000000 : Int) = (240426775160757463713187402178334252707926144651129477524968023574249009544090004882362164009544651173300237508579041376968074172366493786298691530470828445695309468965383971 : Int) * 2785601824494591492419895240649711062969374767287954253111153599456808788620526980141280631703369876406505728977817864999549823041470785464947114904262509854720 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogP6) / ((1 : Rat) - (q11EdgeS004G037082P02LogY ^ 2))))) + ((q11EdgeS004G037082P02LogUp - q11EdgeS004G037082P02LogDown) / q11EdgeS004G037082P02LogDown)) + ((q11EdgeS004G037082P02LogK : Rat) * L2.hi)) = N3.frac (240426775160757463713187402178334252707926144651129477524968023574249009544090004882362164009544651173300237508579041376968074172366493786298691530470828445695309468965383971) (265655691575488232843389057221385103508889652947230744658580169625931624280979822172287047548615443840647290132314478397326452545306280657286368837763072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (265655691575488232843389057221385103508889652947230744658580169625931624280979822172287047548615443840647290132314478397326452545306280657286368837763072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (995092683125 : Int) * 265655691575488232843389057221385103508889652947230744658580169625931624280979822172287047548615443840647290132314478397326452545306280657286368837763072000000000000000000000 ≤ (240426775160345178598344998827860298154037133001222850657684483396595352037072228134174818442842755842643150113592908859090459098004501080950207678574812233711156950225277149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205446624706982892157228662903199051312838984359315456422273311127432903683293797803108203151837621167707948788932207831265252716933041217002859358752719754410287997726490624 rfl
  have hInt114 : (240426775160345178598344998827860298154037133001222850657684483396595352037072228134174818442842755842643150113592908859090459098004501080950207678574812233711156950225277149 : Int) * 1099511627776 < ((995092683125 : Int)+1) * 265655691575488232843389057221385103508889652947230744658580169625931624280979822172287047548615443840647290132314478397326452545306280657286368837763072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60209066868505340686160394318186052196050668587915288236306858498498720597686024369178844396777822672939341343382270566061199828373239440283509479010352245589712002273509375 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogH0)) - ((2 : Rat) * ((q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogP6) / ((1 : Rat) - (q11EdgeS004G037082P02LogY ^ 2))))) + ((q11EdgeS004G037082P02LogK : Rat) * L2.lo))) = N3.frac (995092683125) 1099511627776 := root129_rdn_cert (995092683125 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (265655691575488232843389057221385103508889652947230744658580169625931624280979822172287047548615443840647290132314478397326452545306280657286368837763072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((995092683128 : Int)-1) * 265655691575488232843389057221385103508889652947230744658580169625931624280979822172287047548615443840647290132314478397326452545306280657286368837763072000000000000000000000 < (240426775160757463713187402178334252707926144651129477524968023574249009544090004882362164009544651173300237508579041376968074172366493786298691530470828445695309468965383971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127447519284192432058024541098783954723722423721234747168982157776687510889366534907552226809754650818707394202765222201122231751069901234269410811607590350195484551068778495 rfl
  have hInt118 : (240426775160757463713187402178334252707926144651129477524968023574249009544090004882362164009544651173300237508579041376968074172366493786298691530470828445695309468965383971 : Int) * 1099511627776 ≤ (995092683128 : Int) * 265655691575488232843389057221385103508889652947230744658580169625931624280979822172287047548615443840647290132314478397326452545306280657286368837763072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138208172291295800785364516122601148785167229225995997489598011849244113391613287264734820738860793021939895929549256196204220794236379423016958026155481649804515448931221504 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogP6) / ((1 : Rat) - (q11EdgeS004G037082P02LogY ^ 2))))) + ((q11EdgeS004G037082P02LogUp - q11EdgeS004G037082P02LogDown) / q11EdgeS004G037082P02LogDown)) + ((q11EdgeS004G037082P02LogK : Rat) * L2.hi))) = N3.frac (995092683128) 1099511627776 := root129_rup_cert (995092683128 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G037082P02LogPositive.lo = N3.frac (995092683125) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G037082P02LogPositive.hi = N3.frac (124386585391) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (995092683125 : Int) * 1099511627776 = (995092683125 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogH0)) - ((2 : Rat) * ((q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogP6) / ((1 : Rat) - (q11EdgeS004G037082P02LogY ^ 2))))) + ((q11EdgeS004G037082P02LogK : Rat) * L2.lo))) = q11EdgeS004G037082P02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (995092683128 : Int) * 137438953472 = (124386585391 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogH0)) + ((2 : Rat) * ((q11EdgeS004G037082P02LogY * q11EdgeS004G037082P02LogP6) / ((1 : Rat) - (q11EdgeS004G037082P02LogY ^ 2))))) + ((q11EdgeS004G037082P02LogUp - q11EdgeS004G037082P02LogDown) / q11EdgeS004G037082P02LogDown)) + ((q11EdgeS004G037082P02LogK : Rat) * L2.hi))) = q11EdgeS004G037082P02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G037082P02LogValue : QI := ⟨((995092683125 : Rat) / 1099511627776), ((124386585391 : Rat) / 137438953472)⟩
theorem q11EdgeS004G037082P02LogValue_exact : logI q11EdgeS004G037082P02LogArgument = q11EdgeS004G037082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G037082P02LogArgument q11EdgeS004G037082P02LogK q11EdgeS004G037082P02LogPositive q11EdgeS004G037082P02LogValue q11EdgeS004G037082P02LogK_exact q11EdgeS004G037082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P02LogArgument = N3.frac (119442883689399179446949045504917684323006841) (48318126169862809623498142125536946025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48318126169862809623498142125536946025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48318126169862809623498142125536946024999999 rfl
  have hInt7 : (0 : Int) * 48318126169862809623498142125536946025000000 < (119442883689399179446949045504917684323006841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119442883689399179446949045504917684323006840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G037082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082P02LogPositive.lo = N3.frac (995092683125) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G037082P02LogPositive.hi = N3.frac (124386585391) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G037082P02LogValue.lo = N3.frac (995092683125) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G037082P02LogValue.hi = N3.frac (124386585391) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (995092683125 : Int) * 1099511627776 = (995092683125 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G037082P02LogPositive.lo = q11EdgeS004G037082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (124386585391 : Int) * 137438953472 = (124386585391 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G037082P02LogPositive.hi = q11EdgeS004G037082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G037082P02AtanMagnitude : Rat := ((8263379114096377199221 : Rat) / 7152583400850000000000)
def q11EdgeS004G037082P02AtanReduced : Rat := ((7152583400850000000000 : Rat) / 8263379114096377199221)
def q11EdgeS004G037082P02AtanRatio : Rat := ((3820196261110868402337 : Rat) / 54511266658935508796884)
def q11EdgeS004G037082P02AtanDown : Rat := ((38527358351 : Rat) / 549755813888)
def q11EdgeS004G037082P02AtanUp : Rat := ((77054716703 : Rat) / 1099511627776)
def q11EdgeS004G037082P02AtanIndex : Nat := 3
theorem q11EdgeS004G037082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G037082P02AtanArgument = q11EdgeS004G037082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G037082P02AtanArgument = N3.frac (8263379114096377199221) (7152583400850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt5 : (0 : Int) * 7152583400850000000000 ≤ (8263379114096377199221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8263379114096377199221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G037082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G037082P02AtanMagnitude = N3.frac (8263379114096377199221) (7152583400850000000000) := rfl
  have hInt8 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8263379114096377199221 : Int) * 7152583400850000000000 = (8263379114096377199221 : Int) * 7152583400850000000000 := rfl
  have hBridge11 : q11EdgeS004G037082P02AtanArgument = q11EdgeS004G037082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G037082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G037082P02AtanMagnitude = q11EdgeS004G037082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G037082P02AtanMagnitude = N3.frac (8263379114096377199221) (7152583400850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt5 : (1 : Int) * 7152583400850000000000 < (8263379114096377199221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1110795713246377199220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G037082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8263379114096377199221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8263379114096377199221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7152583400850000000000 * (8263379114096377199221 : Int) = (7152583400850000000000 : Int) * 1 * (8263379114096377199221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G037082P02AtanMagnitude) = N3.frac (7152583400850000000000) (8263379114096377199221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G037082P02AtanReduced = N3.frac (7152583400850000000000) (8263379114096377199221) := rfl
  have hInt14 : (8263379114096377199221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8263379114096377199221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7152583400850000000000 : Int) * 8263379114096377199221 = (7152583400850000000000 : Int) * 8263379114096377199221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G037082P02AtanMagnitude) = q11EdgeS004G037082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G037082P02AtanIndex_exact : atIdx q11EdgeS004G037082P02AtanReduced = q11EdgeS004G037082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G037082P02AtanReduced = N3.frac (7152583400850000000000) (8263379114096377199221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8263379114096377199221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8263379114096377199220 rfl
  have hInt12 : (1 : Int) * 8263379114096377199221 ≤ (7152583400850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48957288092703622800779 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (8263379114096377199221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8263379114096377199220 rfl
  have hInt24 : (3 : Int) * 8263379114096377199221 ≤ (7152583400850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32430529864510868402337 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (8263379114096377199221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8263379114096377199220 rfl
  have hInt36 : (5 : Int) * 8263379114096377199221 ≤ (7152583400850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15903771636318114003895 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082P02AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G037082P02AtanIndex]
theorem q11EdgeS004G037082P02AtanRatio_exact : (q11EdgeS004G037082P02AtanReduced - (q11EdgeS004G037082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G037082P02AtanReduced * ((q11EdgeS004G037082P02AtanIndex : Rat) / 4)) = q11EdgeS004G037082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G037082P02AtanReduced = N3.frac (7152583400850000000000) (8263379114096377199221) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G037082P02AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G037082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G037082P02AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G037082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8263379114096377199221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33053516456385508796884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7152583400850000000000 : Int) * 4 - (3 : Int) * 8263379114096377199221) * (33053516456385508796884 : Int) = (3820196261110868402337 : Int) * 8263379114096377199221 * 4 := rfl
  have hBridge16 : (q11EdgeS004G037082P02AtanReduced - ((q11EdgeS004G037082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (3820196261110868402337) (33053516456385508796884) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8263379114096377199221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8263379114096377199221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7152583400850000000000 : Int) * (3 : Int) * (8263379114096377199221 : Int) = (5364437550637500000000 : Int) * 8263379114096377199221 * 4 := rfl
  have hBridge22 : (q11EdgeS004G037082P02AtanReduced * ((q11EdgeS004G037082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (5364437550637500000000) (8263379114096377199221) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8263379114096377199221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8263379114096377199221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8263379114096377199221 + (5364437550637500000000 : Int) * 1) * (8263379114096377199221 : Int) = (13627816664733877199221 : Int) * 1 * 8263379114096377199221 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G037082P02AtanReduced * ((q11EdgeS004G037082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (13627816664733877199221) (8263379114096377199221) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (33053516456385508796884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8263379114096377199221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54511266658935508796884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13627816664733877199221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3820196261110868402337 : Int) * 8263379114096377199221 * (54511266658935508796884 : Int) = (3820196261110868402337 : Int) * 33053516456385508796884 * (13627816664733877199221 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G037082P02AtanReduced - ((q11EdgeS004G037082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082P02AtanReduced * ((q11EdgeS004G037082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3820196261110868402337) (54511266658935508796884) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G037082P02AtanRatio = N3.frac (3820196261110868402337) (54511266658935508796884) := rfl
  have hInt35 : (54511266658935508796884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (54511266658935508796884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3820196261110868402337 : Int) * 54511266658935508796884 = (3820196261110868402337 : Int) * 54511266658935508796884 := rfl
  have hBridge38 : ((q11EdgeS004G037082P02AtanReduced - ((q11EdgeS004G037082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082P02AtanReduced * ((q11EdgeS004G037082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G037082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G037082P02AtanDown_exact : rdn q11EdgeS004G037082P02AtanRatio = q11EdgeS004G037082P02AtanDown := by
  have hBridge1 : q11EdgeS004G037082P02AtanRatio = N3.frac (3820196261110868402337) (54511266658935508796884) := rfl
  have hInt2 : 0 < (54511266658935508796884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (77054716702 : Int) * 54511266658935508796884 ≤ (3820196261110868402337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6346355826353872155944 rfl
  have hInt4 : (3820196261110868402337 : Int) * 1099511627776 < ((77054716702 : Int)+1) * 54511266658935508796884 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48164910832581636640939 rfl
  have hBridge5 : (rdn q11EdgeS004G037082P02AtanRatio) = N3.frac (77054716702) 1099511627776 := root129_rdn_cert (77054716702 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082P02AtanDown = N3.frac (38527358351) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77054716702 : Int) * 549755813888 = (38527358351 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G037082P02AtanRatio) = q11EdgeS004G037082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G037082P02AtanUp_exact : rup q11EdgeS004G037082P02AtanRatio = q11EdgeS004G037082P02AtanUp := by
  have hBridge1 : q11EdgeS004G037082P02AtanRatio = N3.frac (3820196261110868402337) (54511266658935508796884) := rfl
  have hInt2 : 0 < (54511266658935508796884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((77054716703 : Int)-1) * 54511266658935508796884 < (3820196261110868402337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6346355826353872155943 rfl
  have hInt4 : (3820196261110868402337 : Int) * 1099511627776 ≤ (77054716703 : Int) * 54511266658935508796884 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48164910832581636640940 rfl
  have hBridge5 : (rup q11EdgeS004G037082P02AtanRatio) = N3.frac (77054716703) 1099511627776 := root129_rup_cert (77054716703 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082P02AtanUp = N3.frac (77054716703) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77054716703 : Int) * 1099511627776 = (77054716703 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G037082P02AtanRatio) = q11EdgeS004G037082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G037082P02AtanH0 : Rat := ((8723526188596666600401799199528752543647302608989434541111459764619926106103023555881281968394156118555264081145861759397 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G037082P02AtanH1 : Rat := ((9608673812532834668200793425226552029283327774871606713368205071839954737789993863846680092767163 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G037082P02AtanH2 : Rat := ((19064780694748519653112999353661140235669540376110535168155670468714777317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G037082P02AtanH3 : Rat := ((9008636490061280280211706655708843675385799565439 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G037082P02AtanH4 : Rat := ((3311186787866672905489175 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G037082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082P02AtanP1 : Rat := ((1484357341506369439201 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G037082P02AtanP2 : Rat := ((2203316717283856669928525058038735235518401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G037082P02AtanP3 : Rat := ((3270509344964006479313434881084418303589252803076512370886237601 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G037082P02AtanP4 : Rat := ((4854604556662510381251515520123192777887223066079238229746772315655181994387209596801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G037082P02AtanP5 : Rat := ((7205967913792271130799210439645465042671210985611611851606201686024491711777822020904658519320367693596001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G037082P02AtanP6 : Rat := ((10696231375496894733471571458802521782704749066772712068585970487068548957016988824965293597686058549925124385256665825426235201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G037082P02AtanH6_exact : hsum (-q11EdgeS004G037082P02AtanDown ^ 2) 6 0 = q11EdgeS004G037082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G037082P02AtanDown = N3.frac (38527358351) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38527358351 : Int) * (38527358351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1484357341506369439201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanDown) = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P02AtanDown ^ 2) = (q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanDown) := pow_two q11EdgeS004G037082P02AtanDown
  have hBridge8 : (q11EdgeS004G037082P02AtanDown ^ 2) = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P02AtanDown ^ 2)) = N3.frac (-1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G037082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G037082P02AtanH5_exact : hsum (-q11EdgeS004G037082P02AtanDown ^ 2) 5 1 = q11EdgeS004G037082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G037082P02AtanDown = N3.frac (38527358351) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38527358351 : Int) * (38527358351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1484357341506369439201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanDown) = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P02AtanDown ^ 2) = (q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanDown) := pow_two q11EdgeS004G037082P02AtanDown
  have hBridge8 : (q11EdgeS004G037082P02AtanDown ^ 2) = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P02AtanDown ^ 2)) = N3.frac (-1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1484357341506369439201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P02AtanDown ^ 2)) * q11EdgeS004G037082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082P02AtanDown ^ 2)) * q11EdgeS004G037082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082P02AtanDown ^ 2)) * q11EdgeS004G037082P02AtanH6)) = q11EdgeS004G037082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P02AtanDown ^ 2) 5 0 q11EdgeS004G037082P02AtanH6 q11EdgeS004G037082P02AtanH5 q11EdgeS004G037082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_df7bc963a1f63e33 : q11EdgeS004G037082P02AtanH4 = N3.frac (3311186787866672905489175) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G037082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P02AtanH4_exact : hsum (-q11EdgeS004G037082P02AtanDown ^ 2) 4 2 = q11EdgeS004G037082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G037082P02AtanDown = N3.frac (38527358351) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38527358351 : Int) * (38527358351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1484357341506369439201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanDown) = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P02AtanDown ^ 2) = (q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanDown) := pow_two q11EdgeS004G037082P02AtanDown
  have hBridge8 : (q11EdgeS004G037082P02AtanDown ^ 2) = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P02AtanDown ^ 2)) = N3.frac (-1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P02AtanH4 = N3.frac (3311186787866672905489175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_df7bc963a1f63e33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1484357341506369439201 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1484357341506369439201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P02AtanDown ^ 2)) * q11EdgeS004G037082P02AtanH5) = N3.frac (-1484357341506369439201) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1484357341506369439201 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3311186787866672905489175 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082P02AtanDown ^ 2)) * q11EdgeS004G037082P02AtanH5)) = N3.frac (3311186787866672905489175) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3311186787866672905489175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3311186787866672905489175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082P02AtanDown ^ 2)) * q11EdgeS004G037082P02AtanH5)) = q11EdgeS004G037082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P02AtanDown ^ 2) 4 1 q11EdgeS004G037082P02AtanH5 q11EdgeS004G037082P02AtanH4 q11EdgeS004G037082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_054881b9459771bf : q11EdgeS004G037082P02AtanH3 = N3.frac (9008636490061280280211706655708843675385799565439) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G037082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P02AtanH3_exact : hsum (-q11EdgeS004G037082P02AtanDown ^ 2) 3 3 = q11EdgeS004G037082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G037082P02AtanDown = N3.frac (38527358351) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38527358351 : Int) * (38527358351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1484357341506369439201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanDown) = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P02AtanDown ^ 2) = (q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanDown) := pow_two q11EdgeS004G037082P02AtanDown
  have hBridge8 : (q11EdgeS004G037082P02AtanDown ^ 2) = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P02AtanDown ^ 2)) = N3.frac (-1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P02AtanH3 = N3.frac (9008636490061280280211706655708843675385799565439) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_054881b9459771bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P02AtanH4 = N3.frac (3311186787866672905489175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_df7bc963a1f63e33
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1484357341506369439201 : Int) * (3311186787866672905489175 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4914984417668789453370463817593929819326149175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P02AtanDown ^ 2)) * q11EdgeS004G037082P02AtanH4) = N3.frac (-4914984417668789453370463817593929819326149175) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4914984417668789453370463817593929819326149175 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9008636490061280280211706655708843675385799565439 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082P02AtanDown ^ 2)) * q11EdgeS004G037082P02AtanH4)) = N3.frac (9008636490061280280211706655708843675385799565439) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9008636490061280280211706655708843675385799565439 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9008636490061280280211706655708843675385799565439 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082P02AtanDown ^ 2)) * q11EdgeS004G037082P02AtanH4)) = q11EdgeS004G037082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P02AtanDown ^ 2) 3 2 q11EdgeS004G037082P02AtanH4 q11EdgeS004G037082P02AtanH3 q11EdgeS004G037082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1b99893e387dac9a : q11EdgeS004G037082P02AtanH2 = N3.frac (19064780694748519653112999353661140235669540376110535168155670468714777317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G037082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P02AtanH2_exact : hsum (-q11EdgeS004G037082P02AtanDown ^ 2) 2 4 = q11EdgeS004G037082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G037082P02AtanDown = N3.frac (38527358351) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38527358351 : Int) * (38527358351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1484357341506369439201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanDown) = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P02AtanDown ^ 2) = (q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanDown) := pow_two q11EdgeS004G037082P02AtanDown
  have hBridge8 : (q11EdgeS004G037082P02AtanDown ^ 2) = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P02AtanDown ^ 2)) = N3.frac (-1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P02AtanH2 = N3.frac (19064780694748519653112999353661140235669540376110535168155670468714777317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1b99893e387dac9a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P02AtanH3 = N3.frac (9008636490061280280211706655708843675385799565439) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_054881b9459771bf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1484357341506369439201 : Int) * (9008636490061280280211706655708843675385799565439 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-13372035710984633131228779314154863704986738949155272550969335931374239 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P02AtanDown ^ 2)) * q11EdgeS004G037082P02AtanH3) = N3.frac (-13372035710984633131228779314154863704986738949155272550969335931374239) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-13372035710984633131228779314154863704986738949155272550969335931374239 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19064780694748519653112999353661140235669540376110535168155670468714777317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082P02AtanDown ^ 2)) * q11EdgeS004G037082P02AtanH3)) = N3.frac (19064780694748519653112999353661140235669540376110535168155670468714777317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19064780694748519653112999353661140235669540376110535168155670468714777317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19064780694748519653112999353661140235669540376110535168155670468714777317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082P02AtanDown ^ 2)) * q11EdgeS004G037082P02AtanH3)) = q11EdgeS004G037082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P02AtanDown ^ 2) 2 3 q11EdgeS004G037082P02AtanH3 q11EdgeS004G037082P02AtanH2 q11EdgeS004G037082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fb9c1186f1fb1265 : q11EdgeS004G037082P02AtanH1 = N3.frac (9608673812532834668200793425226552029283327774871606713368205071839954737789993863846680092767163) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G037082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P02AtanH1_exact : hsum (-q11EdgeS004G037082P02AtanDown ^ 2) 1 5 = q11EdgeS004G037082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G037082P02AtanDown = N3.frac (38527358351) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38527358351 : Int) * (38527358351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1484357341506369439201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanDown) = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P02AtanDown ^ 2) = (q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanDown) := pow_two q11EdgeS004G037082P02AtanDown
  have hBridge8 : (q11EdgeS004G037082P02AtanDown ^ 2) = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P02AtanDown ^ 2)) = N3.frac (-1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P02AtanH1 = N3.frac (9608673812532834668200793425226552029283327774871606713368205071839954737789993863846680092767163) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fb9c1186f1fb1265
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P02AtanH2 = N3.frac (19064780694748519653112999353661140235669540376110535168155670468714777317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1b99893e387dac9a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1484357341506369439201 : Int) * (19064780694748519653112999353661140235669540376110535168155670468714777317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-28298947188458867604870913155606925271843019354697776041299057201700665634380492702230885403717 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P02AtanDown ^ 2)) * q11EdgeS004G037082P02AtanH2) = N3.frac (-28298947188458867604870913155606925271843019354697776041299057201700665634380492702230885403717) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-28298947188458867604870913155606925271843019354697776041299057201700665634380492702230885403717 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9608673812532834668200793425226552029283327774871606713368205071839954737789993863846680092767163 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082P02AtanDown ^ 2)) * q11EdgeS004G037082P02AtanH2)) = N3.frac (9608673812532834668200793425226552029283327774871606713368205071839954737789993863846680092767163) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9608673812532834668200793425226552029283327774871606713368205071839954737789993863846680092767163 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9608673812532834668200793425226552029283327774871606713368205071839954737789993863846680092767163 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082P02AtanDown ^ 2)) * q11EdgeS004G037082P02AtanH2)) = q11EdgeS004G037082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P02AtanDown ^ 2) 1 4 q11EdgeS004G037082P02AtanH2 q11EdgeS004G037082P02AtanH1 q11EdgeS004G037082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f898cd27858e9dad : q11EdgeS004G037082P02AtanH0 = N3.frac (8723526188596666600401799199528752543647302608989434541111459764619926106103023555881281968394156118555264081145861759397) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G037082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P02AtanH0_exact : hsum (-q11EdgeS004G037082P02AtanDown ^ 2) 0 6 = q11EdgeS004G037082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G037082P02AtanDown = N3.frac (38527358351) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38527358351 : Int) * (38527358351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1484357341506369439201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanDown) = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P02AtanDown ^ 2) = (q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanDown) := pow_two q11EdgeS004G037082P02AtanDown
  have hBridge8 : (q11EdgeS004G037082P02AtanDown ^ 2) = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P02AtanDown ^ 2)) = N3.frac (-1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P02AtanH0 = N3.frac (8723526188596666600401799199528752543647302608989434541111459764619926106103023555881281968394156118555264081145861759397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f898cd27858e9dad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P02AtanH1 = N3.frac (9608673812532834668200793425226552029283327774871606713368205071839954737789993863846680092767163) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fb9c1186f1fb1265
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1484357341506369439201 : Int) * (9608673812532834668200793425226552029283327774871606713368205071839954737789993863846680092767163 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-14262705515773109713200733079095253767180371628982911972753780705605153944197869305945716289122773950013741984577756763 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P02AtanDown ^ 2)) * q11EdgeS004G037082P02AtanH1) = N3.frac (-14262705515773109713200733079095253767180371628982911972753780705605153944197869305945716289122773950013741984577756763) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-14262705515773109713200733079095253767180371628982911972753780705605153944197869305945716289122773950013741984577756763 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8723526188596666600401799199528752543647302608989434541111459764619926106103023555881281968394156118555264081145861759397 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082P02AtanDown ^ 2)) * q11EdgeS004G037082P02AtanH1)) = N3.frac (8723526188596666600401799199528752543647302608989434541111459764619926106103023555881281968394156118555264081145861759397) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8723526188596666600401799199528752543647302608989434541111459764619926106103023555881281968394156118555264081145861759397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8723526188596666600401799199528752543647302608989434541111459764619926106103023555881281968394156118555264081145861759397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082P02AtanDown ^ 2)) * q11EdgeS004G037082P02AtanH1)) = q11EdgeS004G037082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P02AtanDown ^ 2) 0 5 q11EdgeS004G037082P02AtanH1 q11EdgeS004G037082P02AtanH0 q11EdgeS004G037082P02AtanH1_exact hBridge33
theorem q11EdgeS004G037082P02AtanP0_exact : (q11EdgeS004G037082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G037082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G037082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c1de3710dc5787d0 : q11EdgeS004G037082P02AtanP1 = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G037082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P02AtanP1_exact : (q11EdgeS004G037082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G037082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G037082P02AtanP1 = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c1de3710dc5787d0
  have hBridge2 : q11EdgeS004G037082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082P02AtanDown = N3.frac (38527358351) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38527358351 : Int) * (38527358351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1484357341506369439201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanDown) = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P02AtanDown ^ 2) = (q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanDown) := pow_two q11EdgeS004G037082P02AtanDown
  have hBridge10 : (q11EdgeS004G037082P02AtanDown ^ 2) = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1484357341506369439201 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1484357341506369439201 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P02AtanP0 * (q11EdgeS004G037082P02AtanDown ^ 2)) = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1484357341506369439201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1484357341506369439201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P02AtanP0 * (q11EdgeS004G037082P02AtanDown ^ 2)) = q11EdgeS004G037082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P02AtanDown ^ 2) 0 q11EdgeS004G037082P02AtanP0 q11EdgeS004G037082P02AtanP1 q11EdgeS004G037082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f1c9798c7f28e875 : q11EdgeS004G037082P02AtanP2 = N3.frac (2203316717283856669928525058038735235518401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G037082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P02AtanP2_exact : (q11EdgeS004G037082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G037082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G037082P02AtanP2 = N3.frac (2203316717283856669928525058038735235518401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f1c9798c7f28e875
  have hBridge2 : q11EdgeS004G037082P02AtanP1 = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c1de3710dc5787d0
  have hBridge3 : q11EdgeS004G037082P02AtanDown = N3.frac (38527358351) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38527358351 : Int) * (38527358351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1484357341506369439201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanDown) = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P02AtanDown ^ 2) = (q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanDown) := pow_two q11EdgeS004G037082P02AtanDown
  have hBridge10 : (q11EdgeS004G037082P02AtanDown ^ 2) = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1484357341506369439201 : Int) * (1484357341506369439201 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2203316717283856669928525058038735235518401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P02AtanP1 * (q11EdgeS004G037082P02AtanDown ^ 2)) = N3.frac (2203316717283856669928525058038735235518401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2203316717283856669928525058038735235518401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2203316717283856669928525058038735235518401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P02AtanP1 * (q11EdgeS004G037082P02AtanDown ^ 2)) = q11EdgeS004G037082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P02AtanDown ^ 2) 1 q11EdgeS004G037082P02AtanP1 q11EdgeS004G037082P02AtanP2 q11EdgeS004G037082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6cf722634bbf451a : q11EdgeS004G037082P02AtanP3 = N3.frac (3270509344964006479313434881084418303589252803076512370886237601) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G037082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P02AtanP3_exact : (q11EdgeS004G037082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G037082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G037082P02AtanP3 = N3.frac (3270509344964006479313434881084418303589252803076512370886237601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6cf722634bbf451a
  have hBridge2 : q11EdgeS004G037082P02AtanP2 = N3.frac (2203316717283856669928525058038735235518401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f1c9798c7f28e875
  have hBridge3 : q11EdgeS004G037082P02AtanDown = N3.frac (38527358351) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38527358351 : Int) * (38527358351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1484357341506369439201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanDown) = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P02AtanDown ^ 2) = (q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanDown) := pow_two q11EdgeS004G037082P02AtanDown
  have hBridge10 : (q11EdgeS004G037082P02AtanDown ^ 2) = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2203316717283856669928525058038735235518401 : Int) * (1484357341506369439201 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3270509344964006479313434881084418303589252803076512370886237601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P02AtanP2 * (q11EdgeS004G037082P02AtanDown ^ 2)) = N3.frac (3270509344964006479313434881084418303589252803076512370886237601) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3270509344964006479313434881084418303589252803076512370886237601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3270509344964006479313434881084418303589252803076512370886237601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P02AtanP2 * (q11EdgeS004G037082P02AtanDown ^ 2)) = q11EdgeS004G037082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P02AtanDown ^ 2) 2 q11EdgeS004G037082P02AtanP2 q11EdgeS004G037082P02AtanP3 q11EdgeS004G037082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2f66ec79c51af70b : q11EdgeS004G037082P02AtanP4 = N3.frac (4854604556662510381251515520123192777887223066079238229746772315655181994387209596801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G037082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P02AtanP4_exact : (q11EdgeS004G037082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G037082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G037082P02AtanP4 = N3.frac (4854604556662510381251515520123192777887223066079238229746772315655181994387209596801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2f66ec79c51af70b
  have hBridge2 : q11EdgeS004G037082P02AtanP3 = N3.frac (3270509344964006479313434881084418303589252803076512370886237601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6cf722634bbf451a
  have hBridge3 : q11EdgeS004G037082P02AtanDown = N3.frac (38527358351) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38527358351 : Int) * (38527358351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1484357341506369439201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanDown) = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P02AtanDown ^ 2) = (q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanDown) := pow_two q11EdgeS004G037082P02AtanDown
  have hBridge10 : (q11EdgeS004G037082P02AtanDown ^ 2) = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3270509344964006479313434881084418303589252803076512370886237601 : Int) * (1484357341506369439201 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (4854604556662510381251515520123192777887223066079238229746772315655181994387209596801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P02AtanP3 * (q11EdgeS004G037082P02AtanDown ^ 2)) = N3.frac (4854604556662510381251515520123192777887223066079238229746772315655181994387209596801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4854604556662510381251515520123192777887223066079238229746772315655181994387209596801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (4854604556662510381251515520123192777887223066079238229746772315655181994387209596801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P02AtanP3 * (q11EdgeS004G037082P02AtanDown ^ 2)) = q11EdgeS004G037082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P02AtanDown ^ 2) 3 q11EdgeS004G037082P02AtanP3 q11EdgeS004G037082P02AtanP4 q11EdgeS004G037082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b85db9085a4ac6f9 : q11EdgeS004G037082P02AtanP5 = N3.frac (7205967913792271130799210439645465042671210985611611851606201686024491711777822020904658519320367693596001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G037082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P02AtanP5_exact : (q11EdgeS004G037082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G037082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G037082P02AtanP5 = N3.frac (7205967913792271130799210439645465042671210985611611851606201686024491711777822020904658519320367693596001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b85db9085a4ac6f9
  have hBridge2 : q11EdgeS004G037082P02AtanP4 = N3.frac (4854604556662510381251515520123192777887223066079238229746772315655181994387209596801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2f66ec79c51af70b
  have hBridge3 : q11EdgeS004G037082P02AtanDown = N3.frac (38527358351) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38527358351 : Int) * (38527358351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1484357341506369439201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanDown) = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P02AtanDown ^ 2) = (q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanDown) := pow_two q11EdgeS004G037082P02AtanDown
  have hBridge10 : (q11EdgeS004G037082P02AtanDown ^ 2) = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4854604556662510381251515520123192777887223066079238229746772315655181994387209596801 : Int) * (1484357341506369439201 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (7205967913792271130799210439645465042671210985611611851606201686024491711777822020904658519320367693596001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P02AtanP4 * (q11EdgeS004G037082P02AtanDown ^ 2)) = N3.frac (7205967913792271130799210439645465042671210985611611851606201686024491711777822020904658519320367693596001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7205967913792271130799210439645465042671210985611611851606201686024491711777822020904658519320367693596001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (7205967913792271130799210439645465042671210985611611851606201686024491711777822020904658519320367693596001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P02AtanP4 * (q11EdgeS004G037082P02AtanDown ^ 2)) = q11EdgeS004G037082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P02AtanDown ^ 2) 4 q11EdgeS004G037082P02AtanP4 q11EdgeS004G037082P02AtanP5 q11EdgeS004G037082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5c525c2f4c845939 : q11EdgeS004G037082P02AtanP6 = N3.frac (10696231375496894733471571458802521782704749066772712068585970487068548957016988824965293597686058549925124385256665825426235201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G037082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P02AtanP6_exact : (q11EdgeS004G037082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G037082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G037082P02AtanP6 = N3.frac (10696231375496894733471571458802521782704749066772712068585970487068548957016988824965293597686058549925124385256665825426235201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5c525c2f4c845939
  have hBridge2 : q11EdgeS004G037082P02AtanP5 = N3.frac (7205967913792271130799210439645465042671210985611611851606201686024491711777822020904658519320367693596001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b85db9085a4ac6f9
  have hBridge3 : q11EdgeS004G037082P02AtanDown = N3.frac (38527358351) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38527358351 : Int) * (38527358351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1484357341506369439201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanDown) = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P02AtanDown ^ 2) = (q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanDown) := pow_two q11EdgeS004G037082P02AtanDown
  have hBridge10 : (q11EdgeS004G037082P02AtanDown ^ 2) = N3.frac (1484357341506369439201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7205967913792271130799210439645465042671210985611611851606201686024491711777822020904658519320367693596001 : Int) * (1484357341506369439201 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (10696231375496894733471571458802521782704749066772712068585970487068548957016988824965293597686058549925124385256665825426235201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P02AtanP5 * (q11EdgeS004G037082P02AtanDown ^ 2)) = N3.frac (10696231375496894733471571458802521782704749066772712068585970487068548957016988824965293597686058549925124385256665825426235201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10696231375496894733471571458802521782704749066772712068585970487068548957016988824965293597686058549925124385256665825426235201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (10696231375496894733471571458802521782704749066772712068585970487068548957016988824965293597686058549925124385256665825426235201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P02AtanP5 * (q11EdgeS004G037082P02AtanDown ^ 2)) = q11EdgeS004G037082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P02AtanDown ^ 2) 5 q11EdgeS004G037082P02AtanP5 q11EdgeS004G037082P02AtanP6 q11EdgeS004G037082P02AtanP5_exact hBridge19
def q11EdgeS004G037082P02AtanSeries : QI := ⟨((1320517970282173434035433075077860298793822690858325786718138234982053643462479239201611108559194370615510668594335510486340696234195703767840166745488963769 : Rat) / (45045 * 2 ^ 507)), ((1320517970299341715097085832124892631389202915905537845993760526792833125719581163907978247366094849913721633160558588323389690285987204873967223781314053959 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G037082P02AtanShifted : QI := ⟨((1284188328502768721682994101111666918257094365044002051443213573508522389426049327880855962316005130160218953200889852187685643032062829000428172224905226383017652087587177 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1284188328504406016555328232512577829010709503448237200575322921600999495853977595049366504537537827423915120949698911615918149827914233367984664222140247435745461945073303 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G037082P02AtanPositive : QI := ⟨((1543127708905322612591762664443647568563684150596187428073088006947903965350209618403832463687546077786860858786367139947830533699885094684640307943218022113019787045667177 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1543127708906959907473096422305293447001304668022248700484713873653907063809526731988107797587487500961489454593575879109880282358927779777209629000579349777691394725740183 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G037082P02AtanValue : QI := ⟨((235660733599 : Rat) / 274877906944), ((471321467199 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_d6af1847af578bfd : q11EdgeS004G037082P02AtanSeries.lo = N3.frac (1320517970282173434035433075077860298793822690858325786718138234982053643462479239201611108559194370615510668594335510486340696234195703767840166745488963769) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G037082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3bd06fc6206b3efb : q11EdgeS004G037082P02AtanSeries.hi = N3.frac (1320517970299341715097085832124892631389202915905537845993760526792833125719581163907978247366094849913721633160558588323389690285987204873967223781314053959) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G037082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P02AtanSeries_exact : atser q11EdgeS004G037082P02AtanRatio = q11EdgeS004G037082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G037082P02AtanRatio q11EdgeS004G037082P02AtanDown q11EdgeS004G037082P02AtanUp q11EdgeS004G037082P02AtanH0 q11EdgeS004G037082P02AtanP6 q11EdgeS004G037082P02AtanSeries
    q11EdgeS004G037082P02AtanDown_exact q11EdgeS004G037082P02AtanUp_exact q11EdgeS004G037082P02AtanH0_exact q11EdgeS004G037082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P02AtanDown = N3.frac (38527358351) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G037082P02AtanUp = N3.frac (77054716703) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G037082P02AtanH0 = N3.frac (8723526188596666600401799199528752543647302608989434541111459764619926106103023555881281968394156118555264081145861759397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f898cd27858e9dad
  have hBridge7 : q11EdgeS004G037082P02AtanP6 = N3.frac (10696231375496894733471571458802521782704749066772712068585970487068548957016988824965293597686058549925124385256665825426235201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5c525c2f4c845939
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (38527358351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38527358351 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G037082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (38527358351 : Int) * (8723526188596666600401799199528752543647302608989434541111459764619926106103023555881281968394156118555264081145861759397 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (336094419552396983917753038345389199577102396171073178538258452184230004404971236662032424009596308793817899651745358704995560674347 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanH0) = N3.frac (336094419552396983917753038345389199577102396171073178538258452184230004404971236662032424009596308793817899651745358704995560674347) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (38527358351 : Int) * (10696231375496894733471571458802521782704749066772712068585970487068548957016988824965293597686058549925124385256665825426235201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (412097539208978504084183867864388590064749221325085104934554174806399997168580824454400281575976802149732691409032145367651770905737513551 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanP6) = N3.frac (412097539208978504084183867864388590064749221325085104934554174806399997168580824454400281575976802149732691409032145367651770905737513551) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (412097539208978504084183867864388590064749221325085104934554174806399997168580824454400281575976802149732691409032145367651770905737513551 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (412097539208978504084183867864388590064749221325085104934554174806399997168580824454400281575976802149732691409032145367651770905737513551 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanP6) / (13 : Rat)) = N3.frac (412097539208978504084183867864388590064749221325085104934554174806399997168580824454400281575976802149732691409032145367651770905737513551) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((336094419552396983917753038345389199577102396171073178538258452184230004404971236662032424009596308793817899651745358704995560674347 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (412097539208978504084183867864388590064749221325085104934554174806399997168580824454400281575976802149732691409032145367651770905737513551 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1320517970282173434035433075077860298793822690858325786718138234982053643462479239201611108559194370615510668594335510486340696234195703767840166745488963769 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanH0) - ((q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanP6) / (13 : Rat))) = N3.frac (1320517970282173434035433075077860298793822690858325786718138234982053643462479239201611108559194370615510668594335510486340696234195703767840166745488963769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((336094419552396983917753038345389199577102396171073178538258452184230004404971236662032424009596308793817899651745358704995560674347 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (412097539208978504084183867864388590064749221325085104934554174806399997168580824454400281575976802149732691409032145367651770905737513551 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1320517970282176289871379793298893602188026991071254935430242017821830839922910647553591486824307839609461990113574408133892160826963101594612543506457872199 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanH0) + ((q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanP6) / (13 : Rat))) = N3.frac (1320517970282176289871379793298893602188026991071254935430242017821830839922910647553591486824307839609461990113574408133892160826963101594612543506457872199) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((77054716703 : Int) * 549755813888 - (38527358351 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G037082P02AtanUp - q11EdgeS004G037082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1320517970282176289871379793298893602188026991071254935430242017821830839922910647553591486824307839609461990113574408133892160826963101594612543506457872199 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1320517970299341715097085832124892631389202915905537845993760526792833125719581163907978247366094849913721633160558588323389690285987204873967223781314053959 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanH0) + ((q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G037082P02AtanUp - q11EdgeS004G037082P02AtanDown)) = N3.frac (1320517970299341715097085832124892631389202915905537845993760526792833125719581163907978247366094849913721633160558588323389690285987204873967223781314053959) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G037082P02AtanSeries.lo = N3.frac (1320517970282173434035433075077860298793822690858325786718138234982053643462479239201611108559194370615510668594335510486340696234195703767840166745488963769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d6af1847af578bfd
  have hBridge52 : q11EdgeS004G037082P02AtanSeries.hi = N3.frac (1320517970299341715097085832124892631389202915905537845993760526792833125719581163907978247366094849913721633160558588323389690285987204873967223781314053959) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3bd06fc6206b3efb
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1320517970282173434035433075077860298793822690858325786718138234982053643462479239201611108559194370615510668594335510486340696234195703767840166745488963769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1320517970282173434035433075077860298793822690858325786718138234982053643462479239201611108559194370615510668594335510486340696234195703767840166745488963769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanH0) - ((q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanP6) / (13 : Rat))) = q11EdgeS004G037082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1320517970299341715097085832124892631389202915905537845993760526792833125719581163907978247366094849913721633160558588323389690285987204873967223781314053959 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1320517970299341715097085832124892631389202915905537845993760526792833125719581163907978247366094849913721633160558588323389690285987204873967223781314053959 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanH0) + ((q11EdgeS004G037082P02AtanDown * q11EdgeS004G037082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G037082P02AtanUp - q11EdgeS004G037082P02AtanDown)) = q11EdgeS004G037082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bcbef42a3c19d7c7 : q11EdgeS004G037082P02AtanShifted.lo = N3.frac (1284188328502768721682994101111666918257094365044002051443213573508522389426049327880855962316005130160218953200889852187685643032062829000428172224905226383017652087587177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G037082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6817733980454c95 : q11EdgeS004G037082P02AtanShifted.hi = N3.frac (1284188328504406016555328232512577829010709503448237200575322921600999495853977595049366504537537827423915120949698911615918149827914233367984664222140247435745461945073303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G037082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P02AtanShifted_exact : atanS q11EdgeS004G037082P02AtanReduced = q11EdgeS004G037082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G037082P02AtanReduced q11EdgeS004G037082P02AtanRatio q11EdgeS004G037082P02AtanIndex q11EdgeS004G037082P02AtanSeries q11EdgeS004G037082P02AtanShifted
    q11EdgeS004G037082P02AtanIndex_exact q11EdgeS004G037082P02AtanRatio_exact q11EdgeS004G037082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G037082P02AtanSeries.lo = N3.frac (1320517970282173434035433075077860298793822690858325786718138234982053643462479239201611108559194370615510668594335510486340696234195703767840166745488963769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d6af1847af578bfd
  have hBridge9 : q11EdgeS004G037082P02AtanSeries.hi = N3.frac (1320517970299341715097085832124892631389202915905537845993760526792833125719581163907978247366094849913721633160558588323389690285987204873967223781314053959) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3bd06fc6206b3efb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1320517970282173434035433075077860298793822690858325786718138234982053643462479239201611108559194370615510668594335510486340696234195703767840166745488963769 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1284188328502768721682994101111666918257094365044002051443213573508522389426049327880855962316005130160218953200889852187685643032062829000428172224905226383017652087587177 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G037082P02AtanSeries.lo) = N3.frac (1284188328502768721682994101111666918257094365044002051443213573508522389426049327880855962316005130160218953200889852187685643032062829000428172224905226383017652087587177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1320517970299341715097085832124892631389202915905537845993760526792833125719581163907978247366094849913721633160558588323389690285987204873967223781314053959 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1284188328504406016555328232512577829010709503448237200575322921600999495853977595049366504537537827423915120949698911615918149827914233367984664222140247435745461945073303 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G037082P02AtanSeries.hi) = N3.frac (1284188328504406016555328232512577829010709503448237200575322921600999495853977595049366504537537827423915120949698911615918149827914233367984664222140247435745461945073303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G037082P02AtanShifted.lo = N3.frac (1284188328502768721682994101111666918257094365044002051443213573508522389426049327880855962316005130160218953200889852187685643032062829000428172224905226383017652087587177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bcbef42a3c19d7c7
  have hBridge21 : q11EdgeS004G037082P02AtanShifted.hi = N3.frac (1284188328504406016555328232512577829010709503448237200575322921600999495853977595049366504537537827423915120949698911615918149827914233367984664222140247435745461945073303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6817733980454c95
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1284188328502768721682994101111666918257094365044002051443213573508522389426049327880855962316005130160218953200889852187685643032062829000428172224905226383017652087587177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1284188328502768721682994101111666918257094365044002051443213573508522389426049327880855962316005130160218953200889852187685643032062829000428172224905226383017652087587177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G037082P02AtanSeries.lo) = q11EdgeS004G037082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1284188328504406016555328232512577829010709503448237200575322921600999495853977595049366504537537827423915120949698911615918149827914233367984664222140247435745461945073303 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1284188328504406016555328232512577829010709503448237200575322921600999495853977595049366504537537827423915120949698911615918149827914233367984664222140247435745461945073303 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G037082P02AtanSeries.hi) = q11EdgeS004G037082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G037082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c8b3932682779111 : q11EdgeS004G037082P02AtanPositive.lo = N3.frac (1543127708905322612591762664443647568563684150596187428073088006947903965350209618403832463687546077786860858786367139947830533699885094684640307943218022113019787045667177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G037082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dfeff3d16adad85d : q11EdgeS004G037082P02AtanPositive.hi = N3.frac (1543127708906959907473096422305293447001304668022248700484713873653907063809526731988107797587487500961489454593575879109880282358927779777209629000579349777691394725740183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G037082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P02AtanPositive_exact : atanP q11EdgeS004G037082P02AtanMagnitude = q11EdgeS004G037082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G037082P02AtanMagnitude q11EdgeS004G037082P02AtanReduced q11EdgeS004G037082P02AtanShifted q11EdgeS004G037082P02AtanPositive
    q11EdgeS004G037082P02AtanReduced_exact q11EdgeS004G037082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P02AtanMagnitude = N3.frac (8263379114096377199221) (7152583400850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt7 : (1 : Int) * 7152583400850000000000 < (8263379114096377199221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1110795713246377199220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G037082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G037082P02AtanShifted.lo = N3.frac (1284188328502768721682994101111666918257094365044002051443213573508522389426049327880855962316005130160218953200889852187685643032062829000428172224905226383017652087587177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bcbef42a3c19d7c7
  have hBridge24 : q11EdgeS004G037082P02AtanShifted.hi = N3.frac (1284188328504406016555328232512577829010709503448237200575322921600999495853977595049366504537537827423915120949698911615918149827914233367984664222140247435745461945073303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6817733980454c95
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1284188328504406016555328232512577829010709503448237200575322921600999495853977595049366504537537827423915120949698911615918149827914233367984664222140247435745461945073303 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1543127708905322612591762664443647568563684150596187428073088006947903965350209618403832463687546077786860858786367139947830533699885094684640307943218022113019787045667177 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G037082P02AtanShifted.hi) = N3.frac (1543127708905322612591762664443647568563684150596187428073088006947903965350209618403832463687546077786860858786367139947830533699885094684640307943218022113019787045667177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1284188328502768721682994101111666918257094365044002051443213573508522389426049327880855962316005130160218953200889852187685643032062829000428172224905226383017652087587177 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1543127708906959907473096422305293447001304668022248700484713873653907063809526731988107797587487500961489454593575879109880282358927779777209629000579349777691394725740183 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G037082P02AtanShifted.lo) = N3.frac (1543127708906959907473096422305293447001304668022248700484713873653907063809526731988107797587487500961489454593575879109880282358927779777209629000579349777691394725740183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G037082P02AtanPositive.lo = N3.frac (1543127708905322612591762664443647568563684150596187428073088006947903965350209618403832463687546077786860858786367139947830533699885094684640307943218022113019787045667177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c8b3932682779111
  have hBridge46 : q11EdgeS004G037082P02AtanPositive.hi = N3.frac (1543127708906959907473096422305293447001304668022248700484713873653907063809526731988107797587487500961489454593575879109880282358927779777209629000579349777691394725740183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dfeff3d16adad85d
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (1543127708905322612591762664443647568563684150596187428073088006947903965350209618403832463687546077786860858786367139947830533699885094684640307943218022113019787045667177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1543127708905322612591762664443647568563684150596187428073088006947903965350209618403832463687546077786860858786367139947830533699885094684640307943218022113019787045667177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G037082P02AtanShifted.hi) = q11EdgeS004G037082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1543127708906959907473096422305293447001304668022248700484713873653907063809526731988107797587487500961489454593575879109880282358927779777209629000579349777691394725740183 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1543127708906959907473096422305293447001304668022248700484713873653907063809526731988107797587487500961489454593575879109880282358927779777209629000579349777691394725740183 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G037082P02AtanShifted.lo) = q11EdgeS004G037082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G037082P02AtanValue_exact : atanI q11EdgeS004G037082P02AtanArgument = q11EdgeS004G037082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G037082P02AtanArgument q11EdgeS004G037082P02AtanMagnitude q11EdgeS004G037082P02AtanPositive q11EdgeS004G037082P02AtanValue
    q11EdgeS004G037082P02AtanMagnitude_exact q11EdgeS004G037082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P02AtanArgument = N3.frac (8263379114096377199221) (7152583400850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt7 : (0 : Int) * 7152583400850000000000 ≤ (8263379114096377199221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8263379114096377199221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G037082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082P02AtanPositive.lo = N3.frac (1543127708905322612591762664443647568563684150596187428073088006947903965350209618403832463687546077786860858786367139947830533699885094684640307943218022113019787045667177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c8b3932682779111
  have hBridge10 : q11EdgeS004G037082P02AtanPositive.hi = N3.frac (1543127708906959907473096422305293447001304668022248700484713873653907063809526731988107797587487500961489454593575879109880282358927779777209629000579349777691394725740183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dfeff3d16adad85d
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (942642934396 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1543127708905322612591762664443647568563684150596187428073088006947903965350209618403832463687546077786860858786367139947830533699885094684640307943218022113019787045667177 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1721194341777490195026419795861321539887042963168888685815434118165409727405214777278407432016285569843157148099237831554607705605062188539155903080653097478395831204708352 rfl
  have hInt13 : (1543127708905322612591762664443647568563684150596187428073088006947903965350209618403832463687546077786860858786367139947830533699885094684640307943218022113019787045667177 : Int) * 1099511627776 < ((942642934396 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 78730950369503341774656008503903116016260759536309720462335164987548608276530404908078179663650376920291224539018313447958106420199133849603661436722902521604168795291647 rfl
  have hBridge14 : (rdn q11EdgeS004G037082P02AtanPositive.lo) = N3.frac (942642934396) 1099511627776 := root129_rdn_cert (942642934396 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((942642934398 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1543127708906959907473096422305293447001304668022248700484713873653907063809526731988107797587487500961489454593575879109880282358927779777209629000579349777691394725740183 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1721493809755089522622640790925651675287742594084208088161934852915808662143923728782430326122286503300958246538899079347737801576464304048903186538857146286329696782123007 rfl
  have hInt17 : (1543127708906959907473096422305293447001304668022248700484713873653907063809526731988107797587487500961489454593575879109880282358927779777209629000579349777691394725740183 : Int) * 1099511627776 ≤ (942642934398 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 78431482391904014178435013439572980615561128620990318115834430237149673537821453404055285557649443462490126099357065654828010448797018339856377978518853713670303217876992 rfl
  have hBridge18 : (rup q11EdgeS004G037082P02AtanPositive.hi) = N3.frac (942642934398) 1099511627776 := root129_rup_cert (942642934398 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G037082P02AtanValue.lo = N3.frac (235660733599) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G037082P02AtanValue.hi = N3.frac (471321467199) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (942642934396 : Int) * 274877906944 = (235660733599 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G037082P02AtanPositive.lo) = q11EdgeS004G037082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (942642934398 : Int) * 549755813888 = (471321467199 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G037082P02AtanPositive.hi) = q11EdgeS004G037082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G037082P02 : EV := ⟨⟨((127178338933 : Rat) / 549755813888), ((254356677871 : Rat) / 1099511627776)⟩, ⟨((995092683125 : Rat) / 2199023255552), ((124386585391 : Rat) / 274877906944)⟩, ⟨((235660733599 : Rat) / 274877906944), ((471321467199 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G037082P02AtU_exact : edge q11EdgeS004G037082P02U q11EdgeS004G037082Y = q11EdgeS004G037082P02 := by
  refine q11Edge082_exact q11EdgeS004G037082P02U q11EdgeS004G037082Y q11EdgeS004G037082P02LogArgument q11EdgeS004G037082P02AtanArgument q11EdgeS004G037082P02LogValue q11EdgeS004G037082P02AtanValue q11EdgeS004G037082P02
    q11EdgeS004G037082P02LogArgument_exact q11EdgeS004G037082P02AtanArgument_exact q11EdgeS004G037082P02LogValue_exact q11EdgeS004G037082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P02U = N3.frac (8263379114096377199221) (6951124093976657645000) := rfl
  have hBridge5 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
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
  have hInt17 : 0 < (6951124093976657645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6951124093976657644999 rfl
  have hInt18 : (0 : Int) * 6951124093976657645000 ≤ (8263379114096377199221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8263379114096377199221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G037082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1390224818795331529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1390224818795331528 rfl
  have hInt22 : (0 : Int) * 1390224818795331529 ≤ (1430516680170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1430516680170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G037082P02LogValue.lo = N3.frac (995092683125) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G037082P02LogValue.hi = N3.frac (124386585391) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (995092683125 : Int) * (2199023255552 : Int) = (995092683125 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P02LogValue.lo) = N3.frac (995092683125) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (124386585391 : Int) * (274877906944 : Int) = (124386585391 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P02LogValue.hi) = N3.frac (124386585391) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G037082P02AtanValue.lo = N3.frac (235660733599) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G037082P02AtanValue.hi = N3.frac (471321467199) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((995092683125 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1203930572427 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P02LogValue.lo) - (1 : Rat)) = N3.frac (-1203930572427) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8263379114096377199221 : Int) * (-1203930572427 : Int) * (15285683534882496088403649495040000 : Int) = (-9948534747015367546305049548479367 : Int) * 6951124093976657645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P02LogValue.lo) - (1 : Rat))) = N3.frac (-9948534747015367546305049548479367) (15285683534882496088403649495040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2985485065406737517266337792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1430516680170000000 : Int) * (235660733599 : Int) * (2985485065406737517266337792 : Int) = (2633723517769283250248671875 : Int) * 1390224818795331529 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G037082Y * q11EdgeS004G037082P02AtanValue.lo) = N3.frac (2633723517769283250248671875) (2985485065406737517266337792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2985485065406737517266337792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (15285683534882496088403649495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9948534747015367546305049548479367 : Int) * 2985485065406737517266337792 + (2633723517769283250248671875 : Int) * 15285683534882496088403649495040000) * (15285683534882496088403649495040000 : Int) = (3536129663963362694968150451520633 : Int) * 15285683534882496088403649495040000 * 2985485065406737517266337792 := rfl
  have hBridge57 : ((q11EdgeS004G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P02AtanValue.lo)) = N3.frac (3536129663963362694968150451520633) (15285683534882496088403649495040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((124386585391 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-150491321553 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P02LogValue.hi) - (1 : Rat)) = N3.frac (-150491321553) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1910710441860312011050456186880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8263379114096377199221 : Int) * (-150491321553 : Int) * (1910710441860312011050456186880000 : Int) = (-1243566843373822176120345052110213 : Int) * 6951124093976657645000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1243566843373822176120345052110213) (1910710441860312011050456186880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5970970130813475034532675584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1430516680170000000 : Int) * (471321467199 : Int) * (5970970130813475034532675584 : Int) = (5267447035549742412061171875 : Int) * 1390224818795331529 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G037082Y * q11EdgeS004G037082P02AtanValue.hi) = N3.frac (5267447035549742412061171875) (5970970130813475034532675584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1910710441860312011050456186880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5970970130813475034532675584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1910710441860312011050456186880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1243566843373822176120345052110213 : Int) * 5970970130813475034532675584 + (5267447035549742412061171875 : Int) * 1910710441860312011050456186880000) * (1910710441860312011050456186880000 : Int) = (442016208002095395739229947889787 : Int) * 1910710441860312011050456186880000 * 5970970130813475034532675584 := rfl
  have hBridge77 : ((q11EdgeS004G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P02AtanValue.hi)) = N3.frac (442016208002095395739229947889787) (1910710441860312011050456186880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (15285683534882496088403649495040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (254356677866 : Int) * 15285683534882496088403649495040000 ≤ (3536129663963362694968150451520633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7629572651013134638857719495262208 rfl
  have hInt80 : (3536129663963362694968150451520633 : Int) * 1099511627776 < ((254356677866 : Int)+1) * 15285683534882496088403649495040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7656110883869361449545929999777791 rfl
  have hBridge81 : (rdn ((q11EdgeS004G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P02AtanValue.lo))) = N3.frac (254356677866) 1099511627776 := root129_rdn_cert (254356677866 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1910710441860312011050456186880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((254356677871 : Int)-1) * 1910710441860312011050456186880000 < (442016208002095395739229947889787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 650159655622850182282680270323711 rfl
  have hInt84 : (442016208002095395739229947889787 : Int) * 1099511627776 ≤ (254356677871 : Int) * 1910710441860312011050456186880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1260550786237461828767775916556288 rfl
  have hBridge85 : (rup ((q11EdgeS004G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P02AtanValue.hi))) = N3.frac (254356677871) 1099511627776 := root129_rup_cert (254356677871 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G037082P02.g.lo = N3.frac (127178338933) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (254356677866 : Int) * 549755813888 = (127178338933 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P02AtanValue.lo))) = q11EdgeS004G037082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G037082P02.g.hi = N3.frac (254356677871) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (254356677871 : Int) * 1099511627776 = (254356677871 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G037082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P02AtanValue.hi))) = q11EdgeS004G037082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G037082P02.l.lo = N3.frac (995092683125) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (995092683125 : Int) * 2199023255552 = (995092683125 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P02LogValue.lo) = q11EdgeS004G037082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G037082P02.l.hi = N3.frac (124386585391) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (124386585391 : Int) * 274877906944 = (124386585391 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P02LogValue.hi) = q11EdgeS004G037082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G037082P02.a.lo = N3.frac (235660733599) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (235660733599 : Int) * 274877906944 = (235660733599 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G037082P02AtanValue.lo = q11EdgeS004G037082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G037082P02.a.hi = N3.frac (471321467199) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (471321467199 : Int) * 549755813888 = (471321467199 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G037082P02AtanValue.hi = q11EdgeS004G037082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G037082P02_exact : edge (q11EdgeS004G037082X - pinnedEdge 2) q11EdgeS004G037082Y = q11EdgeS004G037082P02 := by
  rw [q11EdgeS004G037082P02U_exact]
  exact q11EdgeS004G037082P02AtU_exact

end Li2Lean.P0.Q11Data
end
