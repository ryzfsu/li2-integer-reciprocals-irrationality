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
def q11EdgeS004G037082P04U : Rat := ((6525598090602212787971 : Rat) / 6951124093976657645000)
def q11EdgeS004G037082P04LogArgument : Rat := ((93742879746186197118999425392775804602296841 : Rat) / 48318126169862809623498142125536946025000000)
def q11EdgeS004G037082P04AtanArgument : Rat := ((6525598090602212787971 : Rat) / 7152583400850000000000)
theorem q11EdgeS004G037082P04U_exact : q11EdgeS004G037082X - pinnedEdge 4 = q11EdgeS004G037082P04U := by
  have hBridge1 : q11EdgeS004G037082X = N3.frac (11738941161084706021721) (6951124093976657645000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11738941161084706021721 : Int) * 32 - (24 : Int) * 6951124093976657645000) * (6951124093976657645000 : Int) = (6525598090602212787971 : Int) * 6951124093976657645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G037082X - pinnedEdge 4) = N3.frac (6525598090602212787971) (6951124093976657645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G037082P04U = N3.frac (6525598090602212787971) (6951124093976657645000) := rfl
  have hInt9 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6525598090602212787971 : Int) * 6951124093976657645000 = (6525598090602212787971 : Int) * 6951124093976657645000 := rfl
  have hBridge12 : (q11EdgeS004G037082X - pinnedEdge 4) = q11EdgeS004G037082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G037082P04LogArgument_exact : q11EdgeS004G037082P04U ^ 2 + q11EdgeS004G037082Y ^ 2 = q11EdgeS004G037082P04LogArgument := by
  have hBridge1 : q11EdgeS004G037082P04U = N3.frac (6525598090602212787971) (6951124093976657645000) := rfl
  have hInt2 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6525598090602212787971 : Int) * (6525598090602212787971 : Int) * (48318126169862809623498142125536946025000000 : Int) = (42583430440071245338276925392775804602296841 : Int) * 6951124093976657645000 * 6951124093976657645000 := rfl
  have hBridge6 : (q11EdgeS004G037082P04U * q11EdgeS004G037082P04U) = N3.frac (42583430440071245338276925392775804602296841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P04U ^ 2) = (q11EdgeS004G037082P04U * q11EdgeS004G037082P04U) := pow_two q11EdgeS004G037082P04U
  have hBridge8 : (q11EdgeS004G037082P04U ^ 2) = N3.frac (42583430440071245338276925392775804602296841) (48318126169862809623498142125536946025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((42583430440071245338276925392775804602296841 : Int) * 1932725046794512384939925685021477841 + (2046377972244598071228900000000000000 : Int) * 48318126169862809623498142125536946025000000) * (48318126169862809623498142125536946025000000 : Int) = (93742879746186197118999425392775804602296841 : Int) * 48318126169862809623498142125536946025000000 * 1932725046794512384939925685021477841 := rfl
  have hBridge21 : ((q11EdgeS004G037082P04U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = N3.frac (93742879746186197118999425392775804602296841) (48318126169862809623498142125536946025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G037082P04LogArgument = N3.frac (93742879746186197118999425392775804602296841) (48318126169862809623498142125536946025000000) := rfl
  have hInt23 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93742879746186197118999425392775804602296841 : Int) * 48318126169862809623498142125536946025000000 = (93742879746186197118999425392775804602296841 : Int) * 48318126169862809623498142125536946025000000 := rfl
  have hBridge26 : ((q11EdgeS004G037082P04U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = q11EdgeS004G037082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G037082P04AtanArgument_exact : q11EdgeS004G037082P04U / q11EdgeS004G037082Y = q11EdgeS004G037082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G037082P04U = N3.frac (6525598090602212787971) (6951124093976657645000) := rfl
  have hBridge2 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1430516680170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6525598090602212787971 : Int) * 1390224818795331529 * (7152583400850000000000 : Int) = (6525598090602212787971 : Int) * 6951124093976657645000 * (1430516680170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G037082P04U / q11EdgeS004G037082Y) = N3.frac (6525598090602212787971) (7152583400850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G037082P04AtanArgument = N3.frac (6525598090602212787971) (7152583400850000000000) := rfl
  have hInt10 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6525598090602212787971 : Int) * 7152583400850000000000 = (6525598090602212787971 : Int) * 7152583400850000000000 := rfl
  have hBridge13 : (q11EdgeS004G037082P04U / q11EdgeS004G037082Y) = q11EdgeS004G037082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G037082P04LogK : Int := 1
def q11EdgeS004G037082P04LogDown : Rat := ((1066591303021 : Rat) / 1099511627776)
def q11EdgeS004G037082P04LogUp : Rat := ((533295651511 : Rat) / 549755813888)
def q11EdgeS004G037082P04LogY : Rat := ((-32920324755 : Rat) / 2166102930797)
theorem q11EdgeS004G037082P04LogK_exact : logRed q11EdgeS004G037082P04LogArgument = q11EdgeS004G037082P04LogK := by
  have hBridge1 : q11EdgeS004G037082P04LogArgument = N3.frac (93742879746186197118999425392775804602296841) (48318126169862809623498142125536946025000000) := rfl
  have hInt2 : (48318126169862809623498142125536946025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-18703579067949170704684610470693327647855239 : Int) * 93742879746186197118999425392775804602296841 + (36287155615807745081026178849064735391095075 : Int) * 48318126169862809623498142125536946025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G037082P04LogArgument.num = (93742879746186197118999425392775804602296841 : Int) ∧ q11EdgeS004G037082P04LogArgument.den = (48318126169862809623498142125536946025000000 : Nat) := N3.canonical hInt2 (-18703579067949170704684610470693327647855239) (36287155615807745081026178849064735391095075) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 93742879746186197118999425392775804602296841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (93742879746186197118999425392775804602296841 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 93742879746186197118999425392775804602296841 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (93742879746186197118999425392775804602296841 : Int) * 1 * (96636252339725619246996284251073892050000000 : Int) = (93742879746186197118999425392775804602296841 : Int) * 48318126169862809623498142125536946025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G037082P04LogArgument / pow2z (1 : Int)) = N3.frac (93742879746186197118999425392775804602296841) (96636252339725619246996284251073892050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (93742879746186197118999425392775804602296841 : Int) * 3 ≤ (4 : Int) * 96636252339725619246996284251073892050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105316370120343885630986860825968154393109477 rfl
  have hBridge42 : (q11EdgeS004G037082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (96636252339725619246996284251073892050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96636252339725619246996284251073892049999999 rfl
  have hInt45 : (2 : Int) * 96636252339725619246996284251073892050000000 ≤ (93742879746186197118999425392775804602296841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87956134559107352863005707676179629706890523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G037082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 145 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G037082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G037082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 93742879746186197118999425392775804602296841 : Int) - (Nat.log2 48318126169862809623498142125536946025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G037082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G037082P04LogDown_exact : rdn (q11EdgeS004G037082P04LogArgument / pow2z q11EdgeS004G037082P04LogK) = q11EdgeS004G037082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G037082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G037082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P04LogArgument = N3.frac (93742879746186197118999425392775804602296841) (48318126169862809623498142125536946025000000) := rfl
  have hInt10 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96636252339725619246996284251073892050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93742879746186197118999425392775804602296841 : Int) * 1 * (96636252339725619246996284251073892050000000 : Int) = (93742879746186197118999425392775804602296841 : Int) * 48318126169862809623498142125536946025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P04LogArgument / pow2z q11EdgeS004G037082P04LogK) = N3.frac (93742879746186197118999425392775804602296841) (96636252339725619246996284251073892050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (96636252339725619246996284251073892050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1066591303021 : Int) * 96636252339725619246996284251073892050000000 ≤ (93742879746186197118999425392775804602296841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44899128024376130321389429136119073202655616 rfl
  have hInt18 : (93742879746186197118999425392775804602296841 : Int) * 1099511627776 < ((1066591303021 : Int)+1) * 96636252339725619246996284251073892050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51737124315349488925606855114954818847344383 rfl
  have hBridge19 : (rdn (q11EdgeS004G037082P04LogArgument / pow2z q11EdgeS004G037082P04LogK)) = N3.frac (1066591303021) 1099511627776 := root129_rdn_cert (1066591303021 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082P04LogDown = N3.frac (1066591303021) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1066591303021 : Int) * 1099511627776 = (1066591303021 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G037082P04LogArgument / pow2z q11EdgeS004G037082P04LogK)) = q11EdgeS004G037082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082P04LogUp_exact : rup (q11EdgeS004G037082P04LogArgument / pow2z q11EdgeS004G037082P04LogK) = q11EdgeS004G037082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G037082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G037082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P04LogArgument = N3.frac (93742879746186197118999425392775804602296841) (48318126169862809623498142125536946025000000) := rfl
  have hInt10 : (48318126169862809623498142125536946025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (96636252339725619246996284251073892050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93742879746186197118999425392775804602296841 : Int) * 1 * (96636252339725619246996284251073892050000000 : Int) = (93742879746186197118999425392775804602296841 : Int) * 48318126169862809623498142125536946025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P04LogArgument / pow2z q11EdgeS004G037082P04LogK) = N3.frac (93742879746186197118999425392775804602296841) (96636252339725619246996284251073892050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (96636252339725619246996284251073892050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1066591303022 : Int)-1) * 96636252339725619246996284251073892050000000 < (93742879746186197118999425392775804602296841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44899128024376130321389429136119073202655615 rfl
  have hInt18 : (93742879746186197118999425392775804602296841 : Int) * 1099511627776 ≤ (1066591303022 : Int) * 96636252339725619246996284251073892050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51737124315349488925606855114954818847344384 rfl
  have hBridge19 : (rup (q11EdgeS004G037082P04LogArgument / pow2z q11EdgeS004G037082P04LogK)) = N3.frac (1066591303022) 1099511627776 := root129_rup_cert (1066591303022 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082P04LogUp = N3.frac (533295651511) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1066591303022 : Int) * 549755813888 = (533295651511 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G037082P04LogArgument / pow2z q11EdgeS004G037082P04LogK)) = q11EdgeS004G037082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082P04LogY_exact : logCoordinate q11EdgeS004G037082P04LogDown = q11EdgeS004G037082P04LogY := by
  have hBridge1 : q11EdgeS004G037082P04LogDown = N3.frac (1066591303021) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1066591303021 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-32920324755 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G037082P04LogDown - (1 : Rat)) = N3.frac (-32920324755) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1066591303021 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2166102930797 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G037082P04LogDown + (1 : Rat)) = N3.frac (2166102930797) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-32920324755 : Int) * 1099511627776 * (2166102930797 : Int) = (-32920324755 : Int) * 1099511627776 * (2166102930797 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G037082P04LogDown - (1 : Rat)) / (q11EdgeS004G037082P04LogDown + (1 : Rat))) = N3.frac (-32920324755) (2166102930797) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G037082P04LogDown = ((q11EdgeS004G037082P04LogDown - (1 : Rat)) / (q11EdgeS004G037082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G037082P04LogDown = N3.frac (-32920324755) (2166102930797) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G037082P04LogY = N3.frac (-32920324755) (2166102930797) := rfl
  have hInt23 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-32920324755 : Int) * 2166102930797 = (-32920324755 : Int) * 2166102930797 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G037082P04LogDown = q11EdgeS004G037082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G037082P04LogH0 : Rat := ((175111660259520159115102334204780441786533879289237241845193902606158194994223818028379147765910967250740969658747100016314748 : Rat) / 175098177133147893235392238103601536616832705202696623971988536642412045757158677494721737734696815314722947193125282797118773)
def q11EdgeS004G037082P04LogH1 : Rat := ((37323609597701767242361205987157185031794609160856700751946646409883266443108379401392254803918072717 : Rat) / 111955310725113807523429206540441477741023546344303831501753774792155671653979911944077527586020654791)
def q11EdgeS004G037082P04LogH2 : Rat := ((7954940279974643069641520132850821746020787390116480162846275157800627962208 : Rat) / 39768139111610459053229218146277632391644887984897352001340716228143130316665)
def q11EdgeS004G037082P04LogH3 : Rat := ((242207213593529571530689047034185640642145643386791 : Rat) / 1695145905798255386989083781851285347884329304593437)
def q11EdgeS004G037082P04LogH4 : Rat := ((51621774704918654673897524 : Rat) / 464508188773927944134465691)
def q11EdgeS004G037082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082P04LogP1 : Rat := ((1083747781974665810025 : Rat) / 4692001906807352971055209)
def q11EdgeS004G037082P04LogP2 : Rat := ((1174509254935007779612296050281689390500625 : Rat) / 22014881893483836194663425738328381141354926033681)
def q11EdgeS004G037082P04LogP3 : Rat := ((1272871799944531994715651471053340512184205742080865205893765625 : Rat) / 103293867822364828709686280899422421796480228532200914289196665527644494329)
def q11EdgeS004G037082P04LogP4 : Rat := ((1379471989927987096307508034422502973296823406517763261063979332783113601988125390625 : Rat) / 484655024784042456811381846495417652558543490667981954553046644121886024476103514909426526346409761)
def q11EdgeS004G037082P04LogP5 : Rat := ((1494999709380634549889855310585364218635939064718806201534426894329668880162460536962953637409785166015625 : Rat) / 2274002300430492119940158936410409566452372794840215895740110865485870724118943863567814775775283315775622690819808867495049)
def q11EdgeS004G037082P04LogP6 : Rat := ((1620202619094032680545680251874851383845229781306670358972670087106045718226793324907248736604826921778678606773973242431640625 : Rat) / 10669623129704176160716144120610817183008087285135267355932188284848553284142999646979151010634168636272810832977349674231514821525137965706113160241)
theorem q11EdgeS004G037082P04LogH6_exact : hsum (q11EdgeS004G037082P04LogY ^ 2) 6 0 = q11EdgeS004G037082P04LogH6 := by
  have hBridge1 : q11EdgeS004G037082P04LogY = N3.frac (-32920324755) (2166102930797) := rfl
  have hInt2 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-32920324755 : Int) * (-32920324755 : Int) * (4692001906807352971055209 : Int) = (1083747781974665810025 : Int) * 2166102930797 * 2166102930797 := rfl
  have hBridge6 : (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogY) = N3.frac (1083747781974665810025) (4692001906807352971055209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P04LogY ^ 2) = (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogY) := pow_two q11EdgeS004G037082P04LogY
  have hBridge8 : (q11EdgeS004G037082P04LogY ^ 2) = N3.frac (1083747781974665810025) (4692001906807352971055209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G037082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G037082P04LogH5_exact : hsum (q11EdgeS004G037082P04LogY ^ 2) 5 1 = q11EdgeS004G037082P04LogH5 := by
  have hBridge1 : q11EdgeS004G037082P04LogY = N3.frac (-32920324755) (2166102930797) := rfl
  have hInt2 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-32920324755 : Int) * (-32920324755 : Int) * (4692001906807352971055209 : Int) = (1083747781974665810025 : Int) * 2166102930797 * 2166102930797 := rfl
  have hBridge6 : (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogY) = N3.frac (1083747781974665810025) (4692001906807352971055209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P04LogY ^ 2) = (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogY) := pow_two q11EdgeS004G037082P04LogY
  have hBridge8 : (q11EdgeS004G037082P04LogY ^ 2) = N3.frac (1083747781974665810025) (4692001906807352971055209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1083747781974665810025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4692001906807352971055209 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G037082P04LogY ^ 2) * q11EdgeS004G037082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082P04LogY ^ 2) * q11EdgeS004G037082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082P04LogY ^ 2) * q11EdgeS004G037082P04LogH6)) = q11EdgeS004G037082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P04LogY ^ 2) 5 0 q11EdgeS004G037082P04LogH6 q11EdgeS004G037082P04LogH5 q11EdgeS004G037082P04LogH6_exact hBridge32
theorem q11EdgeS004G037082P04LogH4_exact : hsum (q11EdgeS004G037082P04LogY ^ 2) 4 2 = q11EdgeS004G037082P04LogH4 := by
  have hBridge1 : q11EdgeS004G037082P04LogY = N3.frac (-32920324755) (2166102930797) := rfl
  have hInt2 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-32920324755 : Int) * (-32920324755 : Int) * (4692001906807352971055209 : Int) = (1083747781974665810025 : Int) * 2166102930797 * 2166102930797 := rfl
  have hBridge6 : (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogY) = N3.frac (1083747781974665810025) (4692001906807352971055209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P04LogY ^ 2) = (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogY) := pow_two q11EdgeS004G037082P04LogY
  have hBridge8 : (q11EdgeS004G037082P04LogY ^ 2) = N3.frac (1083747781974665810025) (4692001906807352971055209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P04LogH4 = N3.frac (51621774704918654673897524) (464508188773927944134465691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51612020974880882681607299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1083747781974665810025 : Int) * (1 : Int) * (51612020974880882681607299 : Int) = (1083747781974665810025 : Int) * 4692001906807352971055209 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G037082P04LogY ^ 2) * q11EdgeS004G037082P04LogH5) = N3.frac (1083747781974665810025) (51612020974880882681607299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51612020974880882681607299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (464508188773927944134465691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51612020974880882681607299 + (1083747781974665810025 : Int) * 9) * (464508188773927944134465691 : Int) = (51621774704918654673897524 : Int) * 9 * 51612020974880882681607299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082P04LogY ^ 2) * q11EdgeS004G037082P04LogH5)) = N3.frac (51621774704918654673897524) (464508188773927944134465691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (464508188773927944134465691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (464508188773927944134465691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51621774704918654673897524 : Int) * 464508188773927944134465691 = (51621774704918654673897524 : Int) * 464508188773927944134465691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082P04LogY ^ 2) * q11EdgeS004G037082P04LogH5)) = q11EdgeS004G037082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P04LogY ^ 2) 4 1 q11EdgeS004G037082P04LogH5 q11EdgeS004G037082P04LogH4 q11EdgeS004G037082P04LogH5_exact hBridge32
theorem q11EdgeS004G037082P04LogH3_exact : hsum (q11EdgeS004G037082P04LogY ^ 2) 3 3 = q11EdgeS004G037082P04LogH3 := by
  have hBridge1 : q11EdgeS004G037082P04LogY = N3.frac (-32920324755) (2166102930797) := rfl
  have hInt2 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-32920324755 : Int) * (-32920324755 : Int) * (4692001906807352971055209 : Int) = (1083747781974665810025 : Int) * 2166102930797 * 2166102930797 := rfl
  have hBridge6 : (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogY) = N3.frac (1083747781974665810025) (4692001906807352971055209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P04LogY ^ 2) = (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogY) := pow_two q11EdgeS004G037082P04LogY
  have hBridge8 : (q11EdgeS004G037082P04LogY ^ 2) = N3.frac (1083747781974665810025) (4692001906807352971055209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P04LogH3 = N3.frac (242207213593529571530689047034185640642145643386791) (1695145905798255386989083781851285347884329304593437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P04LogH4 = N3.frac (51621774704918654673897524) (464508188773927944134465691) := rfl
  have hInt19 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (464508188773927944134465691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (242163700828322198141297683121612192554904186370491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1083747781974665810025 : Int) * (51621774704918654673897524 : Int) * (242163700828322198141297683121612192554904186370491 : Int) = (6216109315339055627337701796206869605922430900 : Int) * 4692001906807352971055209 * 464508188773927944134465691 := rfl
  have hBridge23 : ((q11EdgeS004G037082P04LogY ^ 2) * q11EdgeS004G037082P04LogH4) = N3.frac (6216109315339055627337701796206869605922430900) (242163700828322198141297683121612192554904186370491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (242163700828322198141297683121612192554904186370491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1695145905798255386989083781851285347884329304593437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 242163700828322198141297683121612192554904186370491 + (6216109315339055627337701796206869605922430900 : Int) * 7) * (1695145905798255386989083781851285347884329304593437 : Int) = (242207213593529571530689047034185640642145643386791 : Int) * 7 * 242163700828322198141297683121612192554904186370491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082P04LogY ^ 2) * q11EdgeS004G037082P04LogH4)) = N3.frac (242207213593529571530689047034185640642145643386791) (1695145905798255386989083781851285347884329304593437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1695145905798255386989083781851285347884329304593437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1695145905798255386989083781851285347884329304593437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (242207213593529571530689047034185640642145643386791 : Int) * 1695145905798255386989083781851285347884329304593437 = (242207213593529571530689047034185640642145643386791 : Int) * 1695145905798255386989083781851285347884329304593437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082P04LogY ^ 2) * q11EdgeS004G037082P04LogH4)) = q11EdgeS004G037082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P04LogY ^ 2) 3 2 q11EdgeS004G037082P04LogH4 q11EdgeS004G037082P04LogH3 q11EdgeS004G037082P04LogH4_exact hBridge32
theorem q11EdgeS004G037082P04LogH2_exact : hsum (q11EdgeS004G037082P04LogY ^ 2) 2 4 = q11EdgeS004G037082P04LogH2 := by
  have hBridge1 : q11EdgeS004G037082P04LogY = N3.frac (-32920324755) (2166102930797) := rfl
  have hInt2 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-32920324755 : Int) * (-32920324755 : Int) * (4692001906807352971055209 : Int) = (1083747781974665810025 : Int) * 2166102930797 * 2166102930797 := rfl
  have hBridge6 : (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogY) = N3.frac (1083747781974665810025) (4692001906807352971055209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P04LogY ^ 2) = (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogY) := pow_two q11EdgeS004G037082P04LogY
  have hBridge8 : (q11EdgeS004G037082P04LogY ^ 2) = N3.frac (1083747781974665810025) (4692001906807352971055209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P04LogH2 = N3.frac (7954940279974643069641520132850821746020787390116480162846275157800627962208) (39768139111610459053229218146277632391644887984897352001340716228143130316665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P04LogH3 = N3.frac (242207213593529571530689047034185640642145643386791) (1695145905798255386989083781851285347884329304593437) := rfl
  have hInt19 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1695145905798255386989083781851285347884329304593437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7953627822322091810645843629255526478328977596979470400268143245628626063333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1083747781974665810025 : Int) * (242207213593529571530689047034185640642145643386791 : Int) * (7953627822322091810645843629255526478328977596979470400268143245628626063333 : Int) = (262491530510251799135300719059053538361958627401952515626382434400379775 : Int) * 4692001906807352971055209 * 1695145905798255386989083781851285347884329304593437 := rfl
  have hBridge23 : ((q11EdgeS004G037082P04LogY ^ 2) * q11EdgeS004G037082P04LogH3) = N3.frac (262491530510251799135300719059053538361958627401952515626382434400379775) (7953627822322091810645843629255526478328977596979470400268143245628626063333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7953627822322091810645843629255526478328977596979470400268143245628626063333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39768139111610459053229218146277632391644887984897352001340716228143130316665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7953627822322091810645843629255526478328977596979470400268143245628626063333 + (262491530510251799135300719059053538361958627401952515626382434400379775 : Int) * 5) * (39768139111610459053229218146277632391644887984897352001340716228143130316665 : Int) = (7954940279974643069641520132850821746020787390116480162846275157800627962208 : Int) * 5 * 7953627822322091810645843629255526478328977596979470400268143245628626063333 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082P04LogY ^ 2) * q11EdgeS004G037082P04LogH3)) = N3.frac (7954940279974643069641520132850821746020787390116480162846275157800627962208) (39768139111610459053229218146277632391644887984897352001340716228143130316665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39768139111610459053229218146277632391644887984897352001340716228143130316665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39768139111610459053229218146277632391644887984897352001340716228143130316665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7954940279974643069641520132850821746020787390116480162846275157800627962208 : Int) * 39768139111610459053229218146277632391644887984897352001340716228143130316665 = (7954940279974643069641520132850821746020787390116480162846275157800627962208 : Int) * 39768139111610459053229218146277632391644887984897352001340716228143130316665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082P04LogY ^ 2) * q11EdgeS004G037082P04LogH3)) = q11EdgeS004G037082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P04LogY ^ 2) 2 3 q11EdgeS004G037082P04LogH3 q11EdgeS004G037082P04LogH2 q11EdgeS004G037082P04LogH3_exact hBridge32
theorem q11EdgeS004G037082P04LogH1_exact : hsum (q11EdgeS004G037082P04LogY ^ 2) 1 5 = q11EdgeS004G037082P04LogH1 := by
  have hBridge1 : q11EdgeS004G037082P04LogY = N3.frac (-32920324755) (2166102930797) := rfl
  have hInt2 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-32920324755 : Int) * (-32920324755 : Int) * (4692001906807352971055209 : Int) = (1083747781974665810025 : Int) * 2166102930797 * 2166102930797 := rfl
  have hBridge6 : (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogY) = N3.frac (1083747781974665810025) (4692001906807352971055209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P04LogY ^ 2) = (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogY) := pow_two q11EdgeS004G037082P04LogY
  have hBridge8 : (q11EdgeS004G037082P04LogY ^ 2) = N3.frac (1083747781974665810025) (4692001906807352971055209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P04LogH1 = N3.frac (37323609597701767242361205987157185031794609160856700751946646409883266443108379401392254803918072717) (111955310725113807523429206540441477741023546344303831501753774792155671653979911944077527586020654791) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P04LogH2 = N3.frac (7954940279974643069641520132850821746020787390116480162846275157800627962208) (39768139111610459053229218146277632391644887984897352001340716228143130316665) := rfl
  have hInt19 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39768139111610459053229218146277632391644887984897352001340716228143130316665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37318436908371269174476402180147159247007848781434610500584591597385223884659970648025842528673551597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1083747781974665810025 : Int) * (7954940279974643069641520132850821746020787390116480162846275157800627962208 : Int) * (37318436908371269174476402180147159247007848781434610500584591597385223884659970648025842528673551597 : Int) = (1724229776832689294934602336675261595586793140696750454018270832680852816136251122137425081507040 : Int) * 4692001906807352971055209 * 39768139111610459053229218146277632391644887984897352001340716228143130316665 := rfl
  have hBridge23 : ((q11EdgeS004G037082P04LogY ^ 2) * q11EdgeS004G037082P04LogH2) = N3.frac (1724229776832689294934602336675261595586793140696750454018270832680852816136251122137425081507040) (37318436908371269174476402180147159247007848781434610500584591597385223884659970648025842528673551597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37318436908371269174476402180147159247007848781434610500584591597385223884659970648025842528673551597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (111955310725113807523429206540441477741023546344303831501753774792155671653979911944077527586020654791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37318436908371269174476402180147159247007848781434610500584591597385223884659970648025842528673551597 + (1724229776832689294934602336675261595586793140696750454018270832680852816136251122137425081507040 : Int) * 3) * (111955310725113807523429206540441477741023546344303831501753774792155671653979911944077527586020654791 : Int) = (37323609597701767242361205987157185031794609160856700751946646409883266443108379401392254803918072717 : Int) * 3 * 37318436908371269174476402180147159247007848781434610500584591597385223884659970648025842528673551597 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082P04LogY ^ 2) * q11EdgeS004G037082P04LogH2)) = N3.frac (37323609597701767242361205987157185031794609160856700751946646409883266443108379401392254803918072717) (111955310725113807523429206540441477741023546344303831501753774792155671653979911944077527586020654791) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (111955310725113807523429206540441477741023546344303831501753774792155671653979911944077527586020654791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (111955310725113807523429206540441477741023546344303831501753774792155671653979911944077527586020654791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37323609597701767242361205987157185031794609160856700751946646409883266443108379401392254803918072717 : Int) * 111955310725113807523429206540441477741023546344303831501753774792155671653979911944077527586020654791 = (37323609597701767242361205987157185031794609160856700751946646409883266443108379401392254803918072717 : Int) * 111955310725113807523429206540441477741023546344303831501753774792155671653979911944077527586020654791 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082P04LogY ^ 2) * q11EdgeS004G037082P04LogH2)) = q11EdgeS004G037082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P04LogY ^ 2) 1 4 q11EdgeS004G037082P04LogH2 q11EdgeS004G037082P04LogH1 q11EdgeS004G037082P04LogH2_exact hBridge32
theorem q11EdgeS004G037082P04LogH0_exact : hsum (q11EdgeS004G037082P04LogY ^ 2) 0 6 = q11EdgeS004G037082P04LogH0 := by
  have hBridge1 : q11EdgeS004G037082P04LogY = N3.frac (-32920324755) (2166102930797) := rfl
  have hInt2 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-32920324755 : Int) * (-32920324755 : Int) * (4692001906807352971055209 : Int) = (1083747781974665810025 : Int) * 2166102930797 * 2166102930797 := rfl
  have hBridge6 : (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogY) = N3.frac (1083747781974665810025) (4692001906807352971055209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P04LogY ^ 2) = (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogY) := pow_two q11EdgeS004G037082P04LogY
  have hBridge8 : (q11EdgeS004G037082P04LogY ^ 2) = N3.frac (1083747781974665810025) (4692001906807352971055209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P04LogH0 = N3.frac (175111660259520159115102334204780441786533879289237241845193902606158194994223818028379147765910967250740969658747100016314748) (175098177133147893235392238103601536616832705202696623971988536642412045757158677494721737734696815314722947193125282797118773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P04LogH1 = N3.frac (37323609597701767242361205987157185031794609160856700751946646409883266443108379401392254803918072717) (111955310725113807523429206540441477741023546344303831501753774792155671653979911944077527586020654791) := rfl
  have hInt19 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (111955310725113807523429206540441477741023546344303831501753774792155671653979911944077527586020654791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175098177133147893235392238103601536616832705202696623971988536642412045757158677494721737734696815314722947193125282797118773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1083747781974665810025 : Int) * (37323609597701767242361205987157185031794609160856700751946646409883266443108379401392254803918072717 : Int) * (175098177133147893235392238103601536616832705202696623971988536642412045757158677494721737734696815314722947193125282797118773 : Int) = (13483126372265879710096101178905169701174086540617873205365963746149237065140533657410031214151936018022465621817219195975 : Int) * 4692001906807352971055209 * 111955310725113807523429206540441477741023546344303831501753774792155671653979911944077527586020654791 := rfl
  have hBridge23 : ((q11EdgeS004G037082P04LogY ^ 2) * q11EdgeS004G037082P04LogH1) = N3.frac (13483126372265879710096101178905169701174086540617873205365963746149237065140533657410031214151936018022465621817219195975) (175098177133147893235392238103601536616832705202696623971988536642412045757158677494721737734696815314722947193125282797118773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175098177133147893235392238103601536616832705202696623971988536642412045757158677494721737734696815314722947193125282797118773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (175098177133147893235392238103601536616832705202696623971988536642412045757158677494721737734696815314722947193125282797118773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 175098177133147893235392238103601536616832705202696623971988536642412045757158677494721737734696815314722947193125282797118773 + (13483126372265879710096101178905169701174086540617873205365963746149237065140533657410031214151936018022465621817219195975 : Int) * 1) * (175098177133147893235392238103601536616832705202696623971988536642412045757158677494721737734696815314722947193125282797118773 : Int) = (175111660259520159115102334204780441786533879289237241845193902606158194994223818028379147765910967250740969658747100016314748 : Int) * 1 * 175098177133147893235392238103601536616832705202696623971988536642412045757158677494721737734696815314722947193125282797118773 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082P04LogY ^ 2) * q11EdgeS004G037082P04LogH1)) = N3.frac (175111660259520159115102334204780441786533879289237241845193902606158194994223818028379147765910967250740969658747100016314748) (175098177133147893235392238103601536616832705202696623971988536642412045757158677494721737734696815314722947193125282797118773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (175098177133147893235392238103601536616832705202696623971988536642412045757158677494721737734696815314722947193125282797118773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (175098177133147893235392238103601536616832705202696623971988536642412045757158677494721737734696815314722947193125282797118773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (175111660259520159115102334204780441786533879289237241845193902606158194994223818028379147765910967250740969658747100016314748 : Int) * 175098177133147893235392238103601536616832705202696623971988536642412045757158677494721737734696815314722947193125282797118773 = (175111660259520159115102334204780441786533879289237241845193902606158194994223818028379147765910967250740969658747100016314748 : Int) * 175098177133147893235392238103601536616832705202696623971988536642412045757158677494721737734696815314722947193125282797118773 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082P04LogY ^ 2) * q11EdgeS004G037082P04LogH1)) = q11EdgeS004G037082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P04LogY ^ 2) 0 5 q11EdgeS004G037082P04LogH1 q11EdgeS004G037082P04LogH0 q11EdgeS004G037082P04LogH1_exact hBridge32
theorem q11EdgeS004G037082P04LogP0_exact : (q11EdgeS004G037082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G037082P04LogP0 := by
  have hBridge1 : q11EdgeS004G037082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G037082P04LogP1_exact : (q11EdgeS004G037082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G037082P04LogP1 := by
  have hBridge1 : q11EdgeS004G037082P04LogP1 = N3.frac (1083747781974665810025) (4692001906807352971055209) := rfl
  have hBridge2 : q11EdgeS004G037082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082P04LogY = N3.frac (-32920324755) (2166102930797) := rfl
  have hInt4 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-32920324755 : Int) * (-32920324755 : Int) * (4692001906807352971055209 : Int) = (1083747781974665810025 : Int) * 2166102930797 * 2166102930797 := rfl
  have hBridge8 : (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogY) = N3.frac (1083747781974665810025) (4692001906807352971055209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P04LogY ^ 2) = (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogY) := pow_two q11EdgeS004G037082P04LogY
  have hBridge10 : (q11EdgeS004G037082P04LogY ^ 2) = N3.frac (1083747781974665810025) (4692001906807352971055209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1083747781974665810025 : Int) * (4692001906807352971055209 : Int) = (1083747781974665810025 : Int) * 1 * 4692001906807352971055209 := rfl
  have hBridge15 : (q11EdgeS004G037082P04LogP0 * (q11EdgeS004G037082P04LogY ^ 2)) = N3.frac (1083747781974665810025) (4692001906807352971055209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1083747781974665810025 : Int) * 4692001906807352971055209 = (1083747781974665810025 : Int) * 4692001906807352971055209 := rfl
  have hBridge19 : (q11EdgeS004G037082P04LogP0 * (q11EdgeS004G037082P04LogY ^ 2)) = q11EdgeS004G037082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P04LogY ^ 2) 0 q11EdgeS004G037082P04LogP0 q11EdgeS004G037082P04LogP1 q11EdgeS004G037082P04LogP0_exact hBridge19
theorem q11EdgeS004G037082P04LogP2_exact : (q11EdgeS004G037082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G037082P04LogP2 := by
  have hBridge1 : q11EdgeS004G037082P04LogP2 = N3.frac (1174509254935007779612296050281689390500625) (22014881893483836194663425738328381141354926033681) := rfl
  have hBridge2 : q11EdgeS004G037082P04LogP1 = N3.frac (1083747781974665810025) (4692001906807352971055209) := rfl
  have hBridge3 : q11EdgeS004G037082P04LogY = N3.frac (-32920324755) (2166102930797) := rfl
  have hInt4 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-32920324755 : Int) * (-32920324755 : Int) * (4692001906807352971055209 : Int) = (1083747781974665810025 : Int) * 2166102930797 * 2166102930797 := rfl
  have hBridge8 : (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogY) = N3.frac (1083747781974665810025) (4692001906807352971055209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P04LogY ^ 2) = (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogY) := pow_two q11EdgeS004G037082P04LogY
  have hBridge10 : (q11EdgeS004G037082P04LogY ^ 2) = N3.frac (1083747781974665810025) (4692001906807352971055209) := hBridge9.trans hBridge8
  have hInt11 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22014881893483836194663425738328381141354926033681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1083747781974665810025 : Int) * (1083747781974665810025 : Int) * (22014881893483836194663425738328381141354926033681 : Int) = (1174509254935007779612296050281689390500625 : Int) * 4692001906807352971055209 * 4692001906807352971055209 := rfl
  have hBridge15 : (q11EdgeS004G037082P04LogP1 * (q11EdgeS004G037082P04LogY ^ 2)) = N3.frac (1174509254935007779612296050281689390500625) (22014881893483836194663425738328381141354926033681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22014881893483836194663425738328381141354926033681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22014881893483836194663425738328381141354926033681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1174509254935007779612296050281689390500625 : Int) * 22014881893483836194663425738328381141354926033681 = (1174509254935007779612296050281689390500625 : Int) * 22014881893483836194663425738328381141354926033681 := rfl
  have hBridge19 : (q11EdgeS004G037082P04LogP1 * (q11EdgeS004G037082P04LogY ^ 2)) = q11EdgeS004G037082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P04LogY ^ 2) 1 q11EdgeS004G037082P04LogP1 q11EdgeS004G037082P04LogP2 q11EdgeS004G037082P04LogP1_exact hBridge19
theorem q11EdgeS004G037082P04LogP3_exact : (q11EdgeS004G037082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G037082P04LogP3 := by
  have hBridge1 : q11EdgeS004G037082P04LogP3 = N3.frac (1272871799944531994715651471053340512184205742080865205893765625) (103293867822364828709686280899422421796480228532200914289196665527644494329) := rfl
  have hBridge2 : q11EdgeS004G037082P04LogP2 = N3.frac (1174509254935007779612296050281689390500625) (22014881893483836194663425738328381141354926033681) := rfl
  have hBridge3 : q11EdgeS004G037082P04LogY = N3.frac (-32920324755) (2166102930797) := rfl
  have hInt4 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-32920324755 : Int) * (-32920324755 : Int) * (4692001906807352971055209 : Int) = (1083747781974665810025 : Int) * 2166102930797 * 2166102930797 := rfl
  have hBridge8 : (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogY) = N3.frac (1083747781974665810025) (4692001906807352971055209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P04LogY ^ 2) = (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogY) := pow_two q11EdgeS004G037082P04LogY
  have hBridge10 : (q11EdgeS004G037082P04LogY ^ 2) = N3.frac (1083747781974665810025) (4692001906807352971055209) := hBridge9.trans hBridge8
  have hInt11 : (22014881893483836194663425738328381141354926033681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (103293867822364828709686280899422421796480228532200914289196665527644494329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1174509254935007779612296050281689390500625 : Int) * (1083747781974665810025 : Int) * (103293867822364828709686280899422421796480228532200914289196665527644494329 : Int) = (1272871799944531994715651471053340512184205742080865205893765625 : Int) * 22014881893483836194663425738328381141354926033681 * 4692001906807352971055209 := rfl
  have hBridge15 : (q11EdgeS004G037082P04LogP2 * (q11EdgeS004G037082P04LogY ^ 2)) = N3.frac (1272871799944531994715651471053340512184205742080865205893765625) (103293867822364828709686280899422421796480228532200914289196665527644494329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (103293867822364828709686280899422421796480228532200914289196665527644494329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (103293867822364828709686280899422421796480228532200914289196665527644494329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1272871799944531994715651471053340512184205742080865205893765625 : Int) * 103293867822364828709686280899422421796480228532200914289196665527644494329 = (1272871799944531994715651471053340512184205742080865205893765625 : Int) * 103293867822364828709686280899422421796480228532200914289196665527644494329 := rfl
  have hBridge19 : (q11EdgeS004G037082P04LogP2 * (q11EdgeS004G037082P04LogY ^ 2)) = q11EdgeS004G037082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P04LogY ^ 2) 2 q11EdgeS004G037082P04LogP2 q11EdgeS004G037082P04LogP3 q11EdgeS004G037082P04LogP2_exact hBridge19
theorem q11EdgeS004G037082P04LogP4_exact : (q11EdgeS004G037082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G037082P04LogP4 := by
  have hBridge1 : q11EdgeS004G037082P04LogP4 = N3.frac (1379471989927987096307508034422502973296823406517763261063979332783113601988125390625) (484655024784042456811381846495417652558543490667981954553046644121886024476103514909426526346409761) := rfl
  have hBridge2 : q11EdgeS004G037082P04LogP3 = N3.frac (1272871799944531994715651471053340512184205742080865205893765625) (103293867822364828709686280899422421796480228532200914289196665527644494329) := rfl
  have hBridge3 : q11EdgeS004G037082P04LogY = N3.frac (-32920324755) (2166102930797) := rfl
  have hInt4 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-32920324755 : Int) * (-32920324755 : Int) * (4692001906807352971055209 : Int) = (1083747781974665810025 : Int) * 2166102930797 * 2166102930797 := rfl
  have hBridge8 : (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogY) = N3.frac (1083747781974665810025) (4692001906807352971055209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P04LogY ^ 2) = (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogY) := pow_two q11EdgeS004G037082P04LogY
  have hBridge10 : (q11EdgeS004G037082P04LogY ^ 2) = N3.frac (1083747781974665810025) (4692001906807352971055209) := hBridge9.trans hBridge8
  have hInt11 : (103293867822364828709686280899422421796480228532200914289196665527644494329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (484655024784042456811381846495417652558543490667981954553046644121886024476103514909426526346409761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1272871799944531994715651471053340512184205742080865205893765625 : Int) * (1083747781974665810025 : Int) * (484655024784042456811381846495417652558543490667981954553046644121886024476103514909426526346409761 : Int) = (1379471989927987096307508034422502973296823406517763261063979332783113601988125390625 : Int) * 103293867822364828709686280899422421796480228532200914289196665527644494329 * 4692001906807352971055209 := rfl
  have hBridge15 : (q11EdgeS004G037082P04LogP3 * (q11EdgeS004G037082P04LogY ^ 2)) = N3.frac (1379471989927987096307508034422502973296823406517763261063979332783113601988125390625) (484655024784042456811381846495417652558543490667981954553046644121886024476103514909426526346409761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (484655024784042456811381846495417652558543490667981954553046644121886024476103514909426526346409761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (484655024784042456811381846495417652558543490667981954553046644121886024476103514909426526346409761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1379471989927987096307508034422502973296823406517763261063979332783113601988125390625 : Int) * 484655024784042456811381846495417652558543490667981954553046644121886024476103514909426526346409761 = (1379471989927987096307508034422502973296823406517763261063979332783113601988125390625 : Int) * 484655024784042456811381846495417652558543490667981954553046644121886024476103514909426526346409761 := rfl
  have hBridge19 : (q11EdgeS004G037082P04LogP3 * (q11EdgeS004G037082P04LogY ^ 2)) = q11EdgeS004G037082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P04LogY ^ 2) 3 q11EdgeS004G037082P04LogP3 q11EdgeS004G037082P04LogP4 q11EdgeS004G037082P04LogP3_exact hBridge19
theorem q11EdgeS004G037082P04LogP5_exact : (q11EdgeS004G037082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G037082P04LogP5 := by
  have hBridge1 : q11EdgeS004G037082P04LogP5 = N3.frac (1494999709380634549889855310585364218635939064718806201534426894329668880162460536962953637409785166015625) (2274002300430492119940158936410409566452372794840215895740110865485870724118943863567814775775283315775622690819808867495049) := rfl
  have hBridge2 : q11EdgeS004G037082P04LogP4 = N3.frac (1379471989927987096307508034422502973296823406517763261063979332783113601988125390625) (484655024784042456811381846495417652558543490667981954553046644121886024476103514909426526346409761) := rfl
  have hBridge3 : q11EdgeS004G037082P04LogY = N3.frac (-32920324755) (2166102930797) := rfl
  have hInt4 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-32920324755 : Int) * (-32920324755 : Int) * (4692001906807352971055209 : Int) = (1083747781974665810025 : Int) * 2166102930797 * 2166102930797 := rfl
  have hBridge8 : (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogY) = N3.frac (1083747781974665810025) (4692001906807352971055209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P04LogY ^ 2) = (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogY) := pow_two q11EdgeS004G037082P04LogY
  have hBridge10 : (q11EdgeS004G037082P04LogY ^ 2) = N3.frac (1083747781974665810025) (4692001906807352971055209) := hBridge9.trans hBridge8
  have hInt11 : (484655024784042456811381846495417652558543490667981954553046644121886024476103514909426526346409761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2274002300430492119940158936410409566452372794840215895740110865485870724118943863567814775775283315775622690819808867495049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1379471989927987096307508034422502973296823406517763261063979332783113601988125390625 : Int) * (1083747781974665810025 : Int) * (2274002300430492119940158936410409566452372794840215895740110865485870724118943863567814775775283315775622690819808867495049 : Int) = (1494999709380634549889855310585364218635939064718806201534426894329668880162460536962953637409785166015625 : Int) * 484655024784042456811381846495417652558543490667981954553046644121886024476103514909426526346409761 * 4692001906807352971055209 := rfl
  have hBridge15 : (q11EdgeS004G037082P04LogP4 * (q11EdgeS004G037082P04LogY ^ 2)) = N3.frac (1494999709380634549889855310585364218635939064718806201534426894329668880162460536962953637409785166015625) (2274002300430492119940158936410409566452372794840215895740110865485870724118943863567814775775283315775622690819808867495049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2274002300430492119940158936410409566452372794840215895740110865485870724118943863567814775775283315775622690819808867495049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2274002300430492119940158936410409566452372794840215895740110865485870724118943863567814775775283315775622690819808867495049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1494999709380634549889855310585364218635939064718806201534426894329668880162460536962953637409785166015625 : Int) * 2274002300430492119940158936410409566452372794840215895740110865485870724118943863567814775775283315775622690819808867495049 = (1494999709380634549889855310585364218635939064718806201534426894329668880162460536962953637409785166015625 : Int) * 2274002300430492119940158936410409566452372794840215895740110865485870724118943863567814775775283315775622690819808867495049 := rfl
  have hBridge19 : (q11EdgeS004G037082P04LogP4 * (q11EdgeS004G037082P04LogY ^ 2)) = q11EdgeS004G037082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P04LogY ^ 2) 4 q11EdgeS004G037082P04LogP4 q11EdgeS004G037082P04LogP5 q11EdgeS004G037082P04LogP4_exact hBridge19
theorem q11EdgeS004G037082P04LogP6_exact : (q11EdgeS004G037082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G037082P04LogP6 := by
  have hBridge1 : q11EdgeS004G037082P04LogP6 = N3.frac (1620202619094032680545680251874851383845229781306670358972670087106045718226793324907248736604826921778678606773973242431640625) (10669623129704176160716144120610817183008087285135267355932188284848553284142999646979151010634168636272810832977349674231514821525137965706113160241) := rfl
  have hBridge2 : q11EdgeS004G037082P04LogP5 = N3.frac (1494999709380634549889855310585364218635939064718806201534426894329668880162460536962953637409785166015625) (2274002300430492119940158936410409566452372794840215895740110865485870724118943863567814775775283315775622690819808867495049) := rfl
  have hBridge3 : q11EdgeS004G037082P04LogY = N3.frac (-32920324755) (2166102930797) := rfl
  have hInt4 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-32920324755 : Int) * (-32920324755 : Int) * (4692001906807352971055209 : Int) = (1083747781974665810025 : Int) * 2166102930797 * 2166102930797 := rfl
  have hBridge8 : (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogY) = N3.frac (1083747781974665810025) (4692001906807352971055209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P04LogY ^ 2) = (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogY) := pow_two q11EdgeS004G037082P04LogY
  have hBridge10 : (q11EdgeS004G037082P04LogY ^ 2) = N3.frac (1083747781974665810025) (4692001906807352971055209) := hBridge9.trans hBridge8
  have hInt11 : (2274002300430492119940158936410409566452372794840215895740110865485870724118943863567814775775283315775622690819808867495049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10669623129704176160716144120610817183008087285135267355932188284848553284142999646979151010634168636272810832977349674231514821525137965706113160241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1494999709380634549889855310585364218635939064718806201534426894329668880162460536962953637409785166015625 : Int) * (1083747781974665810025 : Int) * (10669623129704176160716144120610817183008087285135267355932188284848553284142999646979151010634168636272810832977349674231514821525137965706113160241 : Int) = (1620202619094032680545680251874851383845229781306670358972670087106045718226793324907248736604826921778678606773973242431640625 : Int) * 2274002300430492119940158936410409566452372794840215895740110865485870724118943863567814775775283315775622690819808867495049 * 4692001906807352971055209 := rfl
  have hBridge15 : (q11EdgeS004G037082P04LogP5 * (q11EdgeS004G037082P04LogY ^ 2)) = N3.frac (1620202619094032680545680251874851383845229781306670358972670087106045718226793324907248736604826921778678606773973242431640625) (10669623129704176160716144120610817183008087285135267355932188284848553284142999646979151010634168636272810832977349674231514821525137965706113160241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10669623129704176160716144120610817183008087285135267355932188284848553284142999646979151010634168636272810832977349674231514821525137965706113160241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10669623129704176160716144120610817183008087285135267355932188284848553284142999646979151010634168636272810832977349674231514821525137965706113160241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1620202619094032680545680251874851383845229781306670358972670087106045718226793324907248736604826921778678606773973242431640625 : Int) * 10669623129704176160716144120610817183008087285135267355932188284848553284142999646979151010634168636272810832977349674231514821525137965706113160241 = (1620202619094032680545680251874851383845229781306670358972670087106045718226793324907248736604826921778678606773973242431640625 : Int) * 10669623129704176160716144120610817183008087285135267355932188284848553284142999646979151010634168636272810832977349674231514821525137965706113160241 := rfl
  have hBridge19 : (q11EdgeS004G037082P04LogP5 * (q11EdgeS004G037082P04LogY ^ 2)) = q11EdgeS004G037082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P04LogY ^ 2) 5 q11EdgeS004G037082P04LogP5 q11EdgeS004G037082P04LogP6 q11EdgeS004G037082P04LogP5_exact hBridge19
def q11EdgeS004G037082P04LogPositive : QI := ⟨((45543760317 : Rat) / 68719476736), ((364350082537 : Rat) / 549755813888)⟩
theorem q11EdgeS004G037082P04LogPositive_exact : logPos q11EdgeS004G037082P04LogArgument q11EdgeS004G037082P04LogK = q11EdgeS004G037082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G037082P04LogArgument q11EdgeS004G037082P04LogK q11EdgeS004G037082P04LogDown q11EdgeS004G037082P04LogUp q11EdgeS004G037082P04LogY q11EdgeS004G037082P04LogH0 q11EdgeS004G037082P04LogP6 q11EdgeS004G037082P04LogPositive
    q11EdgeS004G037082P04LogDown_exact q11EdgeS004G037082P04LogUp_exact q11EdgeS004G037082P04LogY_exact q11EdgeS004G037082P04LogH0_exact q11EdgeS004G037082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P04LogDown = N3.frac (1066591303021) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G037082P04LogUp = N3.frac (533295651511) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G037082P04LogY = N3.frac (-32920324755) (2166102930797) := rfl
  have hBridge7 : q11EdgeS004G037082P04LogH0 = N3.frac (175111660259520159115102334204780441786533879289237241845193902606158194994223818028379147765910967250740969658747100016314748) (175098177133147893235392238103601536616832705202696623971988536642412045757158677494721737734696815314722947193125282797118773) := rfl
  have hBridge8 : q11EdgeS004G037082P04LogP6 = N3.frac (1620202619094032680545680251874851383845229781306670358972670087106045718226793324907248736604826921778678606773973242431640625) (10669623129704176160716144120610817183008087285135267355932188284848553284142999646979151010634168636272810832977349674231514821525137965706113160241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1066591303021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1066591303020 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G037082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2166102930797 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2166102930796 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-32920324755 : Int) * 1 < (0 : Int) * 2166102930797 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32920324754 rfl
  have hBridge16 : q11EdgeS004G037082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G037082P04LogY) = N3.frac (32920324755) (2166102930797) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-32920324755) (2166102930797))
  have hInt18 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (175098177133147893235392238103601536616832705202696623971988536642412045757158677494721737734696815314722947193125282797118773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (379280674665323898835629177564076545786794034743003067133381816453215958285877880264697281605111559289443609859098139836838420142608552081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-32920324755 : Int) * (175111660259520159115102334204780441786533879289237241845193902606158194994223818028379147765910967250740969658747100016314748 : Int) * (379280674665323898835629177564076545786794034743003067133381816453215958285877880264697281605111559289443609859098139836838420142608552081 : Int) = (-5764732724130631218538442267079916817085067692011658577784258709740568642114463438650265350723921760310562235549556058951547302455986740 : Int) * 2166102930797 * 175098177133147893235392238103601536616832705202696623971988536642412045757158677494721737734696815314722947193125282797118773 := rfl
  have hBridge22 : (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogH0) = N3.frac (-5764732724130631218538442267079916817085067692011658577784258709740568642114463438650265350723921760310562235549556058951547302455986740) (379280674665323898835629177564076545786794034743003067133381816453215958285877880264697281605111559289443609859098139836838420142608552081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (379280674665323898835629177564076545786794034743003067133381816453215958285877880264697281605111559289443609859098139836838420142608552081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (379280674665323898835629177564076545786794034743003067133381816453215958285877880264697281605111559289443609859098139836838420142608552081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5764732724130631218538442267079916817085067692011658577784258709740568642114463438650265350723921760310562235549556058951547302455986740 : Int) * (379280674665323898835629177564076545786794034743003067133381816453215958285877880264697281605111559289443609859098139836838420142608552081 : Int) = (-11529465448261262437076884534159833634170135384023317155568517419481137284228926877300530701447843520621124471099112117903094604911973480 : Int) * 1 * 379280674665323898835629177564076545786794034743003067133381816453215958285877880264697281605111559289443609859098139836838420142608552081 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogH0)) = N3.frac (-11529465448261262437076884534159833634170135384023317155568517419481137284228926877300530701447843520621124471099112117903094604911973480) (379280674665323898835629177564076545786794034743003067133381816453215958285877880264697281605111559289443609859098139836838420142608552081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10669623129704176160716144120610817183008087285135267355932188284848553284142999646979151010634168636272810832977349674231514821525137965706113160241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23111501931751675649337619078048131353934985376884693632270874007800079938067571041772475371689517196620072227757407986870377443606545728925786193977361794842077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32920324755 : Int) * (1620202619094032680545680251874851383845229781306670358972670087106045718226793324907248736604826921778678606773973242431640625 : Int) * (23111501931751675649337619078048131353934985376884693632270874007800079938067571041772475371689517196620072227757407986870377443606545728925786193977361794842077 : Int) = (53337596389477119726146964504110305173546125058213216465112727437005163167903258998212858662594358365521081969770142022529955262451171875 : Int) * 2166102930797 * 10669623129704176160716144120610817183008087285135267355932188284848553284142999646979151010634168636272810832977349674231514821525137965706113160241 := rfl
  have hBridge32 : ((-q11EdgeS004G037082P04LogY) * q11EdgeS004G037082P04LogP6) = N3.frac (53337596389477119726146964504110305173546125058213216465112727437005163167903258998212858662594358365521081969770142022529955262451171875) (23111501931751675649337619078048131353934985376884693632270874007800079938067571041772475371689517196620072227757407986870377443606545728925786193977361794842077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2166102930797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-32920324755 : Int) * (-32920324755 : Int) * (4692001906807352971055209 : Int) = (1083747781974665810025 : Int) * 2166102930797 * 2166102930797 := rfl
  have hBridge37 : (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogY) = N3.frac (1083747781974665810025) (4692001906807352971055209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G037082P04LogY ^ 2) = (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogY) := pow_two q11EdgeS004G037082P04LogY
  have hBridge39 : (q11EdgeS004G037082P04LogY ^ 2) = N3.frac (1083747781974665810025) (4692001906807352971055209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4692001906807352971055209 - (1083747781974665810025 : Int) * 1) * (4692001906807352971055209 : Int) = (4690918159025378305245184 : Int) * 1 * 4692001906807352971055209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G037082P04LogY ^ 2)) = N3.frac (4690918159025378305245184) (4692001906807352971055209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (23111501931751675649337619078048131353934985376884693632270874007800079938067571041772475371689517196620072227757407986870377443606545728925786193977361794842077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4692001906807352971055209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (23106163690324215914285555597287591839538990595623691605152658116219098910431764699942958343815975730282092409068774692050321868223881565783283031345004388810752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4690918159025378305245184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (53337596389477119726146964504110305173546125058213216465112727437005163167903258998212858662594358365521081969770142022529955262451171875 : Int) * 4692001906807352971055209 * (23106163690324215914285555597287591839538990595623691605152658116219098910431764699942958343815975730282092409068774692050321868223881565783283031345004388810752 : Int) = (53337596389477119726146964504110305173546125058213216465112727437005163167903258998212858662594358365521081969770142022529955262451171875 : Int) * 23111501931751675649337619078048131353934985376884693632270874007800079938067571041772475371689517196620072227757407986870377443606545728925786193977361794842077 * (4690918159025378305245184 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G037082P04LogY) * q11EdgeS004G037082P04LogP6) / ((1 : Rat) - (q11EdgeS004G037082P04LogY ^ 2))) = N3.frac (53337596389477119726146964504110305173546125058213216465112727437005163167903258998212858662594358365521081969770142022529955262451171875) (23106163690324215914285555597287591839538990595623691605152658116219098910431764699942958343815975730282092409068774692050321868223881565783283031345004388810752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (23106163690324215914285555597287591839538990595623691605152658116219098910431764699942958343815975730282092409068774692050321868223881565783283031345004388810752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (11553081845162107957142777798643795919769495297811845802576329058109549455215882349971479171907987865141046204534387346025160934111940782891641515672502194405376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (53337596389477119726146964504110305173546125058213216465112727437005163167903258998212858662594358365521081969770142022529955262451171875 : Int) * (11553081845162107957142777798643795919769495297811845802576329058109549455215882349971479171907987865141046204534387346025160934111940782891641515672502194405376 : Int) = (53337596389477119726146964504110305173546125058213216465112727437005163167903258998212858662594358365521081969770142022529955262451171875 : Int) * 1 * 23106163690324215914285555597287591839538990595623691605152658116219098910431764699942958343815975730282092409068774692050321868223881565783283031345004388810752 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G037082P04LogY) * q11EdgeS004G037082P04LogP6) / ((1 : Rat) - (q11EdgeS004G037082P04LogY ^ 2)))) = N3.frac (53337596389477119726146964504110305173546125058213216465112727437005163167903258998212858662594358365521081969770142022529955262451171875) (11553081845162107957142777798643795919769495297811845802576329058109549455215882349971479171907987865141046204534387346025160934111940782891641515672502194405376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G037082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G037082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G037082P04LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G037082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((533295651511 : Int) * 1099511627776 - (1066591303021 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G037082P04LogUp - q11EdgeS004G037082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1066591303021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1066591303021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1066591303021 : Int) = (1 : Int) * 1099511627776 * (1066591303021 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G037082P04LogUp - q11EdgeS004G037082P04LogDown) / q11EdgeS004G037082P04LogDown) = N3.frac (1) (1066591303021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (379280674665323898835629177564076545786794034743003067133381816453215958285877880264697281605111559289443609859098139836838420142608552081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11553081845162107957142777798643795919769495297811845802576329058109549455215882349971479171907987865141046204534387346025160934111940782891641515672502194405376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (889587302077482312699993890495572285822251137931512126798377337474435308051622940947803896236915065615860557749147825643937391926619440282656396706782668969213952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-11529465448261262437076884534159833634170135384023317155568517419481137284228926877300530701447843520621124471099112117903094604911973480 : Int) * 11553081845162107957142777798643795919769495297811845802576329058109549455215882349971479171907987865141046204534387346025160934111940782891641515672502194405376 - (53337596389477119726146964504110305173546125058213216465112727437005163167903258998212858662594358365521081969770142022529955262451171875 : Int) * 379280674665323898835629177564076545786794034743003067133381816453215958285877880264697281605111559289443609859098139836838420142608552081) * (889587302077482312699993890495572285822251137931512126798377337474435308051622940947803896236915065615860557749147825643937391926619440282656396706782668969213952 : Int) = (-27041889417552214617908271512280134366457713817638861339448359389446487678418680690280809861448884758222554577337260002933676232989578498286577920924253093094535 : Int) * 379280674665323898835629177564076545786794034743003067133381816453215958285877880264697281605111559289443609859098139836838420142608552081 * 11553081845162107957142777798643795919769495297811845802576329058109549455215882349971479171907987865141046204534387346025160934111940782891641515672502194405376 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082P04LogY) * q11EdgeS004G037082P04LogP6) / ((1 : Rat) - (q11EdgeS004G037082P04LogY ^ 2))))) = N3.frac (-27041889417552214617908271512280134366457713817638861339448359389446487678418680690280809861448884758222554577337260002933676232989578498286577920924253093094535) (889587302077482312699993890495572285822251137931512126798377337474435308051622940947803896236915065615860557749147825643937391926619440282656396706782668969213952) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G037082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (889587302077482312699993890495572285822251137931512126798377337474435308051622940947803896236915065615860557749147825643937391926619440282656396706782668969213952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (424188281096211582517620988128458159361959046331173003577412289368837026620685072397138546102960140998773840784620201894730277980146141187027166703597387776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-27041889417552214617908271512280134366457713817638861339448359389446487678418680690280809861448884758222554577337260002933676232989578498286577920924253093094535 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 889587302077482312699993890495572285822251137931512126798377337474435308051622940947803896236915065615860557749147825643937391926619440282656396706782668969213952) * (424188281096211582517620988128458159361959046331173003577412289368837026620685072397138546102960140998773840784620201894730277980146141187027166703597387776000000000000000000000 : Int) = (281130333366099848291960125062512123939963570949845398988337623525463010785884076664596417945010651015254842116133499344285005271801349477454198176013389000159904500958896064717 : Int) * 889587302077482312699993890495572285822251137931512126798377337474435308051622940947803896236915065615860557749147825643937391926619440282656396706782668969213952 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082P04LogY) * q11EdgeS004G037082P04LogP6) / ((1 : Rat) - (q11EdgeS004G037082P04LogY ^ 2))))) + ((q11EdgeS004G037082P04LogK : Rat) * L2.lo)) = N3.frac (281130333366099848291960125062512123939963570949845398988337623525463010785884076664596417945010651015254842116133499344285005271801349477454198176013389000159904500958896064717) (424188281096211582517620988128458159361959046331173003577412289368837026620685072397138546102960140998773840784620201894730277980146141187027166703597387776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (379280674665323898835629177564076545786794034743003067133381816453215958285877880264697281605111559289443609859098139836838420142608552081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (11553081845162107957142777798643795919769495297811845802576329058109549455215882349971479171907987865141046204534387346025160934111940782891641515672502194405376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (889587302077482312699993890495572285822251137931512126798377337474435308051622940947803896236915065615860557749147825643937391926619440282656396706782668969213952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-11529465448261262437076884534159833634170135384023317155568517419481137284228926877300530701447843520621124471099112117903094604911973480 : Int) * 11553081845162107957142777798643795919769495297811845802576329058109549455215882349971479171907987865141046204534387346025160934111940782891641515672502194405376 + (53337596389477119726146964504110305173546125058213216465112727437005163167903258998212858662594358365521081969770142022529955262451171875 : Int) * 379280674665323898835629177564076545786794034743003067133381816453215958285877880264697281605111559289443609859098139836838420142608552081) * (889587302077482312699993890495572285822251137931512126798377337474435308051622940947803896236915065615860557749147825643937391926619440282656396706782668969213952 : Int) = (-27041889417552214617900057522436154890019887185105228352451633286187522843083053330255511066321027656336829797103220471745385986366233896415108307813835612625785 : Int) * 379280674665323898835629177564076545786794034743003067133381816453215958285877880264697281605111559289443609859098139836838420142608552081 * 11553081845162107957142777798643795919769495297811845802576329058109549455215882349971479171907987865141046204534387346025160934111940782891641515672502194405376 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P04LogY) * q11EdgeS004G037082P04LogP6) / ((1 : Rat) - (q11EdgeS004G037082P04LogY ^ 2))))) = N3.frac (-27041889417552214617900057522436154890019887185105228352451633286187522843083053330255511066321027656336829797103220471745385986366233896415108307813835612625785) (889587302077482312699993890495572285822251137931512126798377337474435308051622940947803896236915065615860557749147825643937391926619440282656396706782668969213952) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (889587302077482312699993890495572285822251137931512126798377337474435308051622940947803896236915065615860557749147825643937391926619440282656396706782668969213952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1066591303021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (889587302077482312699993890495572285822251137931512126798377337474435308051622940947803896236915065615860557749147825643937391926619440282656396706782668969213952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-27041889417552214617900057522436154890019887185105228352451633286187522843083053330255511066321027656336829797103220471745385986366233896415108307813835612625785 : Int) * 1066591303021 + (1 : Int) * 889587302077482312699993890495572285822251137931512126798377337474435308051622940947803896236915065615860557749147825643937391926619440282656396706782668969213952) * (889587302077482312699993890495572285822251137931512126798377337474435308051622940947803896236915065615860557749147825643937391926619440282656396706782668969213952 : Int) = (-27041889416718167593929557994374080113842691302304625744882181285846752348850663055765580460555048188645792851910401116926309030895562131654116877507118048222073 : Int) * 889587302077482312699993890495572285822251137931512126798377337474435308051622940947803896236915065615860557749147825643937391926619440282656396706782668969213952 * 1066591303021 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P04LogY) * q11EdgeS004G037082P04LogP6) / ((1 : Rat) - (q11EdgeS004G037082P04LogY ^ 2))))) + ((q11EdgeS004G037082P04LogUp - q11EdgeS004G037082P04LogDown) / q11EdgeS004G037082P04LogDown)) = N3.frac (-27041889416718167593929557994374080113842691302304625744882181285846752348850663055765580460555048188645792851910401116926309030895562131654116877507118048222073) (889587302077482312699993890495572285822251137931512126798377337474435308051622940947803896236915065615860557749147825643937391926619440282656396706782668969213952) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G037082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (889587302077482312699993890495572285822251137931512126798377337474435308051622940947803896236915065615860557749147825643937391926619440282656396706782668969213952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (424188281096211582517620988128458159361959046331173003577412289368837026620685072397138546102960140998773840784620201894730277980146141187027166703597387776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-27041889416718167593929557994374080113842691302304625744882181285846752348850663055765580460555048188645792851910401116926309030895562131654116877507118048222073 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 889587302077482312699993890495572285822251137931512126798377337474435308051622940947803896236915065615860557749147825643937391926619440282656396706782668969213952) * (424188281096211582517620988128458159361959046331173003577412289368837026620685072397138546102960140998773840784620201894730277980146141187027166703597387776000000000000000000000 : Int) = (281130333366497552905106096751728516726616620612354271917142225786782766080858592089319883248882501749261993539427458938831908767515138555344784282954495074090224476195208296243 : Int) * 889587302077482312699993890495572285822251137931512126798377337474435308051622940947803896236915065615860557749147825643937391926619440282656396706782668969213952 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P04LogY) * q11EdgeS004G037082P04LogP6) / ((1 : Rat) - (q11EdgeS004G037082P04LogY ^ 2))))) + ((q11EdgeS004G037082P04LogUp - q11EdgeS004G037082P04LogDown) / q11EdgeS004G037082P04LogDown)) + ((q11EdgeS004G037082P04LogK : Rat) * L2.hi)) = N3.frac (281130333366497552905106096751728516726616620612354271917142225786782766080858592089319883248882501749261993539427458938831908767515138555344784282954495074090224476195208296243) (424188281096211582517620988128458159361959046331173003577412289368837026620685072397138546102960140998773840784620201894730277980146141187027166703597387776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (424188281096211582517620988128458159361959046331173003577412289368837026620685072397138546102960140998773840784620201894730277980146141187027166703597387776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (728700165072 : Int) * 424188281096211582517620988128458159361959046331173003577412289368837026620685072397138546102960140998773840784620201894730277980146141187027166703597387776000000000000000000000 ≤ (281130333366099848291960125062512123939963570949845398988337623525463010785884076664596417945010651015254842116133499344285005271801349477454198176013389000159904500958896064717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152652237610967003228026081059565134376717410960902289072334782106375551208054999136340701797425733227637175841914058218103253998598047133492929336914762266024764984989310779392 rfl
  have hInt115 : (281130333366099848291960125062512123939963570949845398988337623525463010785884076664596417945010651015254842116133499344285005271801349477454198176013389000159904500958896064717 : Int) * 1099511627776 < ((728700165072 : Int)+1) * 424188281096211582517620988128458159361959046331173003577412289368837026620685072397138546102960140998773840784620201894730277980146141187027166703597387776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271536043485244579289594907068893024985241635370270714505077507262461475412630073260797844305534407771136664942706143676627023981548094053534237366682625509975235015010689220607 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082P04LogY) * q11EdgeS004G037082P04LogP6) / ((1 : Rat) - (q11EdgeS004G037082P04LogY ^ 2))))) + ((q11EdgeS004G037082P04LogK : Rat) * L2.lo))) = N3.frac (728700165072) 1099511627776 := root129_rdn_cert (728700165072 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (424188281096211582517620988128458159361959046331173003577412289368837026620685072397138546102960140998773840784620201894730277980146141187027166703597387776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((728700165074 : Int)-1) * 424188281096211582517620988128458159361959046331173003577412289368837026620685072397138546102960140998773840784620201894730277980146141187027166703597387776000000000000000000000 < (281130333366497552905106096751728516726616620612354271917142225786782766080858592089319883248882501749261993539427458938831908767515138555344784282954495074090224476195208296243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165744803088907121017933511686986296394456678622818075678857159140963011661887257662799231548369052879720052605932692076025844058660288815972114146324088462630436933520555245567 rfl
  have hInt119 : (281130333366497552905106096751728516726616620612354271917142225786782766080858592089319883248882501749261993539427458938831908767515138555344784282954495074090224476195208296243 : Int) * 1099511627776 ≤ (728700165074 : Int) * 424188281096211582517620988128458159361959046331173003577412289368837026620685072397138546102960140998773840784620201894730277980146141187027166703597387776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 258443478007304461499687476441471862967502367708354927898555130227874014958797814734339314554591088119053788178687509818704433921485852371055052557273299313369563066479444754432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P04LogY) * q11EdgeS004G037082P04LogP6) / ((1 : Rat) - (q11EdgeS004G037082P04LogY ^ 2))))) + ((q11EdgeS004G037082P04LogUp - q11EdgeS004G037082P04LogDown) / q11EdgeS004G037082P04LogDown)) + ((q11EdgeS004G037082P04LogK : Rat) * L2.hi))) = N3.frac (728700165074) 1099511627776 := root129_rup_cert (728700165074 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G037082P04LogPositive.lo = N3.frac (45543760317) (68719476736) := rfl
  have hBridge122 : q11EdgeS004G037082P04LogPositive.hi = N3.frac (364350082537) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (728700165072 : Int) * 68719476736 = (45543760317 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082P04LogY) * q11EdgeS004G037082P04LogP6) / ((1 : Rat) - (q11EdgeS004G037082P04LogY ^ 2))))) + ((q11EdgeS004G037082P04LogK : Rat) * L2.lo))) = q11EdgeS004G037082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (728700165074 : Int) * 549755813888 = (364350082537 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G037082P04LogY * q11EdgeS004G037082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P04LogY) * q11EdgeS004G037082P04LogP6) / ((1 : Rat) - (q11EdgeS004G037082P04LogY ^ 2))))) + ((q11EdgeS004G037082P04LogUp - q11EdgeS004G037082P04LogDown) / q11EdgeS004G037082P04LogDown)) + ((q11EdgeS004G037082P04LogK : Rat) * L2.hi))) = q11EdgeS004G037082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G037082P04LogValue : QI := ⟨((45543760317 : Rat) / 68719476736), ((364350082537 : Rat) / 549755813888)⟩
theorem q11EdgeS004G037082P04LogValue_exact : logI q11EdgeS004G037082P04LogArgument = q11EdgeS004G037082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G037082P04LogArgument q11EdgeS004G037082P04LogK q11EdgeS004G037082P04LogPositive q11EdgeS004G037082P04LogValue q11EdgeS004G037082P04LogK_exact q11EdgeS004G037082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P04LogArgument = N3.frac (93742879746186197118999425392775804602296841) (48318126169862809623498142125536946025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48318126169862809623498142125536946025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48318126169862809623498142125536946024999999 rfl
  have hInt7 : (0 : Int) * 48318126169862809623498142125536946025000000 < (93742879746186197118999425392775804602296841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93742879746186197118999425392775804602296840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G037082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082P04LogPositive.lo = N3.frac (45543760317) (68719476736) := rfl
  have hBridge10 : q11EdgeS004G037082P04LogPositive.hi = N3.frac (364350082537) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G037082P04LogValue.lo = N3.frac (45543760317) (68719476736) := rfl
  have hBridge12 : q11EdgeS004G037082P04LogValue.hi = N3.frac (364350082537) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (45543760317 : Int) * 68719476736 = (45543760317 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS004G037082P04LogPositive.lo = q11EdgeS004G037082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (364350082537 : Int) * 549755813888 = (364350082537 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G037082P04LogPositive.hi = q11EdgeS004G037082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G037082P04AtanMagnitude : Rat := ((6525598090602212787971 : Rat) / 7152583400850000000000)
def q11EdgeS004G037082P04AtanReduced : Rat := ((6525598090602212787971 : Rat) / 7152583400850000000000)
def q11EdgeS004G037082P04AtanRatio : Rat := ((4644642159858851151884 : Rat) / 48187127875206638363913)
def q11EdgeS004G037082P04AtanDown : Rat := ((105979299593 : Rat) / 1099511627776)
def q11EdgeS004G037082P04AtanUp : Rat := ((52989649797 : Rat) / 549755813888)
def q11EdgeS004G037082P04AtanIndex : Nat := 3
theorem q11EdgeS004G037082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G037082P04AtanArgument = q11EdgeS004G037082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G037082P04AtanArgument = N3.frac (6525598090602212787971) (7152583400850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt5 : (0 : Int) * 7152583400850000000000 ≤ (6525598090602212787971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6525598090602212787971 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G037082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G037082P04AtanMagnitude = N3.frac (6525598090602212787971) (7152583400850000000000) := rfl
  have hInt8 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6525598090602212787971 : Int) * 7152583400850000000000 = (6525598090602212787971 : Int) * 7152583400850000000000 := rfl
  have hBridge11 : q11EdgeS004G037082P04AtanArgument = q11EdgeS004G037082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G037082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G037082P04AtanMagnitude = q11EdgeS004G037082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G037082P04AtanMagnitude = N3.frac (6525598090602212787971) (7152583400850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (6525598090602212787971 : Int) * 1 ≤ (1 : Int) * 7152583400850000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 626985310247787212029 rfl
  have hBridge6 : q11EdgeS004G037082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G037082P04AtanReduced = N3.frac (6525598090602212787971) (7152583400850000000000) := rfl
  have hInt8 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6525598090602212787971 : Int) * 7152583400850000000000 = (6525598090602212787971 : Int) * 7152583400850000000000 := rfl
  have hBridge11 : q11EdgeS004G037082P04AtanMagnitude = q11EdgeS004G037082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G037082P04AtanIndex_exact : atIdx q11EdgeS004G037082P04AtanReduced = q11EdgeS004G037082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G037082P04AtanReduced = N3.frac (6525598090602212787971) (7152583400850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt12 : (1 : Int) * 7152583400850000000000 ≤ (6525598090602212787971 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45052201323967702303768 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt24 : (3 : Int) * 7152583400850000000000 ≤ (6525598090602212787971 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30747034522267702303768 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt36 : (5 : Int) * 7152583400850000000000 ≤ (6525598090602212787971 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16441867720567702303768 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082P04AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G037082P04AtanIndex]
theorem q11EdgeS004G037082P04AtanRatio_exact : (q11EdgeS004G037082P04AtanReduced - (q11EdgeS004G037082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G037082P04AtanReduced * ((q11EdgeS004G037082P04AtanIndex : Rat) / 4)) = q11EdgeS004G037082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G037082P04AtanReduced = N3.frac (6525598090602212787971) (7152583400850000000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G037082P04AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G037082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G037082P04AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G037082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6525598090602212787971 : Int) * 4 - (3 : Int) * 7152583400850000000000) * (7152583400850000000000 : Int) = (1161160539964712787971 : Int) * 7152583400850000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G037082P04AtanReduced - ((q11EdgeS004G037082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1161160539964712787971) (7152583400850000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9536777867800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6525598090602212787971 : Int) * (3 : Int) * (9536777867800000000000 : Int) = (6525598090602212787971 : Int) * 7152583400850000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G037082P04AtanReduced * ((q11EdgeS004G037082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (6525598090602212787971) (9536777867800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9536777867800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9536777867800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 9536777867800000000000 + (6525598090602212787971 : Int) * 1) * (9536777867800000000000 : Int) = (16062375958402212787971 : Int) * 1 * 9536777867800000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G037082P04AtanReduced * ((q11EdgeS004G037082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (16062375958402212787971) (9536777867800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7152583400850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9536777867800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48187127875206638363913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16062375958402212787971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1161160539964712787971 : Int) * 9536777867800000000000 * (48187127875206638363913 : Int) = (4644642159858851151884 : Int) * 7152583400850000000000 * (16062375958402212787971 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G037082P04AtanReduced - ((q11EdgeS004G037082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082P04AtanReduced * ((q11EdgeS004G037082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4644642159858851151884) (48187127875206638363913) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G037082P04AtanRatio = N3.frac (4644642159858851151884) (48187127875206638363913) := rfl
  have hInt35 : (48187127875206638363913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (48187127875206638363913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4644642159858851151884 : Int) * 48187127875206638363913 = (4644642159858851151884 : Int) * 48187127875206638363913 := rfl
  have hBridge38 : ((q11EdgeS004G037082P04AtanReduced - ((q11EdgeS004G037082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082P04AtanReduced * ((q11EdgeS004G037082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G037082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G037082P04AtanDown_exact : rdn q11EdgeS004G037082P04AtanRatio = q11EdgeS004G037082P04AtanDown := by
  have hBridge1 : q11EdgeS004G037082P04AtanRatio = N3.frac (4644642159858851151884) (48187127875206638363913) := rfl
  have hInt2 : 0 < (48187127875206638363913 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (105979299593 : Int) * 48187127875206638363913 ≤ (4644642159858851151884 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10715992457726262342575 rfl
  have hInt4 : (4644642159858851151884 : Int) * 1099511627776 < ((105979299593 : Int)+1) * 48187127875206638363913 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37471135417480376021337 rfl
  have hBridge5 : (rdn q11EdgeS004G037082P04AtanRatio) = N3.frac (105979299593) 1099511627776 := root129_rdn_cert (105979299593 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082P04AtanDown = N3.frac (105979299593) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105979299593 : Int) * 1099511627776 = (105979299593 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G037082P04AtanRatio) = q11EdgeS004G037082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G037082P04AtanUp_exact : rup q11EdgeS004G037082P04AtanRatio = q11EdgeS004G037082P04AtanUp := by
  have hBridge1 : q11EdgeS004G037082P04AtanRatio = N3.frac (4644642159858851151884) (48187127875206638363913) := rfl
  have hInt2 : 0 < (48187127875206638363913 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((105979299594 : Int)-1) * 48187127875206638363913 < (4644642159858851151884 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10715992457726262342574 rfl
  have hInt4 : (4644642159858851151884 : Int) * 1099511627776 ≤ (105979299594 : Int) * 48187127875206638363913 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37471135417480376021338 rfl
  have hBridge5 : (rup q11EdgeS004G037082P04AtanRatio) = N3.frac (105979299594) 1099511627776 := root129_rup_cert (105979299594 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082P04AtanUp = N3.frac (52989649797) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105979299594 : Int) * 549755813888 = (52989649797 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G037082P04AtanRatio) = q11EdgeS004G037082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G037082P04AtanH0 : Rat := ((8919940153013670059421344253686040391572194409678332897413746964626994908547761279678884359916247940620196140403580878774933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G037082P04AtanH1 : Rat := ((2453403367140786039839232561696950521154274649541599323803262581010833773906134507956717126025250043 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G037082P04AtanH2 : Rat := ((1216357849446971217486473935676704916125153841627145626126817107832528388213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G037082P04AtanH3 : Rat := ((143651089192680010298936331626169366895169913787039 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G037082P04AtanH4 : Rat := ((13197099508280915272077095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G037082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082P04AtanP1 : Rat := ((11231611942222849965649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G037082P04AtanP2 : Rat := ((126149106820682940034964858467905760479991201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G037082P04AtanP3 : Rat := ((1416857814667928486014022426707982408706155770698457602894672254449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G037082P04AtanP4 : Rat := ((15913597151656075063245339338719408443074173423023273185687489058787811624827073037422401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G037082P04AtanP5 : Rat := ((178735347812263902335793339163909680230500481956995892975575790767833524824654104374192248071867538154353103249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G037082P04AtanP6 : Rat := ((2007486066985577985650443240133878496382130804404856208795625444958933512257146207049816845955909518901510721097203185476856200293601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G037082P04AtanH6_exact : hsum (-q11EdgeS004G037082P04AtanDown ^ 2) 6 0 = q11EdgeS004G037082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G037082P04AtanDown = N3.frac (105979299593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105979299593 : Int) * (105979299593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11231611942222849965649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanDown) = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P04AtanDown ^ 2) = (q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanDown) := pow_two q11EdgeS004G037082P04AtanDown
  have hBridge8 : (q11EdgeS004G037082P04AtanDown ^ 2) = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P04AtanDown ^ 2)) = N3.frac (-11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G037082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G037082P04AtanH5_exact : hsum (-q11EdgeS004G037082P04AtanDown ^ 2) 5 1 = q11EdgeS004G037082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G037082P04AtanDown = N3.frac (105979299593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105979299593 : Int) * (105979299593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11231611942222849965649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanDown) = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P04AtanDown ^ 2) = (q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanDown) := pow_two q11EdgeS004G037082P04AtanDown
  have hBridge8 : (q11EdgeS004G037082P04AtanDown ^ 2) = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P04AtanDown ^ 2)) = N3.frac (-11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11231611942222849965649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P04AtanDown ^ 2)) * q11EdgeS004G037082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082P04AtanDown ^ 2)) * q11EdgeS004G037082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082P04AtanDown ^ 2)) * q11EdgeS004G037082P04AtanH6)) = q11EdgeS004G037082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P04AtanDown ^ 2) 5 0 q11EdgeS004G037082P04AtanH6 q11EdgeS004G037082P04AtanH5 q11EdgeS004G037082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f86b942f61c78d2d : q11EdgeS004G037082P04AtanH4 = N3.frac (13197099508280915272077095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G037082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P04AtanH4_exact : hsum (-q11EdgeS004G037082P04AtanDown ^ 2) 4 2 = q11EdgeS004G037082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G037082P04AtanDown = N3.frac (105979299593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105979299593 : Int) * (105979299593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11231611942222849965649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanDown) = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P04AtanDown ^ 2) = (q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanDown) := pow_two q11EdgeS004G037082P04AtanDown
  have hBridge8 : (q11EdgeS004G037082P04AtanDown ^ 2) = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P04AtanDown ^ 2)) = N3.frac (-11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P04AtanH4 = N3.frac (13197099508280915272077095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f86b942f61c78d2d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11231611942222849965649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11231611942222849965649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P04AtanDown ^ 2)) * q11EdgeS004G037082P04AtanH5) = N3.frac (-11231611942222849965649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11231611942222849965649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13197099508280915272077095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082P04AtanDown ^ 2)) * q11EdgeS004G037082P04AtanH5)) = N3.frac (13197099508280915272077095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13197099508280915272077095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13197099508280915272077095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082P04AtanDown ^ 2)) * q11EdgeS004G037082P04AtanH5)) = q11EdgeS004G037082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P04AtanDown ^ 2) 4 1 q11EdgeS004G037082P04AtanH5 q11EdgeS004G037082P04AtanH4 q11EdgeS004G037082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8ed8abea805c64a2 : q11EdgeS004G037082P04AtanH3 = N3.frac (143651089192680010298936331626169366895169913787039) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G037082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P04AtanH3_exact : hsum (-q11EdgeS004G037082P04AtanDown ^ 2) 3 3 = q11EdgeS004G037082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G037082P04AtanDown = N3.frac (105979299593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105979299593 : Int) * (105979299593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11231611942222849965649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanDown) = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P04AtanDown ^ 2) = (q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanDown) := pow_two q11EdgeS004G037082P04AtanDown
  have hBridge8 : (q11EdgeS004G037082P04AtanDown ^ 2) = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P04AtanDown ^ 2)) = N3.frac (-11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P04AtanH3 = N3.frac (143651089192680010298936331626169366895169913787039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8ed8abea805c64a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P04AtanH4 = N3.frac (13197099508280915272077095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f86b942f61c78d2d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11231611942222849965649 : Int) * (13197099508280915272077095 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-148224700439911229032638116106093150109629709655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P04AtanDown ^ 2)) * q11EdgeS004G037082P04AtanH4) = N3.frac (-148224700439911229032638116106093150109629709655) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-148224700439911229032638116106093150109629709655 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143651089192680010298936331626169366895169913787039 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082P04AtanDown ^ 2)) * q11EdgeS004G037082P04AtanH4)) = N3.frac (143651089192680010298936331626169366895169913787039) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143651089192680010298936331626169366895169913787039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143651089192680010298936331626169366895169913787039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082P04AtanDown ^ 2)) * q11EdgeS004G037082P04AtanH4)) = q11EdgeS004G037082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P04AtanDown ^ 2) 3 2 q11EdgeS004G037082P04AtanH4 q11EdgeS004G037082P04AtanH3 q11EdgeS004G037082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a2bfe7585e44518b : q11EdgeS004G037082P04AtanH2 = N3.frac (1216357849446971217486473935676704916125153841627145626126817107832528388213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G037082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P04AtanH2_exact : hsum (-q11EdgeS004G037082P04AtanDown ^ 2) 2 4 = q11EdgeS004G037082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G037082P04AtanDown = N3.frac (105979299593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105979299593 : Int) * (105979299593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11231611942222849965649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanDown) = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P04AtanDown ^ 2) = (q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanDown) := pow_two q11EdgeS004G037082P04AtanDown
  have hBridge8 : (q11EdgeS004G037082P04AtanDown ^ 2) = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P04AtanDown ^ 2)) = N3.frac (-11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P04AtanH2 = N3.frac (1216357849446971217486473935676704916125153841627145626126817107832528388213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a2bfe7585e44518b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P04AtanH3 = N3.frac (143651089192680010298936331626169366895169913787039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8ed8abea805c64a2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11231611942222849965649 : Int) * (143651089192680010298936331626169366895169913787039 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1613433288889824582950246467627523068658499781531662370291197932651423311 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P04AtanDown ^ 2)) * q11EdgeS004G037082P04AtanH3) = N3.frac (-1613433288889824582950246467627523068658499781531662370291197932651423311) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1613433288889824582950246467627523068658499781531662370291197932651423311 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216357849446971217486473935676704916125153841627145626126817107832528388213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082P04AtanDown ^ 2)) * q11EdgeS004G037082P04AtanH3)) = N3.frac (1216357849446971217486473935676704916125153841627145626126817107832528388213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216357849446971217486473935676704916125153841627145626126817107832528388213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216357849446971217486473935676704916125153841627145626126817107832528388213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082P04AtanDown ^ 2)) * q11EdgeS004G037082P04AtanH3)) = q11EdgeS004G037082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P04AtanDown ^ 2) 2 3 q11EdgeS004G037082P04AtanH3 q11EdgeS004G037082P04AtanH2 q11EdgeS004G037082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_055945a1670829de : q11EdgeS004G037082P04AtanH1 = N3.frac (2453403367140786039839232561696950521154274649541599323803262581010833773906134507956717126025250043) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G037082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P04AtanH1_exact : hsum (-q11EdgeS004G037082P04AtanDown ^ 2) 1 5 = q11EdgeS004G037082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G037082P04AtanDown = N3.frac (105979299593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105979299593 : Int) * (105979299593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11231611942222849965649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanDown) = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P04AtanDown ^ 2) = (q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanDown) := pow_two q11EdgeS004G037082P04AtanDown
  have hBridge8 : (q11EdgeS004G037082P04AtanDown ^ 2) = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P04AtanDown ^ 2)) = N3.frac (-11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P04AtanH1 = N3.frac (2453403367140786039839232561696950521154274649541599323803262581010833773906134507956717126025250043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_055945a1670829de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P04AtanH2 = N3.frac (1216357849446971217486473935676704916125153841627145626126817107832528388213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a2bfe7585e44518b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11231611942222849965649 : Int) * (1216357849446971217486473935676704916125153841627145626126817107832528388213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-13661659347865105327017508928882171211849073780334625485570476023830009370505327319804084386495237 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P04AtanDown ^ 2)) * q11EdgeS004G037082P04AtanH2) = N3.frac (-13661659347865105327017508928882171211849073780334625485570476023830009370505327319804084386495237) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-13661659347865105327017508928882171211849073780334625485570476023830009370505327319804084386495237 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2453403367140786039839232561696950521154274649541599323803262581010833773906134507956717126025250043 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082P04AtanDown ^ 2)) * q11EdgeS004G037082P04AtanH2)) = N3.frac (2453403367140786039839232561696950521154274649541599323803262581010833773906134507956717126025250043) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2453403367140786039839232561696950521154274649541599323803262581010833773906134507956717126025250043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2453403367140786039839232561696950521154274649541599323803262581010833773906134507956717126025250043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082P04AtanDown ^ 2)) * q11EdgeS004G037082P04AtanH2)) = q11EdgeS004G037082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P04AtanDown ^ 2) 1 4 q11EdgeS004G037082P04AtanH2 q11EdgeS004G037082P04AtanH1 q11EdgeS004G037082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_313a2b3e95094ed3 : q11EdgeS004G037082P04AtanH0 = N3.frac (8919940153013670059421344253686040391572194409678332897413746964626994908547761279678884359916247940620196140403580878774933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G037082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P04AtanH0_exact : hsum (-q11EdgeS004G037082P04AtanDown ^ 2) 0 6 = q11EdgeS004G037082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G037082P04AtanDown = N3.frac (105979299593) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105979299593 : Int) * (105979299593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11231611942222849965649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanDown) = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P04AtanDown ^ 2) = (q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanDown) := pow_two q11EdgeS004G037082P04AtanDown
  have hBridge8 : (q11EdgeS004G037082P04AtanDown ^ 2) = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P04AtanDown ^ 2)) = N3.frac (-11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P04AtanH0 = N3.frac (8919940153013670059421344253686040391572194409678332897413746964626994908547761279678884359916247940620196140403580878774933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_313a2b3e95094ed3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P04AtanH1 = N3.frac (2453403367140786039839232561696950521154274649541599323803262581010833773906134507956717126025250043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_055945a1670829de
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-11231611942222849965649 : Int) * (2453403367140786039839232561696950521154274649541599323803262581010833773906134507956717126025250043 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-27555674557468203736415677304395752980236162474926574544487705786349101740593459712836789199429645305208350481989185772907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P04AtanDown ^ 2)) * q11EdgeS004G037082P04AtanH1) = N3.frac (-27555674557468203736415677304395752980236162474926574544487705786349101740593459712836789199429645305208350481989185772907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-27555674557468203736415677304395752980236162474926574544487705786349101740593459712836789199429645305208350481989185772907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8919940153013670059421344253686040391572194409678332897413746964626994908547761279678884359916247940620196140403580878774933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082P04AtanDown ^ 2)) * q11EdgeS004G037082P04AtanH1)) = N3.frac (8919940153013670059421344253686040391572194409678332897413746964626994908547761279678884359916247940620196140403580878774933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8919940153013670059421344253686040391572194409678332897413746964626994908547761279678884359916247940620196140403580878774933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8919940153013670059421344253686040391572194409678332897413746964626994908547761279678884359916247940620196140403580878774933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082P04AtanDown ^ 2)) * q11EdgeS004G037082P04AtanH1)) = q11EdgeS004G037082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P04AtanDown ^ 2) 0 5 q11EdgeS004G037082P04AtanH1 q11EdgeS004G037082P04AtanH0 q11EdgeS004G037082P04AtanH1_exact hBridge33
theorem q11EdgeS004G037082P04AtanP0_exact : (q11EdgeS004G037082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G037082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G037082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3d65d1f01bcfc5bc : q11EdgeS004G037082P04AtanP1 = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G037082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P04AtanP1_exact : (q11EdgeS004G037082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G037082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G037082P04AtanP1 = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3d65d1f01bcfc5bc
  have hBridge2 : q11EdgeS004G037082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082P04AtanDown = N3.frac (105979299593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105979299593 : Int) * (105979299593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11231611942222849965649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanDown) = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P04AtanDown ^ 2) = (q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanDown) := pow_two q11EdgeS004G037082P04AtanDown
  have hBridge10 : (q11EdgeS004G037082P04AtanDown ^ 2) = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11231611942222849965649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11231611942222849965649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P04AtanP0 * (q11EdgeS004G037082P04AtanDown ^ 2)) = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11231611942222849965649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11231611942222849965649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P04AtanP0 * (q11EdgeS004G037082P04AtanDown ^ 2)) = q11EdgeS004G037082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P04AtanDown ^ 2) 0 q11EdgeS004G037082P04AtanP0 q11EdgeS004G037082P04AtanP1 q11EdgeS004G037082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dfeabf081d2a85e8 : q11EdgeS004G037082P04AtanP2 = N3.frac (126149106820682940034964858467905760479991201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G037082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P04AtanP2_exact : (q11EdgeS004G037082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G037082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G037082P04AtanP2 = N3.frac (126149106820682940034964858467905760479991201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dfeabf081d2a85e8
  have hBridge2 : q11EdgeS004G037082P04AtanP1 = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3d65d1f01bcfc5bc
  have hBridge3 : q11EdgeS004G037082P04AtanDown = N3.frac (105979299593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105979299593 : Int) * (105979299593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11231611942222849965649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanDown) = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P04AtanDown ^ 2) = (q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanDown) := pow_two q11EdgeS004G037082P04AtanDown
  have hBridge10 : (q11EdgeS004G037082P04AtanDown ^ 2) = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11231611942222849965649 : Int) * (11231611942222849965649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (126149106820682940034964858467905760479991201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P04AtanP1 * (q11EdgeS004G037082P04AtanDown ^ 2)) = N3.frac (126149106820682940034964858467905760479991201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (126149106820682940034964858467905760479991201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (126149106820682940034964858467905760479991201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P04AtanP1 * (q11EdgeS004G037082P04AtanDown ^ 2)) = q11EdgeS004G037082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P04AtanDown ^ 2) 1 q11EdgeS004G037082P04AtanP1 q11EdgeS004G037082P04AtanP2 q11EdgeS004G037082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_da2a417000209073 : q11EdgeS004G037082P04AtanP3 = N3.frac (1416857814667928486014022426707982408706155770698457602894672254449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G037082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P04AtanP3_exact : (q11EdgeS004G037082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G037082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G037082P04AtanP3 = N3.frac (1416857814667928486014022426707982408706155770698457602894672254449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da2a417000209073
  have hBridge2 : q11EdgeS004G037082P04AtanP2 = N3.frac (126149106820682940034964858467905760479991201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dfeabf081d2a85e8
  have hBridge3 : q11EdgeS004G037082P04AtanDown = N3.frac (105979299593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105979299593 : Int) * (105979299593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11231611942222849965649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanDown) = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P04AtanDown ^ 2) = (q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanDown) := pow_two q11EdgeS004G037082P04AtanDown
  have hBridge10 : (q11EdgeS004G037082P04AtanDown ^ 2) = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (126149106820682940034964858467905760479991201 : Int) * (11231611942222849965649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1416857814667928486014022426707982408706155770698457602894672254449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P04AtanP2 * (q11EdgeS004G037082P04AtanDown ^ 2)) = N3.frac (1416857814667928486014022426707982408706155770698457602894672254449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1416857814667928486014022426707982408706155770698457602894672254449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1416857814667928486014022426707982408706155770698457602894672254449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P04AtanP2 * (q11EdgeS004G037082P04AtanDown ^ 2)) = q11EdgeS004G037082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P04AtanDown ^ 2) 2 q11EdgeS004G037082P04AtanP2 q11EdgeS004G037082P04AtanP3 q11EdgeS004G037082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_06c7f96edbfb6ef9 : q11EdgeS004G037082P04AtanP4 = N3.frac (15913597151656075063245339338719408443074173423023273185687489058787811624827073037422401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G037082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P04AtanP4_exact : (q11EdgeS004G037082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G037082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G037082P04AtanP4 = N3.frac (15913597151656075063245339338719408443074173423023273185687489058787811624827073037422401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_06c7f96edbfb6ef9
  have hBridge2 : q11EdgeS004G037082P04AtanP3 = N3.frac (1416857814667928486014022426707982408706155770698457602894672254449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_da2a417000209073
  have hBridge3 : q11EdgeS004G037082P04AtanDown = N3.frac (105979299593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105979299593 : Int) * (105979299593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11231611942222849965649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanDown) = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P04AtanDown ^ 2) = (q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanDown) := pow_two q11EdgeS004G037082P04AtanDown
  have hBridge10 : (q11EdgeS004G037082P04AtanDown ^ 2) = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1416857814667928486014022426707982408706155770698457602894672254449 : Int) * (11231611942222849965649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (15913597151656075063245339338719408443074173423023273185687489058787811624827073037422401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P04AtanP3 * (q11EdgeS004G037082P04AtanDown ^ 2)) = N3.frac (15913597151656075063245339338719408443074173423023273185687489058787811624827073037422401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15913597151656075063245339338719408443074173423023273185687489058787811624827073037422401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (15913597151656075063245339338719408443074173423023273185687489058787811624827073037422401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P04AtanP3 * (q11EdgeS004G037082P04AtanDown ^ 2)) = q11EdgeS004G037082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P04AtanDown ^ 2) 3 q11EdgeS004G037082P04AtanP3 q11EdgeS004G037082P04AtanP4 q11EdgeS004G037082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_70e146ee1e25fb42 : q11EdgeS004G037082P04AtanP5 = N3.frac (178735347812263902335793339163909680230500481956995892975575790767833524824654104374192248071867538154353103249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G037082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P04AtanP5_exact : (q11EdgeS004G037082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G037082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G037082P04AtanP5 = N3.frac (178735347812263902335793339163909680230500481956995892975575790767833524824654104374192248071867538154353103249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_70e146ee1e25fb42
  have hBridge2 : q11EdgeS004G037082P04AtanP4 = N3.frac (15913597151656075063245339338719408443074173423023273185687489058787811624827073037422401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_06c7f96edbfb6ef9
  have hBridge3 : q11EdgeS004G037082P04AtanDown = N3.frac (105979299593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105979299593 : Int) * (105979299593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11231611942222849965649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanDown) = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P04AtanDown ^ 2) = (q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanDown) := pow_two q11EdgeS004G037082P04AtanDown
  have hBridge10 : (q11EdgeS004G037082P04AtanDown ^ 2) = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15913597151656075063245339338719408443074173423023273185687489058787811624827073037422401 : Int) * (11231611942222849965649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (178735347812263902335793339163909680230500481956995892975575790767833524824654104374192248071867538154353103249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P04AtanP4 * (q11EdgeS004G037082P04AtanDown ^ 2)) = N3.frac (178735347812263902335793339163909680230500481956995892975575790767833524824654104374192248071867538154353103249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (178735347812263902335793339163909680230500481956995892975575790767833524824654104374192248071867538154353103249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (178735347812263902335793339163909680230500481956995892975575790767833524824654104374192248071867538154353103249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P04AtanP4 * (q11EdgeS004G037082P04AtanDown ^ 2)) = q11EdgeS004G037082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P04AtanDown ^ 2) 4 q11EdgeS004G037082P04AtanP4 q11EdgeS004G037082P04AtanP5 q11EdgeS004G037082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cc2e234e98d4ebe1 : q11EdgeS004G037082P04AtanP6 = N3.frac (2007486066985577985650443240133878496382130804404856208795625444958933512257146207049816845955909518901510721097203185476856200293601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G037082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P04AtanP6_exact : (q11EdgeS004G037082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G037082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G037082P04AtanP6 = N3.frac (2007486066985577985650443240133878496382130804404856208795625444958933512257146207049816845955909518901510721097203185476856200293601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cc2e234e98d4ebe1
  have hBridge2 : q11EdgeS004G037082P04AtanP5 = N3.frac (178735347812263902335793339163909680230500481956995892975575790767833524824654104374192248071867538154353103249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_70e146ee1e25fb42
  have hBridge3 : q11EdgeS004G037082P04AtanDown = N3.frac (105979299593) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105979299593 : Int) * (105979299593 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11231611942222849965649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanDown) = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P04AtanDown ^ 2) = (q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanDown) := pow_two q11EdgeS004G037082P04AtanDown
  have hBridge10 : (q11EdgeS004G037082P04AtanDown ^ 2) = N3.frac (11231611942222849965649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (178735347812263902335793339163909680230500481956995892975575790767833524824654104374192248071867538154353103249 : Int) * (11231611942222849965649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2007486066985577985650443240133878496382130804404856208795625444958933512257146207049816845955909518901510721097203185476856200293601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P04AtanP5 * (q11EdgeS004G037082P04AtanDown ^ 2)) = N3.frac (2007486066985577985650443240133878496382130804404856208795625444958933512257146207049816845955909518901510721097203185476856200293601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2007486066985577985650443240133878496382130804404856208795625444958933512257146207049816845955909518901510721097203185476856200293601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2007486066985577985650443240133878496382130804404856208795625444958933512257146207049816845955909518901510721097203185476856200293601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P04AtanP5 * (q11EdgeS004G037082P04AtanDown ^ 2)) = q11EdgeS004G037082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P04AtanDown ^ 2) 5 q11EdgeS004G037082P04AtanP5 q11EdgeS004G037082P04AtanP6 q11EdgeS004G037082P04AtanP5_exact hBridge19
def q11EdgeS004G037082P04AtanSeries : QI := ⟨((14856824424150566479675740355855716701918976634106191457268347478933455245974028102892401306941340110696349419057860978633796894221611802650438187789686829851727 : Rat) / (45045 * 2 ^ 520)), ((14856824424292660014258264562120058739624307182706275256100114037261603112832975051919239115399897002615824258779786556193892886947068813345355286025041515273137 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G037082P04AtanShifted : QI := ⟨((10905273310478680401769751308205453709925317145117976651247367577095831355676895108220477100210326085542808428371104540025460407800663299261653798663245326895410796178613763359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10905273310492231497230369957837395857658148185438124592604762502678299909500560131288556495962911553868748101721316941203302752933373912352174483688467943427896633976940888801 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G037082P04AtanPositive : QI := ⟨((10905273310478680401769751308205453709925317145117976651247367577095831355676895108220477100210326085542808428371104540025460407800663299261653798663245326895410796178613763359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10905273310492231497230369957837395857658148185438124592604762502678299909500560131288556495962911553868748101721316941203302752933373912352174483688467943427896633976940888801 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G037082P04AtanValue : QI := ⟨((203297466475 : Rat) / 274877906944), ((406594932951 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_1d7f2cb561180ba3 : q11EdgeS004G037082P04AtanSeries.lo = N3.frac (14856824424150566479675740355855716701918976634106191457268347478933455245974028102892401306941340110696349419057860978633796894221611802650438187789686829851727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f82b50fedc3a9e9f : q11EdgeS004G037082P04AtanSeries.hi = N3.frac (14856824424292660014258264562120058739624307182706275256100114037261603112832975051919239115399897002615824258779786556193892886947068813345355286025041515273137) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P04AtanSeries_exact : atser q11EdgeS004G037082P04AtanRatio = q11EdgeS004G037082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G037082P04AtanRatio q11EdgeS004G037082P04AtanDown q11EdgeS004G037082P04AtanUp q11EdgeS004G037082P04AtanH0 q11EdgeS004G037082P04AtanP6 q11EdgeS004G037082P04AtanSeries
    q11EdgeS004G037082P04AtanDown_exact q11EdgeS004G037082P04AtanUp_exact q11EdgeS004G037082P04AtanH0_exact q11EdgeS004G037082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P04AtanDown = N3.frac (105979299593) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G037082P04AtanUp = N3.frac (52989649797) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G037082P04AtanH0 = N3.frac (8919940153013670059421344253686040391572194409678332897413746964626994908547761279678884359916247940620196140403580878774933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_313a2b3e95094ed3
  have hBridge7 : q11EdgeS004G037082P04AtanP6 = N3.frac (2007486066985577985650443240133878496382130804404856208795625444958933512257146207049816845955909518901510721097203185476856200293601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cc2e234e98d4ebe1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (105979299593 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105979299593 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G037082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (105979299593 : Int) * (8919940153013670059421344253686040391572194409678332897413746964626994908547761279678884359916247940620196140403580878774933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (945329009827866001051868754880181869220328623631739820895799224440898666908268829208533548415566080887457040990253389881694839225502269 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanH0) = N3.frac (945329009827866001051868754880181869220328623631739820895799224440898666908268829208533548415566080887457040990253389881694839225502269) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (105979299593 : Int) * (2007486066985577985650443240133878496382130804404856208795625444958933512257146207049816845955909518901510721097203185476856200293601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (212751967321837835751513779119389950597142207131736340216037750739116746277267835532136148193339665372463700971461962068045689818695154939804393 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanP6) = N3.frac (212751967321837835751513779119389950597142207131736340216037750739116746277267835532136148193339665372463700971461962068045689818695154939804393) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (212751967321837835751513779119389950597142207131736340216037750739116746277267835532136148193339665372463700971461962068045689818695154939804393 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (212751967321837835751513779119389950597142207131736340216037750739116746277267835532136148193339665372463700971461962068045689818695154939804393 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanP6) / (13 : Rat)) = N3.frac (212751967321837835751513779119389950597142207131736340216037750739116746277267835532136148193339665372463700971461962068045689818695154939804393) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((945329009827866001051868754880181869220328623631739820895799224440898666908268829208533548415566080887457040990253389881694839225502269 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (212751967321837835751513779119389950597142207131736340216037750739116746277267835532136148193339665372463700971461962068045689818695154939804393 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14856824424150566479675740355855716701918976634106191457268347478933455245974028102892401306941340110696349419057860978633796894221611802650438187789686829851727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanH0) - ((q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanP6) / (13 : Rat))) = N3.frac (14856824424150566479675740355855716701918976634106191457268347478933455245974028102892401306941340110696349419057860978633796894221611802650438187789686829851727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((945329009827866001051868754880181869220328623631739820895799224440898666908268829208533548415566080887457040990253389881694839225502269 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (212751967321837835751513779119389950597142207131736340216037750739116746277267835532136148193339665372463700971461962068045689818695154939804393 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14856824424152040850809280692057474692408274006463829652763770411771152387586650181944102773041577814203329262938892152081529125618743359280881745213419674295217 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanH0) + ((q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanP6) / (13 : Rat))) = N3.frac (14856824424152040850809280692057474692408274006463829652763770411771152387586650181944102773041577814203329262938892152081529125618743359280881745213419674295217) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((52989649797 : Int) * 1099511627776 - (105979299593 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G037082P04AtanUp - q11EdgeS004G037082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((14856824424152040850809280692057474692408274006463829652763770411771152387586650181944102773041577814203329262938892152081529125618743359280881745213419674295217 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14856824424292660014258264562120058739624307182706275256100114037261603112832975051919239115399897002615824258779786556193892886947068813345355286025041515273137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanH0) + ((q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G037082P04AtanUp - q11EdgeS004G037082P04AtanDown)) = N3.frac (14856824424292660014258264562120058739624307182706275256100114037261603112832975051919239115399897002615824258779786556193892886947068813345355286025041515273137) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G037082P04AtanSeries.lo = N3.frac (14856824424150566479675740355855716701918976634106191457268347478933455245974028102892401306941340110696349419057860978633796894221611802650438187789686829851727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d7f2cb561180ba3
  have hBridge52 : q11EdgeS004G037082P04AtanSeries.hi = N3.frac (14856824424292660014258264562120058739624307182706275256100114037261603112832975051919239115399897002615824258779786556193892886947068813345355286025041515273137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f82b50fedc3a9e9f
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (14856824424150566479675740355855716701918976634106191457268347478933455245974028102892401306941340110696349419057860978633796894221611802650438187789686829851727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14856824424150566479675740355855716701918976634106191457268347478933455245974028102892401306941340110696349419057860978633796894221611802650438187789686829851727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanH0) - ((q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanP6) / (13 : Rat))) = q11EdgeS004G037082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (14856824424292660014258264562120058739624307182706275256100114037261603112832975051919239115399897002615824258779786556193892886947068813345355286025041515273137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14856824424292660014258264562120058739624307182706275256100114037261603112832975051919239115399897002615824258779786556193892886947068813345355286025041515273137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanH0) + ((q11EdgeS004G037082P04AtanDown * q11EdgeS004G037082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G037082P04AtanUp - q11EdgeS004G037082P04AtanDown)) = q11EdgeS004G037082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f0c09675f62499e9 : q11EdgeS004G037082P04AtanShifted.lo = N3.frac (10905273310478680401769751308205453709925317145117976651247367577095831355676895108220477100210326085542808428371104540025460407800663299261653798663245326895410796178613763359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a373a4c60150979b : q11EdgeS004G037082P04AtanShifted.hi = N3.frac (10905273310492231497230369957837395857658148185438124592604762502678299909500560131288556495962911553868748101721316941203302752933373912352174483688467943427896633976940888801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P04AtanShifted_exact : atanS q11EdgeS004G037082P04AtanReduced = q11EdgeS004G037082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G037082P04AtanReduced q11EdgeS004G037082P04AtanRatio q11EdgeS004G037082P04AtanIndex q11EdgeS004G037082P04AtanSeries q11EdgeS004G037082P04AtanShifted
    q11EdgeS004G037082P04AtanIndex_exact q11EdgeS004G037082P04AtanRatio_exact q11EdgeS004G037082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G037082P04AtanSeries.lo = N3.frac (14856824424150566479675740355855716701918976634106191457268347478933455245974028102892401306941340110696349419057860978633796894221611802650438187789686829851727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d7f2cb561180ba3
  have hBridge9 : q11EdgeS004G037082P04AtanSeries.hi = N3.frac (14856824424292660014258264562120058739624307182706275256100114037261603112832975051919239115399897002615824258779786556193892886947068813345355286025041515273137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f82b50fedc3a9e9f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14856824424150566479675740355855716701918976634106191457268347478933455245974028102892401306941340110696349419057860978633796894221611802650438187789686829851727 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10905273310478680401769751308205453709925317145117976651247367577095831355676895108220477100210326085542808428371104540025460407800663299261653798663245326895410796178613763359 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G037082P04AtanSeries.lo) = N3.frac (10905273310478680401769751308205453709925317145117976651247367577095831355676895108220477100210326085542808428371104540025460407800663299261653798663245326895410796178613763359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14856824424292660014258264562120058739624307182706275256100114037261603112832975051919239115399897002615824258779786556193892886947068813345355286025041515273137 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10905273310492231497230369957837395857658148185438124592604762502678299909500560131288556495962911553868748101721316941203302752933373912352174483688467943427896633976940888801 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G037082P04AtanSeries.hi) = N3.frac (10905273310492231497230369957837395857658148185438124592604762502678299909500560131288556495962911553868748101721316941203302752933373912352174483688467943427896633976940888801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G037082P04AtanShifted.lo = N3.frac (10905273310478680401769751308205453709925317145117976651247367577095831355676895108220477100210326085542808428371104540025460407800663299261653798663245326895410796178613763359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0c09675f62499e9
  have hBridge21 : q11EdgeS004G037082P04AtanShifted.hi = N3.frac (10905273310492231497230369957837395857658148185438124592604762502678299909500560131288556495962911553868748101721316941203302752933373912352174483688467943427896633976940888801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a373a4c60150979b
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10905273310478680401769751308205453709925317145117976651247367577095831355676895108220477100210326085542808428371104540025460407800663299261653798663245326895410796178613763359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10905273310478680401769751308205453709925317145117976651247367577095831355676895108220477100210326085542808428371104540025460407800663299261653798663245326895410796178613763359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G037082P04AtanSeries.lo) = q11EdgeS004G037082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (10905273310492231497230369957837395857658148185438124592604762502678299909500560131288556495962911553868748101721316941203302752933373912352174483688467943427896633976940888801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10905273310492231497230369957837395857658148185438124592604762502678299909500560131288556495962911553868748101721316941203302752933373912352174483688467943427896633976940888801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G037082P04AtanSeries.hi) = q11EdgeS004G037082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G037082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9770158e1d3e47d5 : q11EdgeS004G037082P04AtanPositive.lo = N3.frac (10905273310478680401769751308205453709925317145117976651247367577095831355676895108220477100210326085542808428371104540025460407800663299261653798663245326895410796178613763359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b5e27e1210f1e4d9 : q11EdgeS004G037082P04AtanPositive.hi = N3.frac (10905273310492231497230369957837395857658148185438124592604762502678299909500560131288556495962911553868748101721316941203302752933373912352174483688467943427896633976940888801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G037082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P04AtanPositive_exact : atanP q11EdgeS004G037082P04AtanMagnitude = q11EdgeS004G037082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G037082P04AtanMagnitude q11EdgeS004G037082P04AtanReduced q11EdgeS004G037082P04AtanShifted q11EdgeS004G037082P04AtanPositive
    q11EdgeS004G037082P04AtanReduced_exact q11EdgeS004G037082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P04AtanMagnitude = N3.frac (6525598090602212787971) (7152583400850000000000) := rfl
  have hInt5 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (6525598090602212787971 : Int) * 1 ≤ (1 : Int) * 7152583400850000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 626985310247787212029 rfl
  have hBridge8 : q11EdgeS004G037082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082P04AtanShifted.lo = N3.frac (10905273310478680401769751308205453709925317145117976651247367577095831355676895108220477100210326085542808428371104540025460407800663299261653798663245326895410796178613763359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0c09675f62499e9
  have hBridge10 : q11EdgeS004G037082P04AtanShifted.hi = N3.frac (10905273310492231497230369957837395857658148185438124592604762502678299909500560131288556495962911553868748101721316941203302752933373912352174483688467943427896633976940888801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a373a4c60150979b
  have hBridge11 : q11EdgeS004G037082P04AtanPositive.lo = N3.frac (10905273310478680401769751308205453709925317145117976651247367577095831355676895108220477100210326085542808428371104540025460407800663299261653798663245326895410796178613763359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9770158e1d3e47d5
  have hBridge12 : q11EdgeS004G037082P04AtanPositive.hi = N3.frac (10905273310492231497230369957837395857658148185438124592604762502678299909500560131288556495962911553868748101721316941203302752933373912352174483688467943427896633976940888801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5e27e1210f1e4d9
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (10905273310478680401769751308205453709925317145117976651247367577095831355676895108220477100210326085542808428371104540025460407800663299261653798663245326895410796178613763359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10905273310478680401769751308205453709925317145117976651247367577095831355676895108220477100210326085542808428371104540025460407800663299261653798663245326895410796178613763359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G037082P04AtanShifted.lo = q11EdgeS004G037082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (10905273310492231497230369957837395857658148185438124592604762502678299909500560131288556495962911553868748101721316941203302752933373912352174483688467943427896633976940888801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10905273310492231497230369957837395857658148185438124592604762502678299909500560131288556495962911553868748101721316941203302752933373912352174483688467943427896633976940888801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G037082P04AtanShifted.hi = q11EdgeS004G037082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G037082P04AtanValue_exact : atanI q11EdgeS004G037082P04AtanArgument = q11EdgeS004G037082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G037082P04AtanArgument q11EdgeS004G037082P04AtanMagnitude q11EdgeS004G037082P04AtanPositive q11EdgeS004G037082P04AtanValue
    q11EdgeS004G037082P04AtanMagnitude_exact q11EdgeS004G037082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P04AtanArgument = N3.frac (6525598090602212787971) (7152583400850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7152583400850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7152583400849999999999 rfl
  have hInt7 : (0 : Int) * 7152583400850000000000 ≤ (6525598090602212787971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6525598090602212787971 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G037082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082P04AtanPositive.lo = N3.frac (10905273310478680401769751308205453709925317145117976651247367577095831355676895108220477100210326085542808428371104540025460407800663299261653798663245326895410796178613763359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9770158e1d3e47d5
  have hBridge10 : q11EdgeS004G037082P04AtanPositive.hi = N3.frac (10905273310492231497230369957837395857658148185438124592604762502678299909500560131288556495962911553868748101721316941203302752933373912352174483688467943427896633976940888801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5e27e1210f1e4d9
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (813189865900 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (10905273310478680401769751308205453709925317145117976651247367577095831355676895108220477100210326085542808428371104540025460407800663299261653798663245326895410796178613763359 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3728004581209304144872092450536810607165774672339932449783846082864854953715762069272191561984187006514368087776544786117777441678888484231882527874504210551779390051355459584 rfl
  have hInt13 : (10905273310478680401769751308205453709925317145117976651247367577095831355676895108220477100210326085542808428371104540025460407800663299261653798663245326895410796178613763359 : Int) * 1099511627776 < ((813189865900 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11016983412058866908602320538823109773994089424061052894443639884724179732189094463199498568897848269371800980876049553743241690432052268776835824651839981448220609948644540415 rfl
  have hBridge14 : (rdn q11EdgeS004G037082P04AtanPositive.lo) = N3.frac (813189865900) 1099511627776 := root129_rdn_cert (813189865900 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((813189865902 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (10905273310492231497230369957837395857658148185438124592604762502678299909500560131288556495962911553868748101721316941203302752933373912352174483688467943427896633976940888801 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3882603615993909052197413599163415325191261746943632707618744658266418651551471626732250270719371700697963553514927006624595251877280158704270895751512319857545094519718936575 rfl
  have hInt17 : (10905273310492231497230369957837395857658148185438124592604762502678299909500560131288556495962911553868748101721316941203302752933373912352174483688467943427896633976940888801 : Int) * 1099511627776 ≤ (813189865902 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10862384377274262001276999390196505055968602349457352636608741309322616034353384905739439860162663575188205515137667333236423880233660594304447456774831872142454905480281063424 rfl
  have hBridge18 : (rup q11EdgeS004G037082P04AtanPositive.hi) = N3.frac (813189865902) 1099511627776 := root129_rup_cert (813189865902 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G037082P04AtanValue.lo = N3.frac (203297466475) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G037082P04AtanValue.hi = N3.frac (406594932951) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (813189865900 : Int) * 274877906944 = (203297466475 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G037082P04AtanPositive.lo) = q11EdgeS004G037082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (813189865902 : Int) * 549755813888 = (406594932951 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G037082P04AtanPositive.hi) = q11EdgeS004G037082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G037082P04 : EV := ⟨⟨((146600686003 : Rat) / 1099511627776), ((146600686007 : Rat) / 1099511627776)⟩, ⟨((45543760317 : Rat) / 137438953472), ((364350082537 : Rat) / 1099511627776)⟩, ⟨((203297466475 : Rat) / 274877906944), ((406594932951 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G037082P04AtU_exact : edge q11EdgeS004G037082P04U q11EdgeS004G037082Y = q11EdgeS004G037082P04 := by
  refine q11Edge082_exact q11EdgeS004G037082P04U q11EdgeS004G037082Y q11EdgeS004G037082P04LogArgument q11EdgeS004G037082P04AtanArgument q11EdgeS004G037082P04LogValue q11EdgeS004G037082P04AtanValue q11EdgeS004G037082P04
    q11EdgeS004G037082P04LogArgument_exact q11EdgeS004G037082P04AtanArgument_exact q11EdgeS004G037082P04LogValue_exact q11EdgeS004G037082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P04U = N3.frac (6525598090602212787971) (6951124093976657645000) := rfl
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
  have hInt18 : (0 : Int) * 6951124093976657645000 ≤ (6525598090602212787971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6525598090602212787971 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G037082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1390224818795331529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1390224818795331528 rfl
  have hInt22 : (0 : Int) * 1390224818795331529 ≤ (1430516680170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1430516680170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G037082P04LogValue.lo = N3.frac (45543760317) (68719476736) := rfl
  have hBridge25 : q11EdgeS004G037082P04LogValue.hi = N3.frac (364350082537) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (45543760317 : Int) * (137438953472 : Int) = (45543760317 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P04LogValue.lo) = N3.frac (45543760317) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (364350082537 : Int) * (1099511627776 : Int) = (364350082537 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P04LogValue.hi) = N3.frac (364350082537) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G037082P04AtanValue.lo = N3.frac (203297466475) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G037082P04AtanValue.hi = N3.frac (406594932951) (549755813888) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((45543760317 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-91895193155 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P04LogValue.lo) - (1 : Rat)) = N3.frac (-91895193155) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (191071044186031201105045618688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6525598090602212787971 : Int) * (-91895193155 : Int) * (191071044186031201105045618688000 : Int) = (-119934219397557906884201221107701 : Int) * 6951124093976657645000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS004G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P04LogValue.lo) - (1 : Rat))) = N3.frac (-119934219397557906884201221107701) (191071044186031201105045618688000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2985485065406737517266337792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1430516680170000000 : Int) * (203297466475 : Int) * (2985485065406737517266337792 : Int) = (2272034506474913064849609375 : Int) * 1390224818795331529 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G037082Y * q11EdgeS004G037082P04AtanValue.lo) = N3.frac (2272034506474913064849609375) (2985485065406737517266337792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (191071044186031201105045618688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2985485065406737517266337792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (191071044186031201105045618688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-119934219397557906884201221107701 : Int) * 2985485065406737517266337792 + (2272034506474913064849609375 : Int) * 191071044186031201105045618688000) * (191071044186031201105045618688000 : Int) = (25475989016836529266173778892299 : Int) * 191071044186031201105045618688000 * 2985485065406737517266337792 := rfl
  have hBridge57 : ((q11EdgeS004G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P04AtanValue.lo)) = N3.frac (25475989016836529266173778892299) (191071044186031201105045618688000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((364350082537 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-735161545239 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P04LogValue.hi) - (1 : Rat)) = N3.frac (-735161545239) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (7642841767441248044201824747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6525598090602212787971 : Int) * (-735161545239 : Int) * (7642841767441248044201824747520000 : Int) = (-4797368775895790677277446631520069 : Int) * 6951124093976657645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4797368775895790677277446631520069) (7642841767441248044201824747520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5970970130813475034532675584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1430516680170000000 : Int) * (406594932951 : Int) * (5970970130813475034532675584 : Int) = (4544069012961002041263046875 : Int) * 1390224818795331529 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G037082Y * q11EdgeS004G037082P04AtanValue.hi) = N3.frac (4544069012961002041263046875) (5970970130813475034532675584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (7642841767441248044201824747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5970970130813475034532675584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (7642841767441248044201824747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4797368775895790677277446631520069 : Int) * 5970970130813475034532675584 + (4544069012961002041263046875 : Int) * 7642841767441248044201824747520000) * (7642841767441248044201824747520000 : Int) = (1019039560694291935539253368479931 : Int) * 7642841767441248044201824747520000 * 5970970130813475034532675584 := rfl
  have hBridge77 : ((q11EdgeS004G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P04AtanValue.hi)) = N3.frac (1019039560694291935539253368479931) (7642841767441248044201824747520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (191071044186031201105045618688000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (146600686003 : Int) * 191071044186031201105045618688000 ≤ (25475989016836529266173778892299 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123731331587255040890426856833024 rfl
  have hInt80 : (25475989016836529266173778892299 : Int) * 1099511627776 < ((146600686003 : Int)+1) * 191071044186031201105045618688000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67339712598776160214618761854975 rfl
  have hBridge81 : (rdn ((q11EdgeS004G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P04AtanValue.lo))) = N3.frac (146600686003) 1099511627776 := root129_rdn_cert (146600686003 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (7642841767441248044201824747520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((146600686007 : Int)-1) * 7642841767441248044201824747520000 < (1019039560694291935539253368479931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4924396175720816817640317393043455 rfl
  have hInt84 : (1019039560694291935539253368479931 : Int) * 1099511627776 ≤ (146600686007 : Int) * 7642841767441248044201824747520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2718445591720431226561507354476544 rfl
  have hBridge85 : (rup ((q11EdgeS004G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P04AtanValue.hi))) = N3.frac (146600686007) 1099511627776 := root129_rup_cert (146600686007 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G037082P04.g.lo = N3.frac (146600686003) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (146600686003 : Int) * 1099511627776 = (146600686003 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P04AtanValue.lo))) = q11EdgeS004G037082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G037082P04.g.hi = N3.frac (146600686007) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (146600686007 : Int) * 1099511627776 = (146600686007 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G037082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P04AtanValue.hi))) = q11EdgeS004G037082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G037082P04.l.lo = N3.frac (45543760317) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (45543760317 : Int) * 137438953472 = (45543760317 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P04LogValue.lo) = q11EdgeS004G037082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G037082P04.l.hi = N3.frac (364350082537) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (364350082537 : Int) * 1099511627776 = (364350082537 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P04LogValue.hi) = q11EdgeS004G037082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G037082P04.a.lo = N3.frac (203297466475) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (203297466475 : Int) * 274877906944 = (203297466475 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G037082P04AtanValue.lo = q11EdgeS004G037082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G037082P04.a.hi = N3.frac (406594932951) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (406594932951 : Int) * 549755813888 = (406594932951 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G037082P04AtanValue.hi = q11EdgeS004G037082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G037082P04_exact : edge (q11EdgeS004G037082X - pinnedEdge 4) q11EdgeS004G037082Y = q11EdgeS004G037082P04 := by
  rw [q11EdgeS004G037082P04U_exact]
  exact q11EdgeS004G037082P04AtU_exact

end Li2Lean.P0.Q11Data
end
