/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G007.Coordinates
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
def q11EdgeS002G007082F04U : Rat := ((8657562958098050994349 : Rat) / 1255646916662387005000)
def q11EdgeS002G007082F04LogArgument : Rat := ((74990412618018004693502178446176827629933801 : Rat) / 1576649179323759456492209704392870025000000)
def q11EdgeS002G007082F04AtanArgument : Rat := ((8657562958098050994349 : Rat) / 192396061775000000000)
theorem q11EdgeS002G007082F04U_exact : q11EdgeS002G007082X + frequencyEdge 4 = q11EdgeS002G007082F04U := by
  have hBridge1 : q11EdgeS002G007082X = N3.frac (3007151833117309471849) (1255646916662387005000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007151833117309471849 : Int) * 2 + (9 : Int) * 1255646916662387005000) * (1255646916662387005000 : Int) = (8657562958098050994349 : Int) * 1255646916662387005000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G007082X + frequencyEdge 4) = N3.frac (8657562958098050994349) (1255646916662387005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G007082F04U = N3.frac (8657562958098050994349) (1255646916662387005000) := rfl
  have hInt9 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8657562958098050994349 : Int) * 1255646916662387005000 = (8657562958098050994349 : Int) * 1255646916662387005000 := rfl
  have hBridge12 : (q11EdgeS002G007082X + frequencyEdge 4) = q11EdgeS002G007082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G007082F04LogArgument_exact : q11EdgeS002G007082F04U ^ 2 + q11EdgeS002G007082Y ^ 2 = q11EdgeS002G007082F04LogArgument := by
  have hBridge1 : q11EdgeS002G007082F04U = N3.frac (8657562958098050994349) (1255646916662387005000) := rfl
  have hInt2 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8657562958098050994349 : Int) * (8657562958098050994349 : Int) * (1576649179323759456492209704392870025000000 : Int) = (74953396373431475077351553446176827629933801 : Int) * 1255646916662387005000 * 1255646916662387005000 := rfl
  have hBridge6 : (q11EdgeS002G007082F04U * q11EdgeS002G007082F04U) = N3.frac (74953396373431475077351553446176827629933801) (1576649179323759456492209704392870025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F04U ^ 2) = (q11EdgeS002G007082F04U * q11EdgeS002G007082F04U) := pow_two q11EdgeS002G007082F04U
  have hBridge8 : (q11EdgeS002G007082F04U ^ 2) = N3.frac (74953396373431475077351553446176827629933801) (1576649179323759456492209704392870025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
  have hInt10 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63065967172950378259688388175714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38479212355000000 : Int) * (38479212355000000 : Int) * (63065967172950378259688388175714801 : Int) = (1480649783461184646025000000000000 : Int) * 251129383332477401 * 251129383332477401 := rfl
  have hBridge14 : (q11EdgeS002G007082Y * q11EdgeS002G007082Y) = N3.frac (1480649783461184646025000000000000) (63065967172950378259688388175714801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G007082Y ^ 2) = (q11EdgeS002G007082Y * q11EdgeS002G007082Y) := pow_two q11EdgeS002G007082Y
  have hBridge16 : (q11EdgeS002G007082Y ^ 2) = N3.frac (1480649783461184646025000000000000) (63065967172950378259688388175714801) := hBridge15.trans hBridge14
  have hInt17 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63065967172950378259688388175714801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((74953396373431475077351553446176827629933801 : Int) * 63065967172950378259688388175714801 + (1480649783461184646025000000000000 : Int) * 1576649179323759456492209704392870025000000) * (1576649179323759456492209704392870025000000 : Int) = (74990412618018004693502178446176827629933801 : Int) * 1576649179323759456492209704392870025000000 * 63065967172950378259688388175714801 := rfl
  have hBridge21 : ((q11EdgeS002G007082F04U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = N3.frac (74990412618018004693502178446176827629933801) (1576649179323759456492209704392870025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G007082F04LogArgument = N3.frac (74990412618018004693502178446176827629933801) (1576649179323759456492209704392870025000000) := rfl
  have hInt23 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74990412618018004693502178446176827629933801 : Int) * 1576649179323759456492209704392870025000000 = (74990412618018004693502178446176827629933801 : Int) * 1576649179323759456492209704392870025000000 := rfl
  have hBridge26 : ((q11EdgeS002G007082F04U ^ 2) + (q11EdgeS002G007082Y ^ 2)) = q11EdgeS002G007082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G007082F04AtanArgument_exact : q11EdgeS002G007082F04U / q11EdgeS002G007082Y = q11EdgeS002G007082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G007082F04U = N3.frac (8657562958098050994349) (1255646916662387005000) := rfl
  have hBridge2 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
  have hInt3 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38479212355000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8657562958098050994349 : Int) * 251129383332477401 * (192396061775000000000 : Int) = (8657562958098050994349 : Int) * 1255646916662387005000 * (38479212355000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G007082F04U / q11EdgeS002G007082Y) = N3.frac (8657562958098050994349) (192396061775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G007082F04AtanArgument = N3.frac (8657562958098050994349) (192396061775000000000) := rfl
  have hInt10 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8657562958098050994349 : Int) * 192396061775000000000 = (8657562958098050994349 : Int) * 192396061775000000000 := rfl
  have hBridge13 : (q11EdgeS002G007082F04U / q11EdgeS002G007082Y) = q11EdgeS002G007082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G007082F04LogK : Int := 6
def q11EdgeS002G007082F04LogDown : Rat := ((817128817067 : Rat) / 1099511627776)
def q11EdgeS002G007082F04LogUp : Rat := ((204282204267 : Rat) / 274877906944)
def q11EdgeS002G007082F04LogY : Rat := ((-282382810709 : Rat) / 1916640444843)
theorem q11EdgeS002G007082F04LogK_exact : logRed q11EdgeS002G007082F04LogArgument = q11EdgeS002G007082F04LogK := by
  have hBridge1 : q11EdgeS002G007082F04LogArgument = N3.frac (74990412618018004693502178446176827629933801) (1576649179323759456492209704392870025000000) := rfl
  have hInt2 : (1576649179323759456492209704392870025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (101064727444282198240933701651188030506201 : Int) * 74990412618018004693502178446176827629933801 + (-4806957509358492704831552083644590776635286 : Int) * 1576649179323759456492209704392870025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G007082F04LogArgument.num = (74990412618018004693502178446176827629933801 : Int) ∧ q11EdgeS002G007082F04LogArgument.den = (1576649179323759456492209704392870025000000 : Nat) := N3.canonical hInt2 (101064727444282198240933701651188030506201) (-4806957509358492704831552083644590776635286) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 74990412618018004693502178446176827629933801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (74990412618018004693502178446176827629933801 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 74990412618018004693502178446176827629933801 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1576649179323759456492209704392870025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1576649179323759456492209704392870025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1576649179323759456492209704392870025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50452773738360302607750710540571840800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74990412618018004693502178446176827629933801 : Int) * 1 * (50452773738360302607750710540571840800000000 : Int) = (74990412618018004693502178446176827629933801 : Int) * 1576649179323759456492209704392870025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G007082F04LogArgument / pow2z (5 : Int)) = N3.frac (74990412618018004693502178446176827629933801) (50452773738360302607750710540571840800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50452773738360302607750710540571840800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50452773738360302607750710540571840799999999 rfl
  have hInt41 : (4 : Int) * 50452773738360302607750710540571840800000000 < (74990412618018004693502178446176827629933801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23160142900612803649503693176243119689801402 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G007082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G007082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G007082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 74990412618018004693502178446176827629933801 : Int) - (Nat.log2 1576649179323759456492209704392870025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G007082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G007082F04LogDown_exact : rdn (q11EdgeS002G007082F04LogArgument / pow2z q11EdgeS002G007082F04LogK) = q11EdgeS002G007082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G007082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G007082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F04LogArgument = N3.frac (74990412618018004693502178446176827629933801) (1576649179323759456492209704392870025000000) := rfl
  have hInt10 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100905547476720605215501421081143681600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74990412618018004693502178446176827629933801 : Int) * 1 * (100905547476720605215501421081143681600000000 : Int) = (74990412618018004693502178446176827629933801 : Int) * 1576649179323759456492209704392870025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F04LogArgument / pow2z q11EdgeS002G007082F04LogK) = N3.frac (74990412618018004693502178446176827629933801) (100905547476720605215501421081143681600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100905547476720605215501421081143681600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (817128817067 : Int) * 100905547476720605215501421081143681600000000 ≤ (74990412618018004693502178446176827629933801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80151187221201374265513386050991813432856576 rfl
  have hInt18 : (74990412618018004693502178446176827629933801 : Int) * 1099511627776 < ((817128817067 : Int)+1) * 100905547476720605215501421081143681600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20754360255519230949988035030151868167143423 rfl
  have hBridge19 : (rdn (q11EdgeS002G007082F04LogArgument / pow2z q11EdgeS002G007082F04LogK)) = N3.frac (817128817067) 1099511627776 := root129_rdn_cert (817128817067 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082F04LogDown = N3.frac (817128817067) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817128817067 : Int) * 1099511627776 = (817128817067 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G007082F04LogArgument / pow2z q11EdgeS002G007082F04LogK)) = q11EdgeS002G007082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082F04LogUp_exact : rup (q11EdgeS002G007082F04LogArgument / pow2z q11EdgeS002G007082F04LogK) = q11EdgeS002G007082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G007082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G007082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G007082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F04LogArgument = N3.frac (74990412618018004693502178446176827629933801) (1576649179323759456492209704392870025000000) := rfl
  have hInt10 : (1576649179323759456492209704392870025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100905547476720605215501421081143681600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74990412618018004693502178446176827629933801 : Int) * 1 * (100905547476720605215501421081143681600000000 : Int) = (74990412618018004693502178446176827629933801 : Int) * 1576649179323759456492209704392870025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F04LogArgument / pow2z q11EdgeS002G007082F04LogK) = N3.frac (74990412618018004693502178446176827629933801) (100905547476720605215501421081143681600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100905547476720605215501421081143681600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((817128817068 : Int)-1) * 100905547476720605215501421081143681600000000 < (74990412618018004693502178446176827629933801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80151187221201374265513386050991813432856575 rfl
  have hInt18 : (74990412618018004693502178446176827629933801 : Int) * 1099511627776 ≤ (817128817068 : Int) * 100905547476720605215501421081143681600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20754360255519230949988035030151868167143424 rfl
  have hBridge19 : (rup (q11EdgeS002G007082F04LogArgument / pow2z q11EdgeS002G007082F04LogK)) = N3.frac (817128817068) 1099511627776 := root129_rup_cert (817128817068 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G007082F04LogUp = N3.frac (204282204267) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817128817068 : Int) * 274877906944 = (204282204267 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G007082F04LogArgument / pow2z q11EdgeS002G007082F04LogK)) = q11EdgeS002G007082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G007082F04LogY_exact : logCoordinate q11EdgeS002G007082F04LogDown = q11EdgeS002G007082F04LogY := by
  have hBridge1 : q11EdgeS002G007082F04LogDown = N3.frac (817128817067) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((817128817067 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-282382810709 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G007082F04LogDown - (1 : Rat)) = N3.frac (-282382810709) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((817128817067 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1916640444843 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G007082F04LogDown + (1 : Rat)) = N3.frac (1916640444843) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-282382810709 : Int) * 1099511627776 * (1916640444843 : Int) = (-282382810709 : Int) * 1099511627776 * (1916640444843 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G007082F04LogDown - (1 : Rat)) / (q11EdgeS002G007082F04LogDown + (1 : Rat))) = N3.frac (-282382810709) (1916640444843) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G007082F04LogDown = ((q11EdgeS002G007082F04LogDown - (1 : Rat)) / (q11EdgeS002G007082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G007082F04LogDown = N3.frac (-282382810709) (1916640444843) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G007082F04LogY = N3.frac (-282382810709) (1916640444843) := rfl
  have hInt23 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-282382810709 : Int) * 1916640444843 = (-282382810709 : Int) * 1916640444843 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G007082F04LogDown = q11EdgeS002G007082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G007082F04LogH0 : Rat := ((259441560285049875069632942400539804523490169416006011260411005011446400019925427894763464839796866154924821951533099215135788 : Rat) / 257553355964017441627786762084305181669597873183101139767286943329974888000310573285883637796518139626022824258072717083075865)
def q11EdgeS002G007082F04LogH1 : Rat := ((23679497050606630354729996116537820481038175181715182728190448229603068435956580791066278699022125483 : Rat) / 70110960433334654439613130853582915206761798999888627207897388526506932886909096268288115846747964385)
def q11EdgeS002G007082F04LogH2 : Rat := ((3877310074986838227254051118283536115553512397627087939980081131977150942048 : Rat) / 19085547359636673721975367523657195816219869525026236441170914241744261957865)
def q11EdgeS002G007082F04LogH3 : Rat := ((150992134348342828198595584153490378713264408543495 : Rat) / 1039090366942814881935466964740479742945947038556477)
def q11EdgeS002G007082F04LogH4 : Rat := ((4569586334326992944887252 : Rat) / 40408616542887702178241139)
def q11EdgeS002G007082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082F04LogP1 : Rat := ((79740051783914925082681 : Rat) / 3673510594807972925294649)
def q11EdgeS002G007082F04LogP2 : Rat := ((6358475858501433826030934080847364834686147761 : Rat) / 13494680090166427038122947594032204453843468033201)
def q11EdgeS002G007082F04LogP3 : Rat := ((507025194223677243118019063766666782970949593024845703499918308027241 : Rat) / 49572850284770581096039915645862846275895765000068146600443933095439641449)
def q11EdgeS002G007082F04LogP4 : Rat := ((40430215243145545918655968510402800033567194950185444341887890474523872283669272097925313121 : Rat) / 182106390735934167375618521697617961576004672726983447293239970198719306199763886411137963238306401)
def q11EdgeS002G007082F04LogP5 : Rat := ((3223907457123252385383576799899679842954616677767168812690172405759950519993502648507725908195282748178793739157401 : Rat) / 668969755750694653578666914504688783557397073202860103291654398259675033767040450093204254016930232794864478592396667748249)
def q11EdgeS002G007082F04LogP6 : Rat := ((257074547577557631220629070492862599361870169576890147700453763630913982522175745425697235949331274023926416586759006291665413257198072081 : Rat) / 2457467485356278683267928522426270162566450105832754164550384190038121058366298044818958544616607730850835550857487420733163468603482993913678819601)
theorem q11EdgeS002G007082F04LogH6_exact : hsum (q11EdgeS002G007082F04LogY ^ 2) 6 0 = q11EdgeS002G007082F04LogH6 := by
  have hBridge1 : q11EdgeS002G007082F04LogY = N3.frac (-282382810709) (1916640444843) := rfl
  have hInt2 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282382810709 : Int) * (-282382810709 : Int) * (3673510594807972925294649 : Int) = (79740051783914925082681 : Int) * 1916640444843 * 1916640444843 := rfl
  have hBridge6 : (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogY) = N3.frac (79740051783914925082681) (3673510594807972925294649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F04LogY ^ 2) = (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogY) := pow_two q11EdgeS002G007082F04LogY
  have hBridge8 : (q11EdgeS002G007082F04LogY ^ 2) = N3.frac (79740051783914925082681) (3673510594807972925294649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G007082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G007082F04LogH5_exact : hsum (q11EdgeS002G007082F04LogY ^ 2) 5 1 = q11EdgeS002G007082F04LogH5 := by
  have hBridge1 : q11EdgeS002G007082F04LogY = N3.frac (-282382810709) (1916640444843) := rfl
  have hInt2 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282382810709 : Int) * (-282382810709 : Int) * (3673510594807972925294649 : Int) = (79740051783914925082681 : Int) * 1916640444843 * 1916640444843 := rfl
  have hBridge6 : (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogY) = N3.frac (79740051783914925082681) (3673510594807972925294649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F04LogY ^ 2) = (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogY) := pow_two q11EdgeS002G007082F04LogY
  have hBridge8 : (q11EdgeS002G007082F04LogY ^ 2) = N3.frac (79740051783914925082681) (3673510594807972925294649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79740051783914925082681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3673510594807972925294649 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G007082F04LogY ^ 2) * q11EdgeS002G007082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082F04LogY ^ 2) * q11EdgeS002G007082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G007082F04LogY ^ 2) * q11EdgeS002G007082F04LogH6)) = q11EdgeS002G007082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F04LogY ^ 2) 5 0 q11EdgeS002G007082F04LogH6 q11EdgeS002G007082F04LogH5 q11EdgeS002G007082F04LogH6_exact hBridge32
theorem q11EdgeS002G007082F04LogH4_exact : hsum (q11EdgeS002G007082F04LogY ^ 2) 4 2 = q11EdgeS002G007082F04LogH4 := by
  have hBridge1 : q11EdgeS002G007082F04LogY = N3.frac (-282382810709) (1916640444843) := rfl
  have hInt2 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282382810709 : Int) * (-282382810709 : Int) * (3673510594807972925294649 : Int) = (79740051783914925082681 : Int) * 1916640444843 * 1916640444843 := rfl
  have hBridge6 : (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogY) = N3.frac (79740051783914925082681) (3673510594807972925294649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F04LogY ^ 2) = (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogY) := pow_two q11EdgeS002G007082F04LogY
  have hBridge8 : (q11EdgeS002G007082F04LogY ^ 2) = N3.frac (79740051783914925082681) (3673510594807972925294649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F04LogH4 = N3.frac (4569586334326992944887252) (40408616542887702178241139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40408616542887702178241139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79740051783914925082681 : Int) * (1 : Int) * (40408616542887702178241139 : Int) = (79740051783914925082681 : Int) * 3673510594807972925294649 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G007082F04LogY ^ 2) * q11EdgeS002G007082F04LogH5) = N3.frac (79740051783914925082681) (40408616542887702178241139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40408616542887702178241139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40408616542887702178241139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40408616542887702178241139 + (79740051783914925082681 : Int) * 9) * (40408616542887702178241139 : Int) = (4569586334326992944887252 : Int) * 9 * 40408616542887702178241139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082F04LogY ^ 2) * q11EdgeS002G007082F04LogH5)) = N3.frac (4569586334326992944887252) (40408616542887702178241139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40408616542887702178241139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40408616542887702178241139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4569586334326992944887252 : Int) * 40408616542887702178241139 = (4569586334326992944887252 : Int) * 40408616542887702178241139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G007082F04LogY ^ 2) * q11EdgeS002G007082F04LogH5)) = q11EdgeS002G007082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F04LogY ^ 2) 4 1 q11EdgeS002G007082F04LogH5 q11EdgeS002G007082F04LogH4 q11EdgeS002G007082F04LogH5_exact hBridge32
theorem q11EdgeS002G007082F04LogH3_exact : hsum (q11EdgeS002G007082F04LogY ^ 2) 3 3 = q11EdgeS002G007082F04LogH3 := by
  have hBridge1 : q11EdgeS002G007082F04LogY = N3.frac (-282382810709) (1916640444843) := rfl
  have hInt2 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282382810709 : Int) * (-282382810709 : Int) * (3673510594807972925294649 : Int) = (79740051783914925082681 : Int) * 1916640444843 * 1916640444843 := rfl
  have hBridge6 : (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogY) = N3.frac (79740051783914925082681) (3673510594807972925294649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F04LogY ^ 2) = (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogY) := pow_two q11EdgeS002G007082F04LogY
  have hBridge8 : (q11EdgeS002G007082F04LogY ^ 2) = N3.frac (79740051783914925082681) (3673510594807972925294649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F04LogH3 = N3.frac (150992134348342828198595584153490378713264408543495) (1039090366942814881935466964740479742945947038556477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F04LogH4 = N3.frac (4569586334326992944887252) (40408616542887702178241139) := rfl
  have hInt19 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40408616542887702178241139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148441480991830697419352423534354248992278148365211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79740051783914925082681 : Int) * (4569586334326992944887252 : Int) * (148441480991830697419352423534354248992278148365211 : Int) = (364379050930304397034737231305161388712322882612 : Int) * 3673510594807972925294649 * 40408616542887702178241139 := rfl
  have hBridge23 : ((q11EdgeS002G007082F04LogY ^ 2) * q11EdgeS002G007082F04LogH4) = N3.frac (364379050930304397034737231305161388712322882612) (148441480991830697419352423534354248992278148365211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148441480991830697419352423534354248992278148365211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1039090366942814881935466964740479742945947038556477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148441480991830697419352423534354248992278148365211 + (364379050930304397034737231305161388712322882612 : Int) * 7) * (1039090366942814881935466964740479742945947038556477 : Int) = (150992134348342828198595584153490378713264408543495 : Int) * 7 * 148441480991830697419352423534354248992278148365211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082F04LogY ^ 2) * q11EdgeS002G007082F04LogH4)) = N3.frac (150992134348342828198595584153490378713264408543495) (1039090366942814881935466964740479742945947038556477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1039090366942814881935466964740479742945947038556477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1039090366942814881935466964740479742945947038556477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150992134348342828198595584153490378713264408543495 : Int) * 1039090366942814881935466964740479742945947038556477 = (150992134348342828198595584153490378713264408543495 : Int) * 1039090366942814881935466964740479742945947038556477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G007082F04LogY ^ 2) * q11EdgeS002G007082F04LogH4)) = q11EdgeS002G007082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F04LogY ^ 2) 3 2 q11EdgeS002G007082F04LogH4 q11EdgeS002G007082F04LogH3 q11EdgeS002G007082F04LogH4_exact hBridge32
theorem q11EdgeS002G007082F04LogH2_exact : hsum (q11EdgeS002G007082F04LogY ^ 2) 2 4 = q11EdgeS002G007082F04LogH2 := by
  have hBridge1 : q11EdgeS002G007082F04LogY = N3.frac (-282382810709) (1916640444843) := rfl
  have hInt2 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282382810709 : Int) * (-282382810709 : Int) * (3673510594807972925294649 : Int) = (79740051783914925082681 : Int) * 1916640444843 * 1916640444843 := rfl
  have hBridge6 : (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogY) = N3.frac (79740051783914925082681) (3673510594807972925294649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F04LogY ^ 2) = (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogY) := pow_two q11EdgeS002G007082F04LogY
  have hBridge8 : (q11EdgeS002G007082F04LogY ^ 2) = N3.frac (79740051783914925082681) (3673510594807972925294649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F04LogH2 = N3.frac (3877310074986838227254051118283536115553512397627087939980081131977150942048) (19085547359636673721975367523657195816219869525026236441170914241744261957865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F04LogH3 = N3.frac (150992134348342828198595584153490378713264408543495) (1039090366942814881935466964740479742945947038556477) := rfl
  have hInt19 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1039090366942814881935466964740479742945947038556477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3817109471927334744395073504731439163243973905005247288234182848348852391573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79740051783914925082681 : Int) * (150992134348342828198595584153490378713264408543495 : Int) * (3817109471927334744395073504731439163243973905005247288234182848348852391573 : Int) = (12040120611900696571795522710419390461907698524368130349179656725659710095 : Int) * 3673510594807972925294649 * 1039090366942814881935466964740479742945947038556477 := rfl
  have hBridge23 : ((q11EdgeS002G007082F04LogY ^ 2) * q11EdgeS002G007082F04LogH3) = N3.frac (12040120611900696571795522710419390461907698524368130349179656725659710095) (3817109471927334744395073504731439163243973905005247288234182848348852391573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3817109471927334744395073504731439163243973905005247288234182848348852391573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19085547359636673721975367523657195816219869525026236441170914241744261957865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3817109471927334744395073504731439163243973905005247288234182848348852391573 + (12040120611900696571795522710419390461907698524368130349179656725659710095 : Int) * 5) * (19085547359636673721975367523657195816219869525026236441170914241744261957865 : Int) = (3877310074986838227254051118283536115553512397627087939980081131977150942048 : Int) * 5 * 3817109471927334744395073504731439163243973905005247288234182848348852391573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082F04LogY ^ 2) * q11EdgeS002G007082F04LogH3)) = N3.frac (3877310074986838227254051118283536115553512397627087939980081131977150942048) (19085547359636673721975367523657195816219869525026236441170914241744261957865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19085547359636673721975367523657195816219869525026236441170914241744261957865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19085547359636673721975367523657195816219869525026236441170914241744261957865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3877310074986838227254051118283536115553512397627087939980081131977150942048 : Int) * 19085547359636673721975367523657195816219869525026236441170914241744261957865 = (3877310074986838227254051118283536115553512397627087939980081131977150942048 : Int) * 19085547359636673721975367523657195816219869525026236441170914241744261957865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G007082F04LogY ^ 2) * q11EdgeS002G007082F04LogH3)) = q11EdgeS002G007082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F04LogY ^ 2) 2 3 q11EdgeS002G007082F04LogH3 q11EdgeS002G007082F04LogH2 q11EdgeS002G007082F04LogH3_exact hBridge32
theorem q11EdgeS002G007082F04LogH1_exact : hsum (q11EdgeS002G007082F04LogY ^ 2) 1 5 = q11EdgeS002G007082F04LogH1 := by
  have hBridge1 : q11EdgeS002G007082F04LogY = N3.frac (-282382810709) (1916640444843) := rfl
  have hInt2 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282382810709 : Int) * (-282382810709 : Int) * (3673510594807972925294649 : Int) = (79740051783914925082681 : Int) * 1916640444843 * 1916640444843 := rfl
  have hBridge6 : (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogY) = N3.frac (79740051783914925082681) (3673510594807972925294649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F04LogY ^ 2) = (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogY) := pow_two q11EdgeS002G007082F04LogY
  have hBridge8 : (q11EdgeS002G007082F04LogY ^ 2) = N3.frac (79740051783914925082681) (3673510594807972925294649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F04LogH1 = N3.frac (23679497050606630354729996116537820481038175181715182728190448229603068435956580791066278699022125483) (70110960433334654439613130853582915206761798999888627207897388526506932886909096268288115846747964385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F04LogH2 = N3.frac (3877310074986838227254051118283536115553512397627087939980081131977150942048) (19085547359636673721975367523657195816219869525026236441170914241744261957865) := rfl
  have hInt19 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19085547359636673721975367523657195816219869525026236441170914241744261957865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70110960433334654439613130853582915206761798999888627207897388526506932886909096268288115846747964385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79740051783914925082681 : Int) * (3877310074986838227254051118283536115553512397627087939980081131977150942048 : Int) * (70110960433334654439613130853582915206761798999888627207897388526506932886909096268288115846747964385 : Int) = (309176906161745541525619165343515412117575515085640325557985387434090806986882034970240083439470688 : Int) * 3673510594807972925294649 * 19085547359636673721975367523657195816219869525026236441170914241744261957865 := rfl
  have hBridge23 : ((q11EdgeS002G007082F04LogY ^ 2) * q11EdgeS002G007082F04LogH2) = N3.frac (309176906161745541525619165343515412117575515085640325557985387434090806986882034970240083439470688) (70110960433334654439613130853582915206761798999888627207897388526506932886909096268288115846747964385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70110960433334654439613130853582915206761798999888627207897388526506932886909096268288115846747964385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70110960433334654439613130853582915206761798999888627207897388526506932886909096268288115846747964385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70110960433334654439613130853582915206761798999888627207897388526506932886909096268288115846747964385 + (309176906161745541525619165343515412117575515085640325557985387434090806986882034970240083439470688 : Int) * 3) * (70110960433334654439613130853582915206761798999888627207897388526506932886909096268288115846747964385 : Int) = (23679497050606630354729996116537820481038175181715182728190448229603068435956580791066278699022125483 : Int) * 3 * 70110960433334654439613130853582915206761798999888627207897388526506932886909096268288115846747964385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082F04LogY ^ 2) * q11EdgeS002G007082F04LogH2)) = N3.frac (23679497050606630354729996116537820481038175181715182728190448229603068435956580791066278699022125483) (70110960433334654439613130853582915206761798999888627207897388526506932886909096268288115846747964385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70110960433334654439613130853582915206761798999888627207897388526506932886909096268288115846747964385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70110960433334654439613130853582915206761798999888627207897388526506932886909096268288115846747964385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23679497050606630354729996116537820481038175181715182728190448229603068435956580791066278699022125483 : Int) * 70110960433334654439613130853582915206761798999888627207897388526506932886909096268288115846747964385 = (23679497050606630354729996116537820481038175181715182728190448229603068435956580791066278699022125483 : Int) * 70110960433334654439613130853582915206761798999888627207897388526506932886909096268288115846747964385 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G007082F04LogY ^ 2) * q11EdgeS002G007082F04LogH2)) = q11EdgeS002G007082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F04LogY ^ 2) 1 4 q11EdgeS002G007082F04LogH2 q11EdgeS002G007082F04LogH1 q11EdgeS002G007082F04LogH2_exact hBridge32
theorem q11EdgeS002G007082F04LogH0_exact : hsum (q11EdgeS002G007082F04LogY ^ 2) 0 6 = q11EdgeS002G007082F04LogH0 := by
  have hBridge1 : q11EdgeS002G007082F04LogY = N3.frac (-282382810709) (1916640444843) := rfl
  have hInt2 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282382810709 : Int) * (-282382810709 : Int) * (3673510594807972925294649 : Int) = (79740051783914925082681 : Int) * 1916640444843 * 1916640444843 := rfl
  have hBridge6 : (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogY) = N3.frac (79740051783914925082681) (3673510594807972925294649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F04LogY ^ 2) = (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogY) := pow_two q11EdgeS002G007082F04LogY
  have hBridge8 : (q11EdgeS002G007082F04LogY ^ 2) = N3.frac (79740051783914925082681) (3673510594807972925294649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G007082F04LogH0 = N3.frac (259441560285049875069632942400539804523490169416006011260411005011446400019925427894763464839796866154924821951533099215135788) (257553355964017441627786762084305181669597873183101139767286943329974888000310573285883637796518139626022824258072717083075865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G007082F04LogH1 = N3.frac (23679497050606630354729996116537820481038175181715182728190448229603068435956580791066278699022125483) (70110960433334654439613130853582915206761798999888627207897388526506932886909096268288115846747964385) := rfl
  have hInt19 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70110960433334654439613130853582915206761798999888627207897388526506932886909096268288115846747964385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (257553355964017441627786762084305181669597873183101139767286943329974888000310573285883637796518139626022824258072717083075865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79740051783914925082681 : Int) * (23679497050606630354729996116537820481038175181715182728190448229603068435956580791066278699022125483 : Int) * (257553355964017441627786762084305181669597873183101139767286943329974888000310573285883637796518139626022824258072717083075865 : Int) = (1888204321032433441846180316234622853892296232904871493124061681471512019614854608879827043278726528901997693460382132059923 : Int) * 3673510594807972925294649 * 70110960433334654439613130853582915206761798999888627207897388526506932886909096268288115846747964385 := rfl
  have hBridge23 : ((q11EdgeS002G007082F04LogY ^ 2) * q11EdgeS002G007082F04LogH1) = N3.frac (1888204321032433441846180316234622853892296232904871493124061681471512019614854608879827043278726528901997693460382132059923) (257553355964017441627786762084305181669597873183101139767286943329974888000310573285883637796518139626022824258072717083075865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (257553355964017441627786762084305181669597873183101139767286943329974888000310573285883637796518139626022824258072717083075865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (257553355964017441627786762084305181669597873183101139767286943329974888000310573285883637796518139626022824258072717083075865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 257553355964017441627786762084305181669597873183101139767286943329974888000310573285883637796518139626022824258072717083075865 + (1888204321032433441846180316234622853892296232904871493124061681471512019614854608879827043278726528901997693460382132059923 : Int) * 1) * (257553355964017441627786762084305181669597873183101139767286943329974888000310573285883637796518139626022824258072717083075865 : Int) = (259441560285049875069632942400539804523490169416006011260411005011446400019925427894763464839796866154924821951533099215135788 : Int) * 1 * 257553355964017441627786762084305181669597873183101139767286943329974888000310573285883637796518139626022824258072717083075865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082F04LogY ^ 2) * q11EdgeS002G007082F04LogH1)) = N3.frac (259441560285049875069632942400539804523490169416006011260411005011446400019925427894763464839796866154924821951533099215135788) (257553355964017441627786762084305181669597873183101139767286943329974888000310573285883637796518139626022824258072717083075865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (257553355964017441627786762084305181669597873183101139767286943329974888000310573285883637796518139626022824258072717083075865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (257553355964017441627786762084305181669597873183101139767286943329974888000310573285883637796518139626022824258072717083075865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (259441560285049875069632942400539804523490169416006011260411005011446400019925427894763464839796866154924821951533099215135788 : Int) * 257553355964017441627786762084305181669597873183101139767286943329974888000310573285883637796518139626022824258072717083075865 = (259441560285049875069632942400539804523490169416006011260411005011446400019925427894763464839796866154924821951533099215135788 : Int) * 257553355964017441627786762084305181669597873183101139767286943329974888000310573285883637796518139626022824258072717083075865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G007082F04LogY ^ 2) * q11EdgeS002G007082F04LogH1)) = q11EdgeS002G007082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G007082F04LogY ^ 2) 0 5 q11EdgeS002G007082F04LogH1 q11EdgeS002G007082F04LogH0 q11EdgeS002G007082F04LogH1_exact hBridge32
theorem q11EdgeS002G007082F04LogP0_exact : (q11EdgeS002G007082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G007082F04LogP0 := by
  have hBridge1 : q11EdgeS002G007082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G007082F04LogP1_exact : (q11EdgeS002G007082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G007082F04LogP1 := by
  have hBridge1 : q11EdgeS002G007082F04LogP1 = N3.frac (79740051783914925082681) (3673510594807972925294649) := rfl
  have hBridge2 : q11EdgeS002G007082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082F04LogY = N3.frac (-282382810709) (1916640444843) := rfl
  have hInt4 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282382810709 : Int) * (-282382810709 : Int) * (3673510594807972925294649 : Int) = (79740051783914925082681 : Int) * 1916640444843 * 1916640444843 := rfl
  have hBridge8 : (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogY) = N3.frac (79740051783914925082681) (3673510594807972925294649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F04LogY ^ 2) = (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogY) := pow_two q11EdgeS002G007082F04LogY
  have hBridge10 : (q11EdgeS002G007082F04LogY ^ 2) = N3.frac (79740051783914925082681) (3673510594807972925294649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (79740051783914925082681 : Int) * (3673510594807972925294649 : Int) = (79740051783914925082681 : Int) * 1 * 3673510594807972925294649 := rfl
  have hBridge15 : (q11EdgeS002G007082F04LogP0 * (q11EdgeS002G007082F04LogY ^ 2)) = N3.frac (79740051783914925082681) (3673510594807972925294649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79740051783914925082681 : Int) * 3673510594807972925294649 = (79740051783914925082681 : Int) * 3673510594807972925294649 := rfl
  have hBridge19 : (q11EdgeS002G007082F04LogP0 * (q11EdgeS002G007082F04LogY ^ 2)) = q11EdgeS002G007082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F04LogY ^ 2) 0 q11EdgeS002G007082F04LogP0 q11EdgeS002G007082F04LogP1 q11EdgeS002G007082F04LogP0_exact hBridge19
theorem q11EdgeS002G007082F04LogP2_exact : (q11EdgeS002G007082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G007082F04LogP2 := by
  have hBridge1 : q11EdgeS002G007082F04LogP2 = N3.frac (6358475858501433826030934080847364834686147761) (13494680090166427038122947594032204453843468033201) := rfl
  have hBridge2 : q11EdgeS002G007082F04LogP1 = N3.frac (79740051783914925082681) (3673510594807972925294649) := rfl
  have hBridge3 : q11EdgeS002G007082F04LogY = N3.frac (-282382810709) (1916640444843) := rfl
  have hInt4 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282382810709 : Int) * (-282382810709 : Int) * (3673510594807972925294649 : Int) = (79740051783914925082681 : Int) * 1916640444843 * 1916640444843 := rfl
  have hBridge8 : (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogY) = N3.frac (79740051783914925082681) (3673510594807972925294649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F04LogY ^ 2) = (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogY) := pow_two q11EdgeS002G007082F04LogY
  have hBridge10 : (q11EdgeS002G007082F04LogY ^ 2) = N3.frac (79740051783914925082681) (3673510594807972925294649) := hBridge9.trans hBridge8
  have hInt11 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13494680090166427038122947594032204453843468033201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79740051783914925082681 : Int) * (79740051783914925082681 : Int) * (13494680090166427038122947594032204453843468033201 : Int) = (6358475858501433826030934080847364834686147761 : Int) * 3673510594807972925294649 * 3673510594807972925294649 := rfl
  have hBridge15 : (q11EdgeS002G007082F04LogP1 * (q11EdgeS002G007082F04LogY ^ 2)) = N3.frac (6358475858501433826030934080847364834686147761) (13494680090166427038122947594032204453843468033201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13494680090166427038122947594032204453843468033201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13494680090166427038122947594032204453843468033201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6358475858501433826030934080847364834686147761 : Int) * 13494680090166427038122947594032204453843468033201 = (6358475858501433826030934080847364834686147761 : Int) * 13494680090166427038122947594032204453843468033201 := rfl
  have hBridge19 : (q11EdgeS002G007082F04LogP1 * (q11EdgeS002G007082F04LogY ^ 2)) = q11EdgeS002G007082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F04LogY ^ 2) 1 q11EdgeS002G007082F04LogP1 q11EdgeS002G007082F04LogP2 q11EdgeS002G007082F04LogP1_exact hBridge19
theorem q11EdgeS002G007082F04LogP3_exact : (q11EdgeS002G007082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G007082F04LogP3 := by
  have hBridge1 : q11EdgeS002G007082F04LogP3 = N3.frac (507025194223677243118019063766666782970949593024845703499918308027241) (49572850284770581096039915645862846275895765000068146600443933095439641449) := rfl
  have hBridge2 : q11EdgeS002G007082F04LogP2 = N3.frac (6358475858501433826030934080847364834686147761) (13494680090166427038122947594032204453843468033201) := rfl
  have hBridge3 : q11EdgeS002G007082F04LogY = N3.frac (-282382810709) (1916640444843) := rfl
  have hInt4 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282382810709 : Int) * (-282382810709 : Int) * (3673510594807972925294649 : Int) = (79740051783914925082681 : Int) * 1916640444843 * 1916640444843 := rfl
  have hBridge8 : (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogY) = N3.frac (79740051783914925082681) (3673510594807972925294649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F04LogY ^ 2) = (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogY) := pow_two q11EdgeS002G007082F04LogY
  have hBridge10 : (q11EdgeS002G007082F04LogY ^ 2) = N3.frac (79740051783914925082681) (3673510594807972925294649) := hBridge9.trans hBridge8
  have hInt11 : (13494680090166427038122947594032204453843468033201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49572850284770581096039915645862846275895765000068146600443933095439641449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6358475858501433826030934080847364834686147761 : Int) * (79740051783914925082681 : Int) * (49572850284770581096039915645862846275895765000068146600443933095439641449 : Int) = (507025194223677243118019063766666782970949593024845703499918308027241 : Int) * 13494680090166427038122947594032204453843468033201 * 3673510594807972925294649 := rfl
  have hBridge15 : (q11EdgeS002G007082F04LogP2 * (q11EdgeS002G007082F04LogY ^ 2)) = N3.frac (507025194223677243118019063766666782970949593024845703499918308027241) (49572850284770581096039915645862846275895765000068146600443933095439641449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49572850284770581096039915645862846275895765000068146600443933095439641449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49572850284770581096039915645862846275895765000068146600443933095439641449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (507025194223677243118019063766666782970949593024845703499918308027241 : Int) * 49572850284770581096039915645862846275895765000068146600443933095439641449 = (507025194223677243118019063766666782970949593024845703499918308027241 : Int) * 49572850284770581096039915645862846275895765000068146600443933095439641449 := rfl
  have hBridge19 : (q11EdgeS002G007082F04LogP2 * (q11EdgeS002G007082F04LogY ^ 2)) = q11EdgeS002G007082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F04LogY ^ 2) 2 q11EdgeS002G007082F04LogP2 q11EdgeS002G007082F04LogP3 q11EdgeS002G007082F04LogP2_exact hBridge19
theorem q11EdgeS002G007082F04LogP4_exact : (q11EdgeS002G007082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G007082F04LogP4 := by
  have hBridge1 : q11EdgeS002G007082F04LogP4 = N3.frac (40430215243145545918655968510402800033567194950185444341887890474523872283669272097925313121) (182106390735934167375618521697617961576004672726983447293239970198719306199763886411137963238306401) := rfl
  have hBridge2 : q11EdgeS002G007082F04LogP3 = N3.frac (507025194223677243118019063766666782970949593024845703499918308027241) (49572850284770581096039915645862846275895765000068146600443933095439641449) := rfl
  have hBridge3 : q11EdgeS002G007082F04LogY = N3.frac (-282382810709) (1916640444843) := rfl
  have hInt4 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282382810709 : Int) * (-282382810709 : Int) * (3673510594807972925294649 : Int) = (79740051783914925082681 : Int) * 1916640444843 * 1916640444843 := rfl
  have hBridge8 : (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogY) = N3.frac (79740051783914925082681) (3673510594807972925294649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F04LogY ^ 2) = (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogY) := pow_two q11EdgeS002G007082F04LogY
  have hBridge10 : (q11EdgeS002G007082F04LogY ^ 2) = N3.frac (79740051783914925082681) (3673510594807972925294649) := hBridge9.trans hBridge8
  have hInt11 : (49572850284770581096039915645862846275895765000068146600443933095439641449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182106390735934167375618521697617961576004672726983447293239970198719306199763886411137963238306401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (507025194223677243118019063766666782970949593024845703499918308027241 : Int) * (79740051783914925082681 : Int) * (182106390735934167375618521697617961576004672726983447293239970198719306199763886411137963238306401 : Int) = (40430215243145545918655968510402800033567194950185444341887890474523872283669272097925313121 : Int) * 49572850284770581096039915645862846275895765000068146600443933095439641449 * 3673510594807972925294649 := rfl
  have hBridge15 : (q11EdgeS002G007082F04LogP3 * (q11EdgeS002G007082F04LogY ^ 2)) = N3.frac (40430215243145545918655968510402800033567194950185444341887890474523872283669272097925313121) (182106390735934167375618521697617961576004672726983447293239970198719306199763886411137963238306401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (182106390735934167375618521697617961576004672726983447293239970198719306199763886411137963238306401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (182106390735934167375618521697617961576004672726983447293239970198719306199763886411137963238306401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40430215243145545918655968510402800033567194950185444341887890474523872283669272097925313121 : Int) * 182106390735934167375618521697617961576004672726983447293239970198719306199763886411137963238306401 = (40430215243145545918655968510402800033567194950185444341887890474523872283669272097925313121 : Int) * 182106390735934167375618521697617961576004672726983447293239970198719306199763886411137963238306401 := rfl
  have hBridge19 : (q11EdgeS002G007082F04LogP3 * (q11EdgeS002G007082F04LogY ^ 2)) = q11EdgeS002G007082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F04LogY ^ 2) 3 q11EdgeS002G007082F04LogP3 q11EdgeS002G007082F04LogP4 q11EdgeS002G007082F04LogP3_exact hBridge19
theorem q11EdgeS002G007082F04LogP5_exact : (q11EdgeS002G007082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G007082F04LogP5 := by
  have hBridge1 : q11EdgeS002G007082F04LogP5 = N3.frac (3223907457123252385383576799899679842954616677767168812690172405759950519993502648507725908195282748178793739157401) (668969755750694653578666914504688783557397073202860103291654398259675033767040450093204254016930232794864478592396667748249) := rfl
  have hBridge2 : q11EdgeS002G007082F04LogP4 = N3.frac (40430215243145545918655968510402800033567194950185444341887890474523872283669272097925313121) (182106390735934167375618521697617961576004672726983447293239970198719306199763886411137963238306401) := rfl
  have hBridge3 : q11EdgeS002G007082F04LogY = N3.frac (-282382810709) (1916640444843) := rfl
  have hInt4 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282382810709 : Int) * (-282382810709 : Int) * (3673510594807972925294649 : Int) = (79740051783914925082681 : Int) * 1916640444843 * 1916640444843 := rfl
  have hBridge8 : (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogY) = N3.frac (79740051783914925082681) (3673510594807972925294649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F04LogY ^ 2) = (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogY) := pow_two q11EdgeS002G007082F04LogY
  have hBridge10 : (q11EdgeS002G007082F04LogY ^ 2) = N3.frac (79740051783914925082681) (3673510594807972925294649) := hBridge9.trans hBridge8
  have hInt11 : (182106390735934167375618521697617961576004672726983447293239970198719306199763886411137963238306401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (668969755750694653578666914504688783557397073202860103291654398259675033767040450093204254016930232794864478592396667748249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40430215243145545918655968510402800033567194950185444341887890474523872283669272097925313121 : Int) * (79740051783914925082681 : Int) * (668969755750694653578666914504688783557397073202860103291654398259675033767040450093204254016930232794864478592396667748249 : Int) = (3223907457123252385383576799899679842954616677767168812690172405759950519993502648507725908195282748178793739157401 : Int) * 182106390735934167375618521697617961576004672726983447293239970198719306199763886411137963238306401 * 3673510594807972925294649 := rfl
  have hBridge15 : (q11EdgeS002G007082F04LogP4 * (q11EdgeS002G007082F04LogY ^ 2)) = N3.frac (3223907457123252385383576799899679842954616677767168812690172405759950519993502648507725908195282748178793739157401) (668969755750694653578666914504688783557397073202860103291654398259675033767040450093204254016930232794864478592396667748249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (668969755750694653578666914504688783557397073202860103291654398259675033767040450093204254016930232794864478592396667748249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (668969755750694653578666914504688783557397073202860103291654398259675033767040450093204254016930232794864478592396667748249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3223907457123252385383576799899679842954616677767168812690172405759950519993502648507725908195282748178793739157401 : Int) * 668969755750694653578666914504688783557397073202860103291654398259675033767040450093204254016930232794864478592396667748249 = (3223907457123252385383576799899679842954616677767168812690172405759950519993502648507725908195282748178793739157401 : Int) * 668969755750694653578666914504688783557397073202860103291654398259675033767040450093204254016930232794864478592396667748249 := rfl
  have hBridge19 : (q11EdgeS002G007082F04LogP4 * (q11EdgeS002G007082F04LogY ^ 2)) = q11EdgeS002G007082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F04LogY ^ 2) 4 q11EdgeS002G007082F04LogP4 q11EdgeS002G007082F04LogP5 q11EdgeS002G007082F04LogP4_exact hBridge19
theorem q11EdgeS002G007082F04LogP6_exact : (q11EdgeS002G007082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G007082F04LogP6 := by
  have hBridge1 : q11EdgeS002G007082F04LogP6 = N3.frac (257074547577557631220629070492862599361870169576890147700453763630913982522175745425697235949331274023926416586759006291665413257198072081) (2457467485356278683267928522426270162566450105832754164550384190038121058366298044818958544616607730850835550857487420733163468603482993913678819601) := rfl
  have hBridge2 : q11EdgeS002G007082F04LogP5 = N3.frac (3223907457123252385383576799899679842954616677767168812690172405759950519993502648507725908195282748178793739157401) (668969755750694653578666914504688783557397073202860103291654398259675033767040450093204254016930232794864478592396667748249) := rfl
  have hBridge3 : q11EdgeS002G007082F04LogY = N3.frac (-282382810709) (1916640444843) := rfl
  have hInt4 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282382810709 : Int) * (-282382810709 : Int) * (3673510594807972925294649 : Int) = (79740051783914925082681 : Int) * 1916640444843 * 1916640444843 := rfl
  have hBridge8 : (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogY) = N3.frac (79740051783914925082681) (3673510594807972925294649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F04LogY ^ 2) = (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogY) := pow_two q11EdgeS002G007082F04LogY
  have hBridge10 : (q11EdgeS002G007082F04LogY ^ 2) = N3.frac (79740051783914925082681) (3673510594807972925294649) := hBridge9.trans hBridge8
  have hInt11 : (668969755750694653578666914504688783557397073202860103291654398259675033767040450093204254016930232794864478592396667748249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2457467485356278683267928522426270162566450105832754164550384190038121058366298044818958544616607730850835550857487420733163468603482993913678819601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3223907457123252385383576799899679842954616677767168812690172405759950519993502648507725908195282748178793739157401 : Int) * (79740051783914925082681 : Int) * (2457467485356278683267928522426270162566450105832754164550384190038121058366298044818958544616607730850835550857487420733163468603482993913678819601 : Int) = (257074547577557631220629070492862599361870169576890147700453763630913982522175745425697235949331274023926416586759006291665413257198072081 : Int) * 668969755750694653578666914504688783557397073202860103291654398259675033767040450093204254016930232794864478592396667748249 * 3673510594807972925294649 := rfl
  have hBridge15 : (q11EdgeS002G007082F04LogP5 * (q11EdgeS002G007082F04LogY ^ 2)) = N3.frac (257074547577557631220629070492862599361870169576890147700453763630913982522175745425697235949331274023926416586759006291665413257198072081) (2457467485356278683267928522426270162566450105832754164550384190038121058366298044818958544616607730850835550857487420733163468603482993913678819601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2457467485356278683267928522426270162566450105832754164550384190038121058366298044818958544616607730850835550857487420733163468603482993913678819601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2457467485356278683267928522426270162566450105832754164550384190038121058366298044818958544616607730850835550857487420733163468603482993913678819601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (257074547577557631220629070492862599361870169576890147700453763630913982522175745425697235949331274023926416586759006291665413257198072081 : Int) * 2457467485356278683267928522426270162566450105832754164550384190038121058366298044818958544616607730850835550857487420733163468603482993913678819601 = (257074547577557631220629070492862599361870169576890147700453763630913982522175745425697235949331274023926416586759006291665413257198072081 : Int) * 2457467485356278683267928522426270162566450105832754164550384190038121058366298044818958544616607730850835550857487420733163468603482993913678819601 := rfl
  have hBridge19 : (q11EdgeS002G007082F04LogP5 * (q11EdgeS002G007082F04LogY ^ 2)) = q11EdgeS002G007082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F04LogY ^ 2) 5 q11EdgeS002G007082F04LogP5 q11EdgeS002G007082F04LogP6 q11EdgeS002G007082F04LogP5_exact hBridge19
def q11EdgeS002G007082F04LogPositive : QI := ⟨((4246378174177 : Rat) / 1099511627776), ((4246378174249 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G007082F04LogPositive_exact : logPos q11EdgeS002G007082F04LogArgument q11EdgeS002G007082F04LogK = q11EdgeS002G007082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G007082F04LogArgument q11EdgeS002G007082F04LogK q11EdgeS002G007082F04LogDown q11EdgeS002G007082F04LogUp q11EdgeS002G007082F04LogY q11EdgeS002G007082F04LogH0 q11EdgeS002G007082F04LogP6 q11EdgeS002G007082F04LogPositive
    q11EdgeS002G007082F04LogDown_exact q11EdgeS002G007082F04LogUp_exact q11EdgeS002G007082F04LogY_exact q11EdgeS002G007082F04LogH0_exact q11EdgeS002G007082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F04LogDown = N3.frac (817128817067) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G007082F04LogUp = N3.frac (204282204267) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G007082F04LogY = N3.frac (-282382810709) (1916640444843) := rfl
  have hBridge7 : q11EdgeS002G007082F04LogH0 = N3.frac (259441560285049875069632942400539804523490169416006011260411005011446400019925427894763464839796866154924821951533099215135788) (257553355964017441627786762084305181669597873183101139767286943329974888000310573285883637796518139626022824258072717083075865) := rfl
  have hBridge8 : q11EdgeS002G007082F04LogP6 = N3.frac (257074547577557631220629070492862599361870169576890147700453763630913982522175745425697235949331274023926416586759006291665413257198072081) (2457467485356278683267928522426270162566450105832754164550384190038121058366298044818958544616607730850835550857487420733163468603482993913678819601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (817128817067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 817128817066 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G007082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1916640444843 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1916640444842 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-282382810709 : Int) * 1 < (0 : Int) * 1916640444843 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282382810708 rfl
  have hBridge16 : q11EdgeS002G007082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G007082F04LogY) = N3.frac (282382810709) (1916640444843) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-282382810709) (1916640444843))
  have hInt18 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (257553355964017441627786762084305181669597873183101139767286943329974888000310573285883637796518139626022824258072717083075865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (493637178745681916422892005710809289263787997106585668913833164563188801072934359904812367758653615449339171544863703903948211280317014195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-282382810709 : Int) * (259441560285049875069632942400539804523490169416006011260411005011446400019925427894763464839796866154924821951533099215135788 : Int) * (493637178745681916422892005710809289263787997106585668913833164563188801072934359904812367758653615449339171544863703903948211280317014195 : Int) = (-73261837008020850954412257368002331680176586454222366552554763333687719155126095933502819864185335465437544665265299128015805690535553692 : Int) * 1916640444843 * 257553355964017441627786762084305181669597873183101139767286943329974888000310573285883637796518139626022824258072717083075865 := rfl
  have hBridge22 : (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogH0) = N3.frac (-73261837008020850954412257368002331680176586454222366552554763333687719155126095933502819864185335465437544665265299128015805690535553692) (493637178745681916422892005710809289263787997106585668913833164563188801072934359904812367758653615449339171544863703903948211280317014195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (493637178745681916422892005710809289263787997106585668913833164563188801072934359904812367758653615449339171544863703903948211280317014195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (493637178745681916422892005710809289263787997106585668913833164563188801072934359904812367758653615449339171544863703903948211280317014195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-73261837008020850954412257368002331680176586454222366552554763333687719155126095933502819864185335465437544665265299128015805690535553692 : Int) * (493637178745681916422892005710809289263787997106585668913833164563188801072934359904812367758653615449339171544863703903948211280317014195 : Int) = (-146523674016041701908824514736004663360353172908444733105109526667375438310252191867005639728370670930875089330530598256031611381071107384 : Int) * 1 * 493637178745681916422892005710809289263787997106585668913833164563188801072934359904812367758653615449339171544863703903948211280317014195 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogH0)) = N3.frac (-146523674016041701908824514736004663360353172908444733105109526667375438310252191867005639728370670930875089330530598256031611381071107384) (493637178745681916422892005710809289263787997106585668913833164563188801072934359904812367758653615449339171544863703903948211280317014195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2457467485356278683267928522426270162566450105832754164550384190038121058366298044818958544616607730850835550857487420733163468603482993913678819601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4710081574320466563841720824178214146050658857390654370903709175081218594435067451460929856353950904143578265073733640171287131666816509433898834342687787767643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (282382810709 : Int) * (257074547577557631220629070492862599361870169576890147700453763630913982522175745425697235949331274023926416586759006291665413257198072081 : Int) * (4710081574320466563841720824178214146050658857390654370903709175081218594435067451460929856353950904143578265073733640171287131666816509433898834342687787767643 : Int) = (72593433306695271073513327428888636731148688287864701198984286768795011667220887915375635203424523067832222031963446349460294436169622320168760715429 : Int) * 1916640444843 * 2457467485356278683267928522426270162566450105832754164550384190038121058366298044818958544616607730850835550857487420733163468603482993913678819601 := rfl
  have hBridge32 : ((-q11EdgeS002G007082F04LogY) * q11EdgeS002G007082F04LogP6) = N3.frac (72593433306695271073513327428888636731148688287864701198984286768795011667220887915375635203424523067832222031963446349460294436169622320168760715429) (4710081574320466563841720824178214146050658857390654370903709175081218594435067451460929856353950904143578265073733640171287131666816509433898834342687787767643) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1916640444843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-282382810709 : Int) * (-282382810709 : Int) * (3673510594807972925294649 : Int) = (79740051783914925082681 : Int) * 1916640444843 * 1916640444843 := rfl
  have hBridge37 : (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogY) = N3.frac (79740051783914925082681) (3673510594807972925294649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G007082F04LogY ^ 2) = (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogY) := pow_two q11EdgeS002G007082F04LogY
  have hBridge39 : (q11EdgeS002G007082F04LogY ^ 2) = N3.frac (79740051783914925082681) (3673510594807972925294649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3673510594807972925294649 - (79740051783914925082681 : Int) * 1) * (3673510594807972925294649 : Int) = (3593770543024058000211968 : Int) * 1 * 3673510594807972925294649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G007082F04LogY ^ 2)) = N3.frac (3593770543024058000211968) (3673510594807972925294649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4710081574320466563841720824178214146050658857390654370903709175081218594435067451460929856353950904143578265073733640171287131666816509433898834342687787767643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3673510594807972925294649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4607840914072034501400717200112625560469313462717490502102704634330070453986459432729396441063766293210716312112990839970065037920224563563111218340700121726976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3593770543024058000211968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (72593433306695271073513327428888636731148688287864701198984286768795011667220887915375635203424523067832222031963446349460294436169622320168760715429 : Int) * 3673510594807972925294649 * (4607840914072034501400717200112625560469313462717490502102704634330070453986459432729396441063766293210716312112990839970065037920224563563111218340700121726976 : Int) = (72593433306695271073513327428888636731148688287864701198984286768795011667220887915375635203424523067832222031963446349460294436169622320168760715429 : Int) * 4710081574320466563841720824178214146050658857390654370903709175081218594435067451460929856353950904143578265073733640171287131666816509433898834342687787767643 * (3593770543024058000211968 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G007082F04LogY) * q11EdgeS002G007082F04LogP6) / ((1 : Rat) - (q11EdgeS002G007082F04LogY ^ 2))) = N3.frac (72593433306695271073513327428888636731148688287864701198984286768795011667220887915375635203424523067832222031963446349460294436169622320168760715429) (4607840914072034501400717200112625560469313462717490502102704634330070453986459432729396441063766293210716312112990839970065037920224563563111218340700121726976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4607840914072034501400717200112625560469313462717490502102704634330070453986459432729396441063766293210716312112990839970065037920224563563111218340700121726976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2303920457036017250700358600056312780234656731358745251051352317165035226993229716364698220531883146605358156056495419985032518960112281781555609170350060863488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (72593433306695271073513327428888636731148688287864701198984286768795011667220887915375635203424523067832222031963446349460294436169622320168760715429 : Int) * (2303920457036017250700358600056312780234656731358745251051352317165035226993229716364698220531883146605358156056495419985032518960112281781555609170350060863488 : Int) = (72593433306695271073513327428888636731148688287864701198984286768795011667220887915375635203424523067832222031963446349460294436169622320168760715429 : Int) * 1 * 4607840914072034501400717200112625560469313462717490502102704634330070453986459432729396441063766293210716312112990839970065037920224563563111218340700121726976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G007082F04LogY) * q11EdgeS002G007082F04LogP6) / ((1 : Rat) - (q11EdgeS002G007082F04LogY ^ 2)))) = N3.frac (72593433306695271073513327428888636731148688287864701198984286768795011667220887915375635203424523067832222031963446349460294436169622320168760715429) (2303920457036017250700358600056312780234656731358745251051352317165035226993229716364698220531883146605358156056495419985032518960112281781555609170350060863488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G007082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G007082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G007082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G007082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((204282204267 : Int) * 1099511627776 - (817128817067 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G007082F04LogUp - q11EdgeS002G007082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (817128817067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (817128817067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (817128817067 : Int) = (1 : Int) * 1099511627776 * (817128817067 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G007082F04LogUp - q11EdgeS002G007082F04LogDown) / q11EdgeS002G007082F04LogDown) = N3.frac (1) (817128817067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (493637178745681916422892005710809289263787997106585668913833164563188801072934359904812367758653615449339171544863703903948211280317014195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2303920457036017250700358600056312780234656731358745251051352317165035226993229716364698220531883146605358156056495419985032518960112281781555609170350060863488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (887009375958866641519638061021680420390342841573116921654770642108538562392393440800408814904775011443062890081750736694237519799643228485898909530584773432442880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-146523674016041701908824514736004663360353172908444733105109526667375438310252191867005639728370670930875089330530598256031611381071107384 : Int) * 2303920457036017250700358600056312780234656731358745251051352317165035226993229716364698220531883146605358156056495419985032518960112281781555609170350060863488 - (72593433306695271073513327428888636731148688287864701198984286768795011667220887915375635203424523067832222031963446349460294436169622320168760715429 : Int) * 493637178745681916422892005710809289263787997106585668913833164563188801072934359904812367758653615449339171544863703903948211280317014195) * (887009375958866641519638061021680420390342841573116921654770642108538562392393440800408814904775011443062890081750736694237519799643228485898909530584773432442880 : Int) = (-263286231795203594003106016469741535230520696044311810437647032196602324156228877730043704752606117984706380526991766406147533407629419289299958000598549120426021 : Int) * 493637178745681916422892005710809289263787997106585668913833164563188801072934359904812367758653615449339171544863703903948211280317014195 * 2303920457036017250700358600056312780234656731358745251051352317165035226993229716364698220531883146605358156056495419985032518960112281781555609170350060863488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082F04LogY) * q11EdgeS002G007082F04LogP6) / ((1 : Rat) - (q11EdgeS002G007082F04LogY ^ 2))))) = N3.frac (-263286231795203594003106016469741535230520696044311810437647032196602324156228877730043704752606117984706380526991766406147533407629419289299958000598549120426021) (887009375958866641519638061021680420390342841573116921654770642108538562392393440800408814904775011443062890081750736694237519799643228485898909530584773432442880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G007082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (887009375958866641519638061021680420390342841573116921654770642108538562392393440800408814904775011443062890081750736694237519799643228485898909530584773432442880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (84591806026350654746974760152977029837641033322631542363621772967199188460578292923012620439984799522692002304244111699508430461849520538892641976412274688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-263286231795203594003106016469741535230520696044311810437647032196602324156228877730043704752606117984706380526991766406147533407629419289299958000598549120426021 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 887009375958866641519638061021680420390342841573116921654770642108538562392393440800408814904775011443062890081750736694237519799643228485898909530584773432442880) * (84591806026350654746974760152977029837641033322631542363621772967199188460578292923012620439984799522692002304244111699508430461849520538892641976412274688000000000000000000000 : Int) = (326698499361185655045676057733483581281850029374867600245884321870797042427332009469668274163706932480272808785384615249552639130421346298970259090526024582320335655778772118251 : Int) * 887009375958866641519638061021680420390342841573116921654770642108538562392393440800408814904775011443062890081750736694237519799643228485898909530584773432442880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082F04LogY) * q11EdgeS002G007082F04LogP6) / ((1 : Rat) - (q11EdgeS002G007082F04LogY ^ 2))))) + ((q11EdgeS002G007082F04LogK : Rat) * L2.lo)) = N3.frac (326698499361185655045676057733483581281850029374867600245884321870797042427332009469668274163706932480272808785384615249552639130421346298970259090526024582320335655778772118251) (84591806026350654746974760152977029837641033322631542363621772967199188460578292923012620439984799522692002304244111699508430461849520538892641976412274688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (493637178745681916422892005710809289263787997106585668913833164563188801072934359904812367758653615449339171544863703903948211280317014195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2303920457036017250700358600056312780234656731358745251051352317165035226993229716364698220531883146605358156056495419985032518960112281781555609170350060863488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (295669791986288880506546020340560140130114280524372307218256880702846187464131146933469604968258337147687630027250245564745839933214409495299636510194924477480960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-146523674016041701908824514736004663360353172908444733105109526667375438310252191867005639728370670930875089330530598256031611381071107384 : Int) * 2303920457036017250700358600056312780234656731358745251051352317165035226993229716364698220531883146605358156056495419985032518960112281781555609170350060863488 + (72593433306695271073513327428888636731148688287864701198984286768795011667220887915375635203424523067832222031963446349460294436169622320168760715429 : Int) * 493637178745681916422892005710809289263787997106585668913833164563188801072934359904812367758653615449339171544863703903948211280317014195) * (295669791986288880506546020340560140130114280524372307218256880702846187464131146933469604968258337147687630027250245564745839933214409495299636510194924477480960 : Int) = (-87762077246435550118983552581045424370092148587109106818663737424461474448085572915427873685922292959356499254920318480511893239514997524483116271356201123181897 : Int) * 493637178745681916422892005710809289263787997106585668913833164563188801072934359904812367758653615449339171544863703903948211280317014195 * 2303920457036017250700358600056312780234656731358745251051352317165035226993229716364698220531883146605358156056495419985032518960112281781555609170350060863488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082F04LogY) * q11EdgeS002G007082F04LogP6) / ((1 : Rat) - (q11EdgeS002G007082F04LogY ^ 2))))) = N3.frac (-87762077246435550118983552581045424370092148587109106818663737424461474448085572915427873685922292959356499254920318480511893239514997524483116271356201123181897) (295669791986288880506546020340560140130114280524372307218256880702846187464131146933469604968258337147687630027250245564745839933214409495299636510194924477480960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (295669791986288880506546020340560140130114280524372307218256880702846187464131146933469604968258337147687630027250245564745839933214409495299636510194924477480960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (817128817067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (295669791986288880506546020340560140130114280524372307218256880702846187464131146933469604968258337147687630027250245564745839933214409495299636510194924477480960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-87762077246435550118983552581045424370092148587109106818663737424461474448085572915427873685922292959356499254920318480511893239514997524483116271356201123181897 : Int) * 817128817067 + (1 : Int) * 295669791986288880506546020340560140130114280524372307218256880702846187464131146933469604968258337147687630027250245564745839933214409495299636510194924477480960) * (295669791986288880506546020340560140130114280524372307218256880702846187464131146933469604968258337147687630027250245564745839933214409495299636510194924477480960 : Int) = (-87762077246073710240361274585140583585833115647404620697763448899796779444983862916309929743685132376096383269965084844399351645054003801991099654484966090995017 : Int) * 295669791986288880506546020340560140130114280524372307218256880702846187464131146933469604968258337147687630027250245564745839933214409495299636510194924477480960 * 817128817067 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082F04LogY) * q11EdgeS002G007082F04LogP6) / ((1 : Rat) - (q11EdgeS002G007082F04LogY ^ 2))))) + ((q11EdgeS002G007082F04LogUp - q11EdgeS002G007082F04LogDown) / q11EdgeS002G007082F04LogDown)) = N3.frac (-87762077246073710240361274585140583585833115647404620697763448899796779444983862916309929743685132376096383269965084844399351645054003801991099654484966090995017) (295669791986288880506546020340560140130114280524372307218256880702846187464131146933469604968258337147687630027250245564745839933214409495299636510194924477480960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G007082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (295669791986288880506546020340560140130114280524372307218256880702846187464131146933469604968258337147687630027250245564745839933214409495299636510194924477480960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (28197268675450218248991586717659009945880344440877180787873924322399729486859430974337540146661599840897334101414703899836143487283173512964213992137424896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-87762077246073710240361274585140583585833115647404620697763448899796779444983862916309929743685132376096383269965084844399351645054003801991099654484966090995017 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 295669791986288880506546020340560140130114280524372307218256880702846187464131146933469604968258337147687630027250245564745839933214409495299636510194924477480960) * (28197268675450218248991586717659009945880344440877180787873924322399729486859430974337540146661599840897334101414703899836143487283173512964213992137424896000000000000000000000 : Int) = (108899499788873308739315428037946249058536241578612000745804555557460132692782936237666891396545940584359648738096864863737644739188030512217918018246195403501753688275729057543 : Int) * 295669791986288880506546020340560140130114280524372307218256880702846187464131146933469604968258337147687630027250245564745839933214409495299636510194924477480960 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082F04LogY) * q11EdgeS002G007082F04LogP6) / ((1 : Rat) - (q11EdgeS002G007082F04LogY ^ 2))))) + ((q11EdgeS002G007082F04LogUp - q11EdgeS002G007082F04LogDown) / q11EdgeS002G007082F04LogDown)) + ((q11EdgeS002G007082F04LogK : Rat) * L2.hi)) = N3.frac (108899499788873308739315428037946249058536241578612000745804555557460132692782936237666891396545940584359648738096864863737644739188030512217918018246195403501753688275729057543) (28197268675450218248991586717659009945880344440877180787873924322399729486859430974337540146661599840897334101414703899836143487283173512964213992137424896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (84591806026350654746974760152977029837641033322631542363621772967199188460578292923012620439984799522692002304244111699508430461849520538892641976412274688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4246378174177 : Int) * 84591806026350654746974760152977029837641033322631542363621772967199188460578292923012620439984799522692002304244111699508430461849520538892641976412274688000000000000000000000 ≤ (326698499361185655045676057733483581281850029374867600245884321870797042427332009469668274163706932480272808785384615249552639130421346298970259090526024582320335655778772118251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83896877784929936231992461194348613382346215889477267299068073095773080802199014211091030798235171553443854601241293078751749452384572019426937956390436176010152684720568139776 rfl
  have hInt115 : (326698499361185655045676057733483581281850029374867600245884321870797042427332009469668274163706932480272808785384615249552639130421346298970259090526024582320335655778772118251 : Int) * 1099511627776 < ((4246378174177 : Int)+1) * 84591806026350654746974760152977029837641033322631542363621772967199188460578292923012620439984799522692002304244111699508430461849520538892641976412274688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 694928241420718514982298958628416455294817433154275064553699871426107658379278711921589641749627969248147703002818620756681009464948519465704020021838511989847315279431860223 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082F04LogY) * q11EdgeS002G007082F04LogP6) / ((1 : Rat) - (q11EdgeS002G007082F04LogY ^ 2))))) + ((q11EdgeS002G007082F04LogK : Rat) * L2.lo))) = N3.frac (4246378174177) 1099511627776 := root129_rdn_cert (4246378174177 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (28197268675450218248991586717659009945880344440877180787873924322399729486859430974337540146661599840897334101414703899836143487283173512964213992137424896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4246378174249 : Int)-1) * 28197268675450218248991586717659009945880344440877180787873924322399729486859430974337540146661599840897334101414703899836143487283173512964213992137424896000000000000000000000 < (108899499788873308739315428037946249058536241578612000745804555557460132692782936237666891396545940584359648738096864863737644739188030512217918018246195403501753688275729057543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17640997437687256667036483730040170067433473130195941980533768807479941886317494609750551193869167060628170602749754702156257271906725782700619834481050058658542772246301114367 rfl
  have hInt119 : (108899499788873308739315428037946249058536241578612000745804555557460132692782936237666891396545940584359648738096864863737644739188030512217918018246195403501753688275729057543 : Int) * 1099511627776 ≤ (4246378174249 : Int) * 28197268675450218248991586717659009945880344440877180787873924322399729486859430974337540146661599840897334101414703899836143487283173512964213992137424896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10556271237762961581955102987618839878446871310681238807340155514919787600541936364586988952792432780269163498664949197679886215376447730263594157656374837341457227753698885632 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082F04LogY) * q11EdgeS002G007082F04LogP6) / ((1 : Rat) - (q11EdgeS002G007082F04LogY ^ 2))))) + ((q11EdgeS002G007082F04LogUp - q11EdgeS002G007082F04LogDown) / q11EdgeS002G007082F04LogDown)) + ((q11EdgeS002G007082F04LogK : Rat) * L2.hi))) = N3.frac (4246378174249) 1099511627776 := root129_rup_cert (4246378174249 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G007082F04LogPositive.lo = N3.frac (4246378174177) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G007082F04LogPositive.hi = N3.frac (4246378174249) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4246378174177 : Int) * 1099511627776 = (4246378174177 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G007082F04LogY) * q11EdgeS002G007082F04LogP6) / ((1 : Rat) - (q11EdgeS002G007082F04LogY ^ 2))))) + ((q11EdgeS002G007082F04LogK : Rat) * L2.lo))) = q11EdgeS002G007082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4246378174249 : Int) * 1099511627776 = (4246378174249 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G007082F04LogY * q11EdgeS002G007082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G007082F04LogY) * q11EdgeS002G007082F04LogP6) / ((1 : Rat) - (q11EdgeS002G007082F04LogY ^ 2))))) + ((q11EdgeS002G007082F04LogUp - q11EdgeS002G007082F04LogDown) / q11EdgeS002G007082F04LogDown)) + ((q11EdgeS002G007082F04LogK : Rat) * L2.hi))) = q11EdgeS002G007082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G007082F04LogValue : QI := ⟨((4246378174177 : Rat) / 1099511627776), ((4246378174249 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G007082F04LogValue_exact : logI q11EdgeS002G007082F04LogArgument = q11EdgeS002G007082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G007082F04LogArgument q11EdgeS002G007082F04LogK q11EdgeS002G007082F04LogPositive q11EdgeS002G007082F04LogValue q11EdgeS002G007082F04LogK_exact q11EdgeS002G007082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F04LogArgument = N3.frac (74990412618018004693502178446176827629933801) (1576649179323759456492209704392870025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1576649179323759456492209704392870025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576649179323759456492209704392870024999999 rfl
  have hInt7 : (0 : Int) * 1576649179323759456492209704392870025000000 < (74990412618018004693502178446176827629933801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74990412618018004693502178446176827629933800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G007082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082F04LogPositive.lo = N3.frac (4246378174177) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G007082F04LogPositive.hi = N3.frac (4246378174249) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G007082F04LogValue.lo = N3.frac (4246378174177) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G007082F04LogValue.hi = N3.frac (4246378174249) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4246378174177 : Int) * 1099511627776 = (4246378174177 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G007082F04LogPositive.lo = q11EdgeS002G007082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4246378174249 : Int) * 1099511627776 = (4246378174249 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G007082F04LogPositive.hi = q11EdgeS002G007082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G007082F04AtanMagnitude : Rat := ((8657562958098050994349 : Rat) / 192396061775000000000)
def q11EdgeS002G007082F04AtanReduced : Rat := ((192396061775000000000 : Rat) / 8657562958098050994349)
def q11EdgeS002G007082F04AtanRatio : Rat := ((192396061775000000000 : Rat) / 8657562958098050994349)
def q11EdgeS002G007082F04AtanDown : Rat := ((24434325003 : Rat) / 1099511627776)
def q11EdgeS002G007082F04AtanUp : Rat := ((6108581251 : Rat) / 274877906944)
def q11EdgeS002G007082F04AtanIndex : Nat := 0
theorem q11EdgeS002G007082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G007082F04AtanArgument = q11EdgeS002G007082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G007082F04AtanArgument = N3.frac (8657562958098050994349) (192396061775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt5 : (0 : Int) * 192396061775000000000 ≤ (8657562958098050994349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8657562958098050994349 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G007082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G007082F04AtanMagnitude = N3.frac (8657562958098050994349) (192396061775000000000) := rfl
  have hInt8 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8657562958098050994349 : Int) * 192396061775000000000 = (8657562958098050994349 : Int) * 192396061775000000000 := rfl
  have hBridge11 : q11EdgeS002G007082F04AtanArgument = q11EdgeS002G007082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G007082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G007082F04AtanMagnitude = q11EdgeS002G007082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G007082F04AtanMagnitude = N3.frac (8657562958098050994349) (192396061775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt5 : (1 : Int) * 192396061775000000000 < (8657562958098050994349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8465166896323050994348 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G007082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (192396061775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8657562958098050994349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8657562958098050994349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 192396061775000000000 * (8657562958098050994349 : Int) = (192396061775000000000 : Int) * 1 * (8657562958098050994349 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G007082F04AtanMagnitude) = N3.frac (192396061775000000000) (8657562958098050994349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G007082F04AtanReduced = N3.frac (192396061775000000000) (8657562958098050994349) := rfl
  have hInt14 : (8657562958098050994349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8657562958098050994349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (192396061775000000000 : Int) * 8657562958098050994349 = (192396061775000000000 : Int) * 8657562958098050994349 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G007082F04AtanMagnitude) = q11EdgeS002G007082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G007082F04AtanIndex_exact : atIdx q11EdgeS002G007082F04AtanReduced = q11EdgeS002G007082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G007082F04AtanReduced = N3.frac (192396061775000000000) (8657562958098050994349) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8657562958098050994349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8657562958098050994348 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (192396061775000000000 : Int) * 8 < (1 : Int) * 8657562958098050994349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7118394463898050994348 rfl
  have hBridge13 : q11EdgeS002G007082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G007082F04AtanIndex]
theorem q11EdgeS002G007082F04AtanRatio_exact : (q11EdgeS002G007082F04AtanReduced - (q11EdgeS002G007082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G007082F04AtanReduced * ((q11EdgeS002G007082F04AtanIndex : Rat) / 4)) = q11EdgeS002G007082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G007082F04AtanReduced = N3.frac (192396061775000000000) (8657562958098050994349) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G007082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G007082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G007082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G007082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8657562958098050994349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8657562958098050994349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((192396061775000000000 : Int) * 1 - (0 : Int) * 8657562958098050994349) * (8657562958098050994349 : Int) = (192396061775000000000 : Int) * 8657562958098050994349 * 1 := rfl
  have hBridge16 : (q11EdgeS002G007082F04AtanReduced - ((q11EdgeS002G007082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (192396061775000000000) (8657562958098050994349) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8657562958098050994349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192396061775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8657562958098050994349 * 1 := rfl
  have hBridge22 : (q11EdgeS002G007082F04AtanReduced * ((q11EdgeS002G007082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G007082F04AtanReduced * ((q11EdgeS002G007082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8657562958098050994349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8657562958098050994349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (192396061775000000000 : Int) * 1 * (8657562958098050994349 : Int) = (192396061775000000000 : Int) * 8657562958098050994349 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082F04AtanReduced - ((q11EdgeS002G007082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082F04AtanReduced * ((q11EdgeS002G007082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (192396061775000000000) (8657562958098050994349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G007082F04AtanRatio = N3.frac (192396061775000000000) (8657562958098050994349) := rfl
  have hInt35 : (8657562958098050994349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8657562958098050994349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (192396061775000000000 : Int) * 8657562958098050994349 = (192396061775000000000 : Int) * 8657562958098050994349 := rfl
  have hBridge38 : ((q11EdgeS002G007082F04AtanReduced - ((q11EdgeS002G007082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G007082F04AtanReduced * ((q11EdgeS002G007082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G007082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G007082F04AtanDown_exact : rdn q11EdgeS002G007082F04AtanRatio = q11EdgeS002G007082F04AtanDown := by
  have hBridge1 : q11EdgeS002G007082F04AtanRatio = N3.frac (192396061775000000000) (8657562958098050994349) := rfl
  have hInt2 : 0 < (8657562958098050994349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (24434325003 : Int) * 8657562958098050994349 ≤ (192396061775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7820253125609217591953 rfl
  have hInt4 : (192396061775000000000 : Int) * 1099511627776 < ((24434325003 : Int)+1) * 8657562958098050994349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 837309832488833402395 rfl
  have hBridge5 : (rdn q11EdgeS002G007082F04AtanRatio) = N3.frac (24434325003) 1099511627776 := root129_rdn_cert (24434325003 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082F04AtanDown = N3.frac (24434325003) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24434325003 : Int) * 1099511627776 = (24434325003 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G007082F04AtanRatio) = q11EdgeS002G007082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G007082F04AtanUp_exact : rup q11EdgeS002G007082F04AtanRatio = q11EdgeS002G007082F04AtanUp := by
  have hBridge1 : q11EdgeS002G007082F04AtanRatio = N3.frac (192396061775000000000) (8657562958098050994349) := rfl
  have hInt2 : 0 < (8657562958098050994349 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((24434325004 : Int)-1) * 8657562958098050994349 < (192396061775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7820253125609217591952 rfl
  have hInt4 : (192396061775000000000 : Int) * 1099511627776 ≤ (24434325004 : Int) * 8657562958098050994349 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 837309832488833402396 rfl
  have hBridge5 : (rup q11EdgeS002G007082F04AtanRatio) = N3.frac (24434325004) 1099511627776 := root129_rup_cert (24434325004 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G007082F04AtanUp = N3.frac (6108581251) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24434325004 : Int) * 274877906944 = (6108581251 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G007082F04AtanRatio) = q11EdgeS002G007082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G007082F04AtanH0 : Rat := ((90363872087304332903609897294228304977248203691032976071958201632089779211176674723218286774146441227558369953767230717727 : Rat) / (35 * 2 ^ 400))
def q11EdgeS002G007082F04AtanH1 : Rat := ((74737401762333858565332196461813883267296484229413494702201876996989624203595908179284228310466811 : Rat) / (105 * 2 ^ 320))
def q11EdgeS002G007082F04AtanH2 : Rat := ((12363568281388990154731000773646282909625674719812205465696859265181643087 : Rat) / (35 * 2 ^ 240))
def q11EdgeS002G007082F04AtanH3 : Rat := ((1460940485534551447595550359623352295361302154341 : Rat) / (7 * 2 ^ 160))
def q11EdgeS002G007082F04AtanH4 : Rat := ((1208437335419613713019805 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G007082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G007082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G007082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G007082F04AtanP1 : Rat := ((597036238352230950009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G007082F04AtanP2 : Rat := ((356452269905781926725145494428242657100081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G007082F04AtanP3 : Rat := ((212814922376662177642150574968468380677362277126017959620850729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G007082F04AtanP4 : Rat := ((127058220720984407821180600470064747284533458644096388324825461730165555720450206561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G007082F04AtanP5 : Rat := ((75858362150984016293220989311759221030710549635771611765397499557010062968845257495765958204161314809049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G007082F04AtanP6 : Rat := ((45290191186184748052403233114466498257845694520166342378115845452003037425541294874502684632125579092102230809939849699831441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G007082F04AtanH6_exact : hsum (-q11EdgeS002G007082F04AtanDown ^ 2) 6 0 = q11EdgeS002G007082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G007082F04AtanDown = N3.frac (24434325003) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24434325003 : Int) * (24434325003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (597036238352230950009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanDown) = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F04AtanDown ^ 2) = (q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanDown) := pow_two q11EdgeS002G007082F04AtanDown
  have hBridge8 : (q11EdgeS002G007082F04AtanDown ^ 2) = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F04AtanDown ^ 2)) = N3.frac (-597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G007082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G007082F04AtanH5_exact : hsum (-q11EdgeS002G007082F04AtanDown ^ 2) 5 1 = q11EdgeS002G007082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G007082F04AtanDown = N3.frac (24434325003) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24434325003 : Int) * (24434325003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (597036238352230950009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanDown) = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F04AtanDown ^ 2) = (q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanDown) := pow_two q11EdgeS002G007082F04AtanDown
  have hBridge8 : (q11EdgeS002G007082F04AtanDown ^ 2) = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F04AtanDown ^ 2)) = N3.frac (-597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-597036238352230950009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F04AtanDown ^ 2)) * q11EdgeS002G007082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082F04AtanDown ^ 2)) * q11EdgeS002G007082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G007082F04AtanDown ^ 2)) * q11EdgeS002G007082F04AtanH6)) = q11EdgeS002G007082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F04AtanDown ^ 2) 5 0 q11EdgeS002G007082F04AtanH6 q11EdgeS002G007082F04AtanH5 q11EdgeS002G007082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b5e5c0db4d84b7b1 : q11EdgeS002G007082F04AtanH4 = N3.frac (1208437335419613713019805) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G007082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F04AtanH4_exact : hsum (-q11EdgeS002G007082F04AtanDown ^ 2) 4 2 = q11EdgeS002G007082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G007082F04AtanDown = N3.frac (24434325003) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24434325003 : Int) * (24434325003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (597036238352230950009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanDown) = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F04AtanDown ^ 2) = (q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanDown) := pow_two q11EdgeS002G007082F04AtanDown
  have hBridge8 : (q11EdgeS002G007082F04AtanDown ^ 2) = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F04AtanDown ^ 2)) = N3.frac (-597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F04AtanH4 = N3.frac (1208437335419613713019805) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b5e5c0db4d84b7b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-597036238352230950009 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-54276021668384631819 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F04AtanDown ^ 2)) * q11EdgeS002G007082F04AtanH5) = N3.frac (-54276021668384631819) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-54276021668384631819 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208437335419613713019805 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082F04AtanDown ^ 2)) * q11EdgeS002G007082F04AtanH5)) = N3.frac (1208437335419613713019805) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208437335419613713019805 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208437335419613713019805 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G007082F04AtanDown ^ 2)) * q11EdgeS002G007082F04AtanH5)) = q11EdgeS002G007082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F04AtanDown ^ 2) 4 1 q11EdgeS002G007082F04AtanH5 q11EdgeS002G007082F04AtanH4 q11EdgeS002G007082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_22a23985b45dc122 : q11EdgeS002G007082F04AtanH3 = N3.frac (1460940485534551447595550359623352295361302154341) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G007082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F04AtanH3_exact : hsum (-q11EdgeS002G007082F04AtanDown ^ 2) 3 3 = q11EdgeS002G007082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G007082F04AtanDown = N3.frac (24434325003) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24434325003 : Int) * (24434325003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (597036238352230950009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanDown) = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F04AtanDown ^ 2) = (q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanDown) := pow_two q11EdgeS002G007082F04AtanDown
  have hBridge8 : (q11EdgeS002G007082F04AtanDown ^ 2) = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F04AtanDown ^ 2)) = N3.frac (-597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F04AtanH3 = N3.frac (1460940485534551447595550359623352295361302154341) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_22a23985b45dc122
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F04AtanH4 = N3.frac (1208437335419613713019805) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b5e5c0db4d84b7b1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-597036238352230950009 : Int) * (1208437335419613713019805 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-80164542335924372590639013275817756375769805 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F04AtanDown ^ 2)) * q11EdgeS002G007082F04AtanH4) = N3.frac (-80164542335924372590639013275817756375769805) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-80164542335924372590639013275817756375769805 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1460940485534551447595550359623352295361302154341 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082F04AtanDown ^ 2)) * q11EdgeS002G007082F04AtanH4)) = N3.frac (1460940485534551447595550359623352295361302154341) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1460940485534551447595550359623352295361302154341 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1460940485534551447595550359623352295361302154341 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G007082F04AtanDown ^ 2)) * q11EdgeS002G007082F04AtanH4)) = q11EdgeS002G007082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F04AtanDown ^ 2) 3 2 q11EdgeS002G007082F04AtanH4 q11EdgeS002G007082F04AtanH3 q11EdgeS002G007082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dad93a0f13b6e752 : q11EdgeS002G007082F04AtanH2 = N3.frac (12363568281388990154731000773646282909625674719812205465696859265181643087) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G007082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F04AtanH2_exact : hsum (-q11EdgeS002G007082F04AtanDown ^ 2) 2 4 = q11EdgeS002G007082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G007082F04AtanDown = N3.frac (24434325003) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24434325003 : Int) * (24434325003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (597036238352230950009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanDown) = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F04AtanDown ^ 2) = (q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanDown) := pow_two q11EdgeS002G007082F04AtanDown
  have hBridge8 : (q11EdgeS002G007082F04AtanDown ^ 2) = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F04AtanDown ^ 2)) = N3.frac (-597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F04AtanH2 = N3.frac (12363568281388990154731000773646282909625674719812205465696859265181643087) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dad93a0f13b6e752
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F04AtanH3 = N3.frac (1460940485534551447595550359623352295361302154341) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_22a23985b45dc122
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-597036238352230950009 : Int) * (1460940485534551447595550359623352295361302154341 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-872234411940030470416346310829340233342511663425448230876828773339069 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F04AtanDown ^ 2)) * q11EdgeS002G007082F04AtanH3) = N3.frac (-872234411940030470416346310829340233342511663425448230876828773339069) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-872234411940030470416346310829340233342511663425448230876828773339069 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12363568281388990154731000773646282909625674719812205465696859265181643087 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082F04AtanDown ^ 2)) * q11EdgeS002G007082F04AtanH3)) = N3.frac (12363568281388990154731000773646282909625674719812205465696859265181643087) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12363568281388990154731000773646282909625674719812205465696859265181643087 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12363568281388990154731000773646282909625674719812205465696859265181643087 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G007082F04AtanDown ^ 2)) * q11EdgeS002G007082F04AtanH3)) = q11EdgeS002G007082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F04AtanDown ^ 2) 2 3 q11EdgeS002G007082F04AtanH3 q11EdgeS002G007082F04AtanH2 q11EdgeS002G007082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e07ed1e3c14ac56b : q11EdgeS002G007082F04AtanH1 = N3.frac (74737401762333858565332196461813883267296484229413494702201876996989624203595908179284228310466811) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G007082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F04AtanH1_exact : hsum (-q11EdgeS002G007082F04AtanDown ^ 2) 1 5 = q11EdgeS002G007082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G007082F04AtanDown = N3.frac (24434325003) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24434325003 : Int) * (24434325003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (597036238352230950009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanDown) = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F04AtanDown ^ 2) = (q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanDown) := pow_two q11EdgeS002G007082F04AtanDown
  have hBridge8 : (q11EdgeS002G007082F04AtanDown ^ 2) = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F04AtanDown ^ 2)) = N3.frac (-597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F04AtanH1 = N3.frac (74737401762333858565332196461813883267296484229413494702201876996989624203595908179284228310466811) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e07ed1e3c14ac56b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F04AtanH2 = N3.frac (12363568281388990154731000773646282909625674719812205465696859265181643087) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dad93a0f13b6e752
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-597036238352230950009 : Int) * (12363568281388990154731000773646282909625674719812205465696859265181643087 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-7381498299331439497854418040146914599391351023117415314859758929355399575503690506481577437783 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F04AtanDown ^ 2)) * q11EdgeS002G007082F04AtanH2) = N3.frac (-7381498299331439497854418040146914599391351023117415314859758929355399575503690506481577437783) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-7381498299331439497854418040146914599391351023117415314859758929355399575503690506481577437783 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74737401762333858565332196461813883267296484229413494702201876996989624203595908179284228310466811 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082F04AtanDown ^ 2)) * q11EdgeS002G007082F04AtanH2)) = N3.frac (74737401762333858565332196461813883267296484229413494702201876996989624203595908179284228310466811) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74737401762333858565332196461813883267296484229413494702201876996989624203595908179284228310466811 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74737401762333858565332196461813883267296484229413494702201876996989624203595908179284228310466811 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G007082F04AtanDown ^ 2)) * q11EdgeS002G007082F04AtanH2)) = q11EdgeS002G007082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F04AtanDown ^ 2) 1 4 q11EdgeS002G007082F04AtanH2 q11EdgeS002G007082F04AtanH1 q11EdgeS002G007082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_95e60973f43bcddd : q11EdgeS002G007082F04AtanH0 = N3.frac (90363872087304332903609897294228304977248203691032976071958201632089779211176674723218286774146441227558369953767230717727) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G007082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F04AtanH0_exact : hsum (-q11EdgeS002G007082F04AtanDown ^ 2) 0 6 = q11EdgeS002G007082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G007082F04AtanDown = N3.frac (24434325003) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24434325003 : Int) * (24434325003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (597036238352230950009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanDown) = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G007082F04AtanDown ^ 2) = (q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanDown) := pow_two q11EdgeS002G007082F04AtanDown
  have hBridge8 : (q11EdgeS002G007082F04AtanDown ^ 2) = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G007082F04AtanDown ^ 2)) = N3.frac (-597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G007082F04AtanH0 = N3.frac (90363872087304332903609897294228304977248203691032976071958201632089779211176674723218286774146441227558369953767230717727) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_95e60973f43bcddd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G007082F04AtanH1 = N3.frac (74737401762333858565332196461813883267296484229413494702201876996989624203595908179284228310466811) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e07ed1e3c14ac56b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-597036238352230950009 : Int) * (74737401762333858565332196461813883267296484229413494702201876996989624203595908179284228310466811 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-14873645737467734347273725877110624291499057989846877114875846832887559412767088819300590658382872698241065278931550433 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G007082F04AtanDown ^ 2)) * q11EdgeS002G007082F04AtanH1) = N3.frac (-14873645737467734347273725877110624291499057989846877114875846832887559412767088819300590658382872698241065278931550433) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-14873645737467734347273725877110624291499057989846877114875846832887559412767088819300590658382872698241065278931550433 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90363872087304332903609897294228304977248203691032976071958201632089779211176674723218286774146441227558369953767230717727 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082F04AtanDown ^ 2)) * q11EdgeS002G007082F04AtanH1)) = N3.frac (90363872087304332903609897294228304977248203691032976071958201632089779211176674723218286774146441227558369953767230717727) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90363872087304332903609897294228304977248203691032976071958201632089779211176674723218286774146441227558369953767230717727 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90363872087304332903609897294228304977248203691032976071958201632089779211176674723218286774146441227558369953767230717727 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G007082F04AtanDown ^ 2)) * q11EdgeS002G007082F04AtanH1)) = q11EdgeS002G007082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G007082F04AtanDown ^ 2) 0 5 q11EdgeS002G007082F04AtanH1 q11EdgeS002G007082F04AtanH0 q11EdgeS002G007082F04AtanH1_exact hBridge33
theorem q11EdgeS002G007082F04AtanP0_exact : (q11EdgeS002G007082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G007082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G007082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G007082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_27972f775f30869e : q11EdgeS002G007082F04AtanP1 = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G007082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F04AtanP1_exact : (q11EdgeS002G007082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G007082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G007082F04AtanP1 = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_27972f775f30869e
  have hBridge2 : q11EdgeS002G007082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G007082F04AtanDown = N3.frac (24434325003) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24434325003 : Int) * (24434325003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (597036238352230950009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanDown) = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F04AtanDown ^ 2) = (q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanDown) := pow_two q11EdgeS002G007082F04AtanDown
  have hBridge10 : (q11EdgeS002G007082F04AtanDown ^ 2) = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (597036238352230950009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (597036238352230950009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F04AtanP0 * (q11EdgeS002G007082F04AtanDown ^ 2)) = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (597036238352230950009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (597036238352230950009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F04AtanP0 * (q11EdgeS002G007082F04AtanDown ^ 2)) = q11EdgeS002G007082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F04AtanDown ^ 2) 0 q11EdgeS002G007082F04AtanP0 q11EdgeS002G007082F04AtanP1 q11EdgeS002G007082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f8739447fc0a4f1c : q11EdgeS002G007082F04AtanP2 = N3.frac (356452269905781926725145494428242657100081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G007082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F04AtanP2_exact : (q11EdgeS002G007082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G007082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G007082F04AtanP2 = N3.frac (356452269905781926725145494428242657100081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f8739447fc0a4f1c
  have hBridge2 : q11EdgeS002G007082F04AtanP1 = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_27972f775f30869e
  have hBridge3 : q11EdgeS002G007082F04AtanDown = N3.frac (24434325003) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24434325003 : Int) * (24434325003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (597036238352230950009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanDown) = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F04AtanDown ^ 2) = (q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanDown) := pow_two q11EdgeS002G007082F04AtanDown
  have hBridge10 : (q11EdgeS002G007082F04AtanDown ^ 2) = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (597036238352230950009 : Int) * (597036238352230950009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (356452269905781926725145494428242657100081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F04AtanP1 * (q11EdgeS002G007082F04AtanDown ^ 2)) = N3.frac (356452269905781926725145494428242657100081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (356452269905781926725145494428242657100081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (356452269905781926725145494428242657100081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F04AtanP1 * (q11EdgeS002G007082F04AtanDown ^ 2)) = q11EdgeS002G007082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F04AtanDown ^ 2) 1 q11EdgeS002G007082F04AtanP1 q11EdgeS002G007082F04AtanP2 q11EdgeS002G007082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a2a49009f21004bc : q11EdgeS002G007082F04AtanP3 = N3.frac (212814922376662177642150574968468380677362277126017959620850729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G007082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F04AtanP3_exact : (q11EdgeS002G007082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G007082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G007082F04AtanP3 = N3.frac (212814922376662177642150574968468380677362277126017959620850729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a2a49009f21004bc
  have hBridge2 : q11EdgeS002G007082F04AtanP2 = N3.frac (356452269905781926725145494428242657100081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f8739447fc0a4f1c
  have hBridge3 : q11EdgeS002G007082F04AtanDown = N3.frac (24434325003) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24434325003 : Int) * (24434325003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (597036238352230950009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanDown) = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F04AtanDown ^ 2) = (q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanDown) := pow_two q11EdgeS002G007082F04AtanDown
  have hBridge10 : (q11EdgeS002G007082F04AtanDown ^ 2) = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (356452269905781926725145494428242657100081 : Int) * (597036238352230950009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (212814922376662177642150574968468380677362277126017959620850729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F04AtanP2 * (q11EdgeS002G007082F04AtanDown ^ 2)) = N3.frac (212814922376662177642150574968468380677362277126017959620850729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (212814922376662177642150574968468380677362277126017959620850729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (212814922376662177642150574968468380677362277126017959620850729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F04AtanP2 * (q11EdgeS002G007082F04AtanDown ^ 2)) = q11EdgeS002G007082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F04AtanDown ^ 2) 2 q11EdgeS002G007082F04AtanP2 q11EdgeS002G007082F04AtanP3 q11EdgeS002G007082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0908eab48a2ce1eb : q11EdgeS002G007082F04AtanP4 = N3.frac (127058220720984407821180600470064747284533458644096388324825461730165555720450206561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G007082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F04AtanP4_exact : (q11EdgeS002G007082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G007082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G007082F04AtanP4 = N3.frac (127058220720984407821180600470064747284533458644096388324825461730165555720450206561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0908eab48a2ce1eb
  have hBridge2 : q11EdgeS002G007082F04AtanP3 = N3.frac (212814922376662177642150574968468380677362277126017959620850729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a2a49009f21004bc
  have hBridge3 : q11EdgeS002G007082F04AtanDown = N3.frac (24434325003) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24434325003 : Int) * (24434325003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (597036238352230950009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanDown) = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F04AtanDown ^ 2) = (q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanDown) := pow_two q11EdgeS002G007082F04AtanDown
  have hBridge10 : (q11EdgeS002G007082F04AtanDown ^ 2) = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (212814922376662177642150574968468380677362277126017959620850729 : Int) * (597036238352230950009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (127058220720984407821180600470064747284533458644096388324825461730165555720450206561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F04AtanP3 * (q11EdgeS002G007082F04AtanDown ^ 2)) = N3.frac (127058220720984407821180600470064747284533458644096388324825461730165555720450206561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127058220720984407821180600470064747284533458644096388324825461730165555720450206561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (127058220720984407821180600470064747284533458644096388324825461730165555720450206561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F04AtanP3 * (q11EdgeS002G007082F04AtanDown ^ 2)) = q11EdgeS002G007082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F04AtanDown ^ 2) 3 q11EdgeS002G007082F04AtanP3 q11EdgeS002G007082F04AtanP4 q11EdgeS002G007082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b80a9983cfd5e834 : q11EdgeS002G007082F04AtanP5 = N3.frac (75858362150984016293220989311759221030710549635771611765397499557010062968845257495765958204161314809049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G007082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F04AtanP5_exact : (q11EdgeS002G007082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G007082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G007082F04AtanP5 = N3.frac (75858362150984016293220989311759221030710549635771611765397499557010062968845257495765958204161314809049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b80a9983cfd5e834
  have hBridge2 : q11EdgeS002G007082F04AtanP4 = N3.frac (127058220720984407821180600470064747284533458644096388324825461730165555720450206561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0908eab48a2ce1eb
  have hBridge3 : q11EdgeS002G007082F04AtanDown = N3.frac (24434325003) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24434325003 : Int) * (24434325003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (597036238352230950009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanDown) = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F04AtanDown ^ 2) = (q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanDown) := pow_two q11EdgeS002G007082F04AtanDown
  have hBridge10 : (q11EdgeS002G007082F04AtanDown ^ 2) = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (127058220720984407821180600470064747284533458644096388324825461730165555720450206561 : Int) * (597036238352230950009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (75858362150984016293220989311759221030710549635771611765397499557010062968845257495765958204161314809049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F04AtanP4 * (q11EdgeS002G007082F04AtanDown ^ 2)) = N3.frac (75858362150984016293220989311759221030710549635771611765397499557010062968845257495765958204161314809049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75858362150984016293220989311759221030710549635771611765397499557010062968845257495765958204161314809049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (75858362150984016293220989311759221030710549635771611765397499557010062968845257495765958204161314809049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F04AtanP4 * (q11EdgeS002G007082F04AtanDown ^ 2)) = q11EdgeS002G007082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F04AtanDown ^ 2) 4 q11EdgeS002G007082F04AtanP4 q11EdgeS002G007082F04AtanP5 q11EdgeS002G007082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_07a354119d04305d : q11EdgeS002G007082F04AtanP6 = N3.frac (45290191186184748052403233114466498257845694520166342378115845452003037425541294874502684632125579092102230809939849699831441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G007082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F04AtanP6_exact : (q11EdgeS002G007082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G007082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G007082F04AtanP6 = N3.frac (45290191186184748052403233114466498257845694520166342378115845452003037425541294874502684632125579092102230809939849699831441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_07a354119d04305d
  have hBridge2 : q11EdgeS002G007082F04AtanP5 = N3.frac (75858362150984016293220989311759221030710549635771611765397499557010062968845257495765958204161314809049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b80a9983cfd5e834
  have hBridge3 : q11EdgeS002G007082F04AtanDown = N3.frac (24434325003) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24434325003 : Int) * (24434325003 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (597036238352230950009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanDown) = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G007082F04AtanDown ^ 2) = (q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanDown) := pow_two q11EdgeS002G007082F04AtanDown
  have hBridge10 : (q11EdgeS002G007082F04AtanDown ^ 2) = N3.frac (597036238352230950009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75858362150984016293220989311759221030710549635771611765397499557010062968845257495765958204161314809049 : Int) * (597036238352230950009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (45290191186184748052403233114466498257845694520166342378115845452003037425541294874502684632125579092102230809939849699831441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G007082F04AtanP5 * (q11EdgeS002G007082F04AtanDown ^ 2)) = N3.frac (45290191186184748052403233114466498257845694520166342378115845452003037425541294874502684632125579092102230809939849699831441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45290191186184748052403233114466498257845694520166342378115845452003037425541294874502684632125579092102230809939849699831441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (45290191186184748052403233114466498257845694520166342378115845452003037425541294874502684632125579092102230809939849699831441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G007082F04AtanP5 * (q11EdgeS002G007082F04AtanDown ^ 2)) = q11EdgeS002G007082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G007082F04AtanDown ^ 2) 5 q11EdgeS002G007082F04AtanP5 q11EdgeS002G007082F04AtanP6 q11EdgeS002G007082F04AtanP5_exact hBridge19
def q11EdgeS002G007082F04AtanSeries : QI := ⟨((34700695849057010589754806215085248109555386886540849253555856732008645583032583321537014490525625420612248504670403416954057654965121927640356135686981219823 : Rat) / (455 * 2 ^ 520)), ((34700695850477406180226047147926261944337263986775340650825546055266662037972333276479093163446284086357411320148940563211518198850348071305698045161170602513 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS002G007082F04AtanShifted : QI := ⟨((34700695849057010589754806215085248109555386886540849253555856732008645583032583321537014490525625420612248504670403416954057654965121927640356135686981219823 : Rat) / (455 * 2 ^ 520)), ((34700695850477406180226047147926261944337263986775340650825546055266662037972333276479093163446284086357411320148940563211518198850348071305698045161170602513 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS002G007082F04AtanPositive : QI := ⟨((46128789233857872910276273641043225797256889784133618190882068855643852794320562383186607298990189652524919736126312669597021699503283251690475067291168356818998978726656243 : Rat) / (8678436279296875 * 2 ^ 520)), ((46128789233884964806300595164161046201034466025802120544205312415999440302677151741321175209070822671496068692553523319135903670826163722341769168449765674801230175267129101 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS002G007082F04AtanValue : QI := ⟨((1702678522335 : Rat) / 1099511627776), ((1702678522337 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_522b7b5758781f5f : q11EdgeS002G007082F04AtanSeries.lo = N3.frac (34700695849057010589754806215085248109555386886540849253555856732008645583032583321537014490525625420612248504670403416954057654965121927640356135686981219823) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3fe572a57715511d : q11EdgeS002G007082F04AtanSeries.hi = N3.frac (34700695850477406180226047147926261944337263986775340650825546055266662037972333276479093163446284086357411320148940563211518198850348071305698045161170602513) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F04AtanSeries_exact : atser q11EdgeS002G007082F04AtanRatio = q11EdgeS002G007082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G007082F04AtanRatio q11EdgeS002G007082F04AtanDown q11EdgeS002G007082F04AtanUp q11EdgeS002G007082F04AtanH0 q11EdgeS002G007082F04AtanP6 q11EdgeS002G007082F04AtanSeries
    q11EdgeS002G007082F04AtanDown_exact q11EdgeS002G007082F04AtanUp_exact q11EdgeS002G007082F04AtanH0_exact q11EdgeS002G007082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F04AtanDown = N3.frac (24434325003) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G007082F04AtanUp = N3.frac (6108581251) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G007082F04AtanH0 = N3.frac (90363872087304332903609897294228304977248203691032976071958201632089779211176674723218286774146441227558369953767230717727) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_95e60973f43bcddd
  have hBridge7 : q11EdgeS002G007082F04AtanP6 = N3.frac (45290191186184748052403233114466498257845694520166342378115845452003037425541294874502684632125579092102230809939849699831441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_07a354119d04305d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (24434325003 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24434325003 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G007082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (24434325003 : Int) * (90363872087304332903609897294228304977248203691032976071958201632089779211176674723218286774146441227558369953767230717727 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (2207980219110714060336910902414624719895885129584643934132549013309886699320403840239930689152350602869999491603258599568226471428181 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanH0) = N3.frac (2207980219110714060336910902414624719895885129584643934132549013309886699320403840239930689152350602869999491603258599568226471428181) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24434325003 : Int) * (45290191186184748052403233114466498257845694520166342378115845452003037425541294874502684632125579092102230809939849699831441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1106635250891244217514091873126846319387534994530000547288654482558361653798848412161056694297369894246007578111390210446653423711819323 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanP6) = N3.frac (1106635250891244217514091873126846319387534994530000547288654482558361653798848412161056694297369894246007578111390210446653423711819323) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1106635250891244217514091873126846319387534994530000547288654482558361653798848412161056694297369894246007578111390210446653423711819323 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1106635250891244217514091873126846319387534994530000547288654482558361653798848412161056694297369894246007578111390210446653423711819323 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanP6) / (13 : Rat)) = N3.frac (1106635250891244217514091873126846319387534994530000547288654482558361653798848412161056694297369894246007578111390210446653423711819323) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((2207980219110714060336910902414624719895885129584643934132549013309886699320403840239930689152350602869999491603258599568226471428181 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1106635250891244217514091873126846319387534994530000547288654482558361653798848412161056694297369894246007578111390210446653423711819323 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (34700695849057010589754806215085248109555386886540849253555856732008645583032583321537014490525625420612248504670403416954057654965121927640356135686981219823 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanH0) - ((q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanP6) / (13 : Rat))) = N3.frac (34700695849057010589754806215085248109555386886540849253555856732008645583032583321537014490525625420612248504670403416954057654965121927640356135686981219823) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((2207980219110714060336910902414624719895885129584643934132549013309886699320403840239930689152350602869999491603258599568226471428181 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1106635250891244217514091873126846319387534994530000547288654482558361653798848412161056694297369894246007578111390210446653423711819323 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (34700695849057010589832270682647635204781373317659728495912984181625745621342789135316099806291544809463522473271219309551278185432919242371621875346808572433 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanH0) + ((q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanP6) / (13 : Rat))) = N3.frac (34700695849057010589832270682647635204781373317659728495912984181625745621342789135316099806291544809463522473271219309551278185432919242371621875346808572433) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6108581251 : Int) * 1099511627776 - (24434325003 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G007082F04AtanUp - q11EdgeS002G007082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((34700695849057010589832270682647635204781373317659728495912984181625745621342789135316099806291544809463522473271219309551278185432919242371621875346808572433 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (34700695850477406180226047147926261944337263986775340650825546055266662037972333276479093163446284086357411320148940563211518198850348071305698045161170602513 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanH0) + ((q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G007082F04AtanUp - q11EdgeS002G007082F04AtanDown)) = N3.frac (34700695850477406180226047147926261944337263986775340650825546055266662037972333276479093163446284086357411320148940563211518198850348071305698045161170602513) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G007082F04AtanSeries.lo = N3.frac (34700695849057010589754806215085248109555386886540849253555856732008645583032583321537014490525625420612248504670403416954057654965121927640356135686981219823) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_522b7b5758781f5f
  have hBridge52 : q11EdgeS002G007082F04AtanSeries.hi = N3.frac (34700695850477406180226047147926261944337263986775340650825546055266662037972333276479093163446284086357411320148940563211518198850348071305698045161170602513) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3fe572a57715511d
  have hInt53 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (34700695849057010589754806215085248109555386886540849253555856732008645583032583321537014490525625420612248504670403416954057654965121927640356135686981219823 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (34700695849057010589754806215085248109555386886540849253555856732008645583032583321537014490525625420612248504670403416954057654965121927640356135686981219823 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanH0) - ((q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanP6) / (13 : Rat))) = q11EdgeS002G007082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (34700695850477406180226047147926261944337263986775340650825546055266662037972333276479093163446284086357411320148940563211518198850348071305698045161170602513 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (34700695850477406180226047147926261944337263986775340650825546055266662037972333276479093163446284086357411320148940563211518198850348071305698045161170602513 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanH0) + ((q11EdgeS002G007082F04AtanDown * q11EdgeS002G007082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G007082F04AtanUp - q11EdgeS002G007082F04AtanDown)) = q11EdgeS002G007082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1a97c51b7f820ed5 : q11EdgeS002G007082F04AtanShifted.lo = N3.frac (34700695849057010589754806215085248109555386886540849253555856732008645583032583321537014490525625420612248504670403416954057654965121927640356135686981219823) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a810dd616ae0275a : q11EdgeS002G007082F04AtanShifted.hi = N3.frac (34700695850477406180226047147926261944337263986775340650825546055266662037972333276479093163446284086357411320148940563211518198850348071305698045161170602513) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F04AtanShifted_exact : atanS q11EdgeS002G007082F04AtanReduced = q11EdgeS002G007082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G007082F04AtanReduced q11EdgeS002G007082F04AtanRatio q11EdgeS002G007082F04AtanIndex q11EdgeS002G007082F04AtanSeries q11EdgeS002G007082F04AtanShifted
    q11EdgeS002G007082F04AtanIndex_exact q11EdgeS002G007082F04AtanRatio_exact q11EdgeS002G007082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F04AtanSeries.lo = N3.frac (34700695849057010589754806215085248109555386886540849253555856732008645583032583321537014490525625420612248504670403416954057654965121927640356135686981219823) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_522b7b5758781f5f
  have hBridge5 : q11EdgeS002G007082F04AtanSeries.hi = N3.frac (34700695850477406180226047147926261944337263986775340650825546055266662037972333276479093163446284086357411320148940563211518198850348071305698045161170602513) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3fe572a57715511d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (34700695849057010589754806215085248109555386886540849253555856732008645583032583321537014490525625420612248504670403416954057654965121927640356135686981219823 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (34700695849057010589754806215085248109555386886540849253555856732008645583032583321537014490525625420612248504670403416954057654965121927640356135686981219823 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G007082F04AtanSeries.lo) = N3.frac (34700695849057010589754806215085248109555386886540849253555856732008645583032583321537014490525625420612248504670403416954057654965121927640356135686981219823) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (34700695850477406180226047147926261944337263986775340650825546055266662037972333276479093163446284086357411320148940563211518198850348071305698045161170602513 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (34700695850477406180226047147926261944337263986775340650825546055266662037972333276479093163446284086357411320148940563211518198850348071305698045161170602513 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G007082F04AtanSeries.hi) = N3.frac (34700695850477406180226047147926261944337263986775340650825546055266662037972333276479093163446284086357411320148940563211518198850348071305698045161170602513) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G007082F04AtanShifted.lo = N3.frac (34700695849057010589754806215085248109555386886540849253555856732008645583032583321537014490525625420612248504670403416954057654965121927640356135686981219823) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a97c51b7f820ed5
  have hBridge17 : q11EdgeS002G007082F04AtanShifted.hi = N3.frac (34700695850477406180226047147926261944337263986775340650825546055266662037972333276479093163446284086357411320148940563211518198850348071305698045161170602513) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a810dd616ae0275a
  have hInt18 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (34700695849057010589754806215085248109555386886540849253555856732008645583032583321537014490525625420612248504670403416954057654965121927640356135686981219823 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (34700695849057010589754806215085248109555386886540849253555856732008645583032583321537014490525625420612248504670403416954057654965121927640356135686981219823 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G007082F04AtanSeries.lo) = q11EdgeS002G007082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (34700695850477406180226047147926261944337263986775340650825546055266662037972333276479093163446284086357411320148940563211518198850348071305698045161170602513 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (34700695850477406180226047147926261944337263986775340650825546055266662037972333276479093163446284086357411320148940563211518198850348071305698045161170602513 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G007082F04AtanSeries.hi) = q11EdgeS002G007082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G007082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cd82071f40b41396 : q11EdgeS002G007082F04AtanPositive.lo = N3.frac (46128789233857872910276273641043225797256889784133618190882068855643852794320562383186607298990189652524919736126312669597021699503283251690475067291168356818998978726656243) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_13d749157c183124 : q11EdgeS002G007082F04AtanPositive.hi = N3.frac (46128789233884964806300595164161046201034466025802120544205312415999440302677151741321175209070822671496068692553523319135903670826163722341769168449765674801230175267129101) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G007082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G007082F04AtanPositive_exact : atanP q11EdgeS002G007082F04AtanMagnitude = q11EdgeS002G007082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G007082F04AtanMagnitude q11EdgeS002G007082F04AtanReduced q11EdgeS002G007082F04AtanShifted q11EdgeS002G007082F04AtanPositive
    q11EdgeS002G007082F04AtanReduced_exact q11EdgeS002G007082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F04AtanMagnitude = N3.frac (8657562958098050994349) (192396061775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt7 : (1 : Int) * 192396061775000000000 < (8657562958098050994349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8465166896323050994348 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G007082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G007082F04AtanShifted.lo = N3.frac (34700695849057010589754806215085248109555386886540849253555856732008645583032583321537014490525625420612248504670403416954057654965121927640356135686981219823) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a97c51b7f820ed5
  have hBridge24 : q11EdgeS002G007082F04AtanShifted.hi = N3.frac (34700695850477406180226047147926261944337263986775340650825546055266662037972333276479093163446284086357411320148940563211518198850348071305698045161170602513) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a810dd616ae0275a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (34700695850477406180226047147926261944337263986775340650825546055266662037972333276479093163446284086357411320148940563211518198850348071305698045161170602513 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (46128789233857872910276273641043225797256889784133618190882068855643852794320562383186607298990189652524919736126312669597021699503283251690475067291168356818998978726656243 : Int) * 100000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082F04AtanShifted.hi) = N3.frac (46128789233857872910276273641043225797256889784133618190882068855643852794320562383186607298990189652524919736126312669597021699503283251690475067291168356818998978726656243) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (34700695849057010589754806215085248109555386886540849253555856732008645583032583321537014490525625420612248504670403416954057654965121927640356135686981219823 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (46128789233884964806300595164161046201034466025802120544205312415999440302677151741321175209070822671496068692553523319135903670826163722341769168449765674801230175267129101 : Int) * 200000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082F04AtanShifted.lo) = N3.frac (46128789233884964806300595164161046201034466025802120544205312415999440302677151741321175209070822671496068692553523319135903670826163722341769168449765674801230175267129101) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G007082F04AtanPositive.lo = N3.frac (46128789233857872910276273641043225797256889784133618190882068855643852794320562383186607298990189652524919736126312669597021699503283251690475067291168356818998978726656243) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd82071f40b41396
  have hBridge46 : q11EdgeS002G007082F04AtanPositive.hi = N3.frac (46128789233884964806300595164161046201034466025802120544205312415999440302677151741321175209070822671496068692553523319135903670826163722341769168449765674801230175267129101) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13d749157c183124
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (46128789233857872910276273641043225797256889784133618190882068855643852794320562383186607298990189652524919736126312669597021699503283251690475067291168356818998978726656243 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (46128789233857872910276273641043225797256889784133618190882068855643852794320562383186607298990189652524919736126312669597021699503283251690475067291168356818998978726656243 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G007082F04AtanShifted.hi) = q11EdgeS002G007082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (46128789233884964806300595164161046201034466025802120544205312415999440302677151741321175209070822671496068692553523319135903670826163722341769168449765674801230175267129101 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (46128789233884964806300595164161046201034466025802120544205312415999440302677151741321175209070822671496068692553523319135903670826163722341769168449765674801230175267129101 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G007082F04AtanShifted.lo) = q11EdgeS002G007082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G007082F04AtanValue_exact : atanI q11EdgeS002G007082F04AtanArgument = q11EdgeS002G007082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G007082F04AtanArgument q11EdgeS002G007082F04AtanMagnitude q11EdgeS002G007082F04AtanPositive q11EdgeS002G007082F04AtanValue
    q11EdgeS002G007082F04AtanMagnitude_exact q11EdgeS002G007082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F04AtanArgument = N3.frac (8657562958098050994349) (192396061775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (192396061775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192396061774999999999 rfl
  have hInt7 : (0 : Int) * 192396061775000000000 ≤ (8657562958098050994349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8657562958098050994349 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G007082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G007082F04AtanPositive.lo = N3.frac (46128789233857872910276273641043225797256889784133618190882068855643852794320562383186607298990189652524919736126312669597021699503283251690475067291168356818998978726656243) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd82071f40b41396
  have hBridge10 : q11EdgeS002G007082F04AtanPositive.hi = N3.frac (46128789233884964806300595164161046201034466025802120544205312415999440302677151741321175209070822671496068692553523319135903670826163722341769168449765674801230175267129101) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13d749157c183124
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1702678522335 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (46128789233857872910276273641043225797256889784133618190882068855643852794320562383186607298990189652524919736126312669597021699503283251690475067291168356818998978726656243 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26474752138408561349424747268267791538426830199314416019596692743766112048756814426643572684027524487379324863565828863619099491043514948517588300032820502627401502522605568 rfl
  have hInt13 : (46128789233857872910276273641043225797256889784133618190882068855643852794320562383186607298990189652524919736126312669597021699503283251690475067291168356818998978726656243 : Int) * 1099511627776 < ((1702678522335 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3313102393446329667695278972863360746744612419677473564701258705908705498525724022794185156138203342693743961994967782564777543524042128267701301030501097372598497477394431 rfl
  have hBridge14 : (rdn q11EdgeS002G007082F04AtanPositive.lo) = N3.frac (1702678522335) 1099511627776 := root129_rdn_cert (1702678522335 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1702678522337 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (46128789233884964806300595164161046201034466025802120544205312415999440302677151741321175209070822671496068692553523319135903670826163722341769168449765674801230175267129101 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26474752303793571101571047817845072178134768270848736577980463984056862319612065644377024945322874519552334571743412309795280815361329917528443330520397655210893466849509375 rfl
  have hInt17 : (46128789233884964806300595164161046201034466025802120544205312415999440302677151741321175209070822671496068692553523319135903670826163722341769168449765674801230175267129101 : Int) * 1099511627776 ≤ (1702678522337 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3313102228061319915548978423286080107036674348143153006317487465617955227670472805060732894842853310520734253817384336388596219206227159256846270542923944789106533150490624 rfl
  have hBridge18 : (rup q11EdgeS002G007082F04AtanPositive.hi) = N3.frac (1702678522337) 1099511627776 := root129_rup_cert (1702678522337 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G007082F04AtanValue.lo = N3.frac (1702678522335) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G007082F04AtanValue.hi = N3.frac (1702678522337) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1702678522335 : Int) * 1099511627776 = (1702678522335 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G007082F04AtanPositive.lo) = q11EdgeS002G007082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1702678522337 : Int) * 1099511627776 = (1702678522337 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G007082F04AtanPositive.hi) = q11EdgeS002G007082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G007082F04 : EV := ⟨⟨((7319048510371 : Rat) / 1099511627776), ((1829762127655 : Rat) / 274877906944)⟩, ⟨((4246378174177 : Rat) / 2199023255552), ((4246378174249 : Rat) / 2199023255552)⟩, ⟨((1702678522335 : Rat) / 1099511627776), ((1702678522337 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G007082F04AtU_exact : edge q11EdgeS002G007082F04U q11EdgeS002G007082Y = q11EdgeS002G007082F04 := by
  refine q11Edge082_exact q11EdgeS002G007082F04U q11EdgeS002G007082Y q11EdgeS002G007082F04LogArgument q11EdgeS002G007082F04AtanArgument q11EdgeS002G007082F04LogValue q11EdgeS002G007082F04AtanValue q11EdgeS002G007082F04
    q11EdgeS002G007082F04LogArgument_exact q11EdgeS002G007082F04AtanArgument_exact q11EdgeS002G007082F04LogValue_exact q11EdgeS002G007082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G007082F04U = N3.frac (8657562958098050994349) (1255646916662387005000) := rfl
  have hBridge5 : q11EdgeS002G007082Y = N3.frac (38479212355000000) (251129383332477401) := rfl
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
  have hInt17 : 0 < (1255646916662387005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255646916662387004999 rfl
  have hInt18 : (0 : Int) * 1255646916662387005000 ≤ (8657562958098050994349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8657562958098050994349 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G007082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251129383332477401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251129383332477400 rfl
  have hInt22 : (0 : Int) * 251129383332477401 ≤ (38479212355000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38479212355000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G007082F04LogValue.lo = N3.frac (4246378174177) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G007082F04LogValue.hi = N3.frac (4246378174249) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4246378174177 : Int) * (2199023255552 : Int) = (4246378174177 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F04LogValue.lo) = N3.frac (4246378174177) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4246378174249 : Int) * (2199023255552 : Int) = (4246378174249 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F04LogValue.hi) = N3.frac (4246378174249) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G007082F04AtanValue.lo = N3.frac (1702678522335) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G007082F04AtanValue.hi = N3.frac (1702678522337) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4246378174177 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2047354918625 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F04LogValue.lo) - (1 : Rat)) = N3.frac (2047354918625) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (22089574164022024846419511214080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8657562958098050994349 : Int) * (2047354918625 : Int) * (22089574164022024846419511214080 : Int) = (141800832844541195826451977838801 : Int) * 1255646916662387005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F04LogValue.lo) - (1 : Rat))) = N3.frac (141800832844541195826451977838801) (22089574164022024846419511214080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38479212355000000 : Int) * (1702678522335 : Int) * (4314369953910551727816310784 : Int) = (1023714506769157428889453125 : Int) * 251129383332477401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G007082Y * q11EdgeS002G007082F04AtanValue.lo) = N3.frac (1023714506769157428889453125) (4314369953910551727816310784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (22089574164022024846419511214080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (22089574164022024846419511214080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((141800832844541195826451977838801 : Int) * 4314369953910551727816310784 + (1023714506769157428889453125 : Int) * 22089574164022024846419511214080) * (22089574164022024846419511214080 : Int) = (147042251119199281862365977838801 : Int) * 22089574164022024846419511214080 * 4314369953910551727816310784 := rfl
  have hBridge57 : ((q11EdgeS002G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F04AtanValue.lo)) = N3.frac (147042251119199281862365977838801) (22089574164022024846419511214080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4246378174249 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2047354918697 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F04LogValue.hi) - (1 : Rat)) = N3.frac (2047354918697) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255646916662387005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2761196770502753105802438901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8657562958098050994349 : Int) * (2047354918697 : Int) * (2761196770502753105802438901760000 : Int) = (17725104106190994011289556901443253 : Int) * 1255646916662387005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F04LogValue.hi) - (1 : Rat))) = N3.frac (17725104106190994011289556901443253) (2761196770502753105802438901760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251129383332477401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38479212355000000 : Int) * (1702678522337 : Int) * (4314369953910551727816310784 : Int) = (1023714506770359904275546875 : Int) * 251129383332477401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G007082Y * q11EdgeS002G007082F04AtanValue.hi) = N3.frac (1023714506770359904275546875) (4314369953910551727816310784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2761196770502753105802438901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4314369953910551727816310784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2761196770502753105802438901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((17725104106190994011289556901443253 : Int) * 4314369953910551727816310784 + (1023714506770359904275546875 : Int) * 2761196770502753105802438901760000) * (2761196770502753105802438901760000 : Int) = (18380281390524024350025906901443253 : Int) * 2761196770502753105802438901760000 * 4314369953910551727816310784 := rfl
  have hBridge77 : ((q11EdgeS002G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F04AtanValue.hi)) = N3.frac (18380281390524024350025906901443253) (2761196770502753105802438901760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (22089574164022024846419511214080 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7319048510371 : Int) * 22089574164022024846419511214080 ≤ (147042251119199281862365977838801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3031631998375483819876360912896 rfl
  have hInt80 : (147042251119199281862365977838801 : Int) * 1099511627776 < ((7319048510371 : Int)+1) * 22089574164022024846419511214080 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19057942165646541026543150301183 rfl
  have hBridge81 : (rdn ((q11EdgeS002G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F04AtanValue.lo))) = N3.frac (7319048510371) 1099511627776 := root129_rdn_cert (7319048510371 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2761196770502753105802438901760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7319048510620 : Int)-1) * 2761196770502753105802438901760000 < (18380281390524024350025906901443253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1822883868828314192229451933155327 rfl
  have hInt84 : (18380281390524024350025906901443253 : Int) * 1099511627776 ≤ (7319048510620 : Int) * 2761196770502753105802438901760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 938312901674438913572986968604672 rfl
  have hBridge85 : (rup ((q11EdgeS002G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F04AtanValue.hi))) = N3.frac (7319048510620) 1099511627776 := root129_rup_cert (7319048510620 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G007082F04.g.lo = N3.frac (7319048510371) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7319048510371 : Int) * 1099511627776 = (7319048510371 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F04AtanValue.lo))) = q11EdgeS002G007082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G007082F04.g.hi = N3.frac (1829762127655) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7319048510620 : Int) * 274877906944 = (1829762127655 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G007082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G007082Y * q11EdgeS002G007082F04AtanValue.hi))) = q11EdgeS002G007082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G007082F04.l.lo = N3.frac (4246378174177) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4246378174177 : Int) * 2199023255552 = (4246378174177 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F04LogValue.lo) = q11EdgeS002G007082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G007082F04.l.hi = N3.frac (4246378174249) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4246378174249 : Int) * 2199023255552 = (4246378174249 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G007082F04LogValue.hi) = q11EdgeS002G007082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G007082F04.a.lo = N3.frac (1702678522335) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1702678522335 : Int) * 1099511627776 = (1702678522335 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G007082F04AtanValue.lo = q11EdgeS002G007082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G007082F04.a.hi = N3.frac (1702678522337) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1702678522337 : Int) * 1099511627776 = (1702678522337 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G007082F04AtanValue.hi = q11EdgeS002G007082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G007082F04_exact : edge (q11EdgeS002G007082X + frequencyEdge 4) q11EdgeS002G007082Y = q11EdgeS002G007082F04 := by
  rw [q11EdgeS002G007082F04U_exact]
  exact q11EdgeS002G007082F04AtU_exact

end Li2Lean.P0.Q11Data
end
