/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G028.Coordinates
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
def q11EdgeS004G028082F04U : Rat := ((39553314798279578474221 : Rat) / 6154378315848907645000)
def q11EdgeS004G028082F04LogArgument : Rat := ((1594733088162518574513016145767963742361556841 : Rat) / 37876372454591236829372080539739446025000000)
def q11EdgeS004G028082F04AtanArgument : Rat := ((39553314798279578474221 : Rat) / 5501670349150000000000)
theorem q11EdgeS004G028082F04U_exact : q11EdgeS004G028082X + frequencyEdge 4 = q11EdgeS004G028082F04U := by
  have hBridge1 : q11EdgeS004G028082X = N3.frac (11858612376959494071721) (6154378315848907645000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11858612376959494071721 : Int) * 2 + (9 : Int) * 6154378315848907645000) * (6154378315848907645000 : Int) = (39553314798279578474221 : Int) * 6154378315848907645000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G028082X + frequencyEdge 4) = N3.frac (39553314798279578474221) (6154378315848907645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G028082F04U = N3.frac (39553314798279578474221) (6154378315848907645000) := rfl
  have hInt9 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (39553314798279578474221 : Int) * 6154378315848907645000 = (39553314798279578474221 : Int) * 6154378315848907645000 := rfl
  have hBridge12 : (q11EdgeS004G028082X + frequencyEdge 4) = q11EdgeS004G028082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G028082F04LogArgument_exact : q11EdgeS004G028082F04U ^ 2 + q11EdgeS004G028082Y ^ 2 = q11EdgeS004G028082F04LogArgument := by
  have hBridge1 : q11EdgeS004G028082F04U = N3.frac (39553314798279578474221) (6154378315848907645000) := rfl
  have hInt2 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39553314798279578474221 : Int) * (39553314798279578474221 : Int) * (37876372454591236829372080539739446025000000 : Int) = (1564464711531802291607293645767963742361556841 : Int) * 6154378315848907645000 * 6154378315848907645000 := rfl
  have hBridge6 : (q11EdgeS004G028082F04U * q11EdgeS004G028082F04U) = N3.frac (1564464711531802291607293645767963742361556841) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F04U ^ 2) = (q11EdgeS004G028082F04U * q11EdgeS004G028082F04U) := pow_two q11EdgeS004G028082F04U
  have hBridge8 : (q11EdgeS004G028082F04U ^ 2) = N3.frac (1564464711531802291607293645767963742361556841) (37876372454591236829372080539739446025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
  have hInt10 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1515054898183649473174883221589577841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1100334069830000000 : Int) * (1100334069830000000 : Int) * (1515054898183649473174883221589577841 : Int) = (1210735065228651316228900000000000000 : Int) * 1230875663169781529 * 1230875663169781529 := rfl
  have hBridge14 : (q11EdgeS004G028082Y * q11EdgeS004G028082Y) = N3.frac (1210735065228651316228900000000000000) (1515054898183649473174883221589577841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G028082Y ^ 2) = (q11EdgeS004G028082Y * q11EdgeS004G028082Y) := pow_two q11EdgeS004G028082Y
  have hBridge16 : (q11EdgeS004G028082Y ^ 2) = N3.frac (1210735065228651316228900000000000000) (1515054898183649473174883221589577841) := hBridge15.trans hBridge14
  have hInt17 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1515054898183649473174883221589577841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1564464711531802291607293645767963742361556841 : Int) * 1515054898183649473174883221589577841 + (1210735065228651316228900000000000000 : Int) * 37876372454591236829372080539739446025000000) * (37876372454591236829372080539739446025000000 : Int) = (1594733088162518574513016145767963742361556841 : Int) * 37876372454591236829372080539739446025000000 * 1515054898183649473174883221589577841 := rfl
  have hBridge21 : ((q11EdgeS004G028082F04U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = N3.frac (1594733088162518574513016145767963742361556841) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G028082F04LogArgument = N3.frac (1594733088162518574513016145767963742361556841) (37876372454591236829372080539739446025000000) := rfl
  have hInt23 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1594733088162518574513016145767963742361556841 : Int) * 37876372454591236829372080539739446025000000 = (1594733088162518574513016145767963742361556841 : Int) * 37876372454591236829372080539739446025000000 := rfl
  have hBridge26 : ((q11EdgeS004G028082F04U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = q11EdgeS004G028082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G028082F04AtanArgument_exact : q11EdgeS004G028082F04U / q11EdgeS004G028082Y = q11EdgeS004G028082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G028082F04U = N3.frac (39553314798279578474221) (6154378315848907645000) := rfl
  have hBridge2 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100334069830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39553314798279578474221 : Int) * 1230875663169781529 * (5501670349150000000000 : Int) = (39553314798279578474221 : Int) * 6154378315848907645000 * (1100334069830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G028082F04U / q11EdgeS004G028082Y) = N3.frac (39553314798279578474221) (5501670349150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G028082F04AtanArgument = N3.frac (39553314798279578474221) (5501670349150000000000) := rfl
  have hInt10 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (39553314798279578474221 : Int) * 5501670349150000000000 = (39553314798279578474221 : Int) * 5501670349150000000000 := rfl
  have hBridge13 : (q11EdgeS004G028082F04U / q11EdgeS004G028082Y) = q11EdgeS004G028082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G028082F04LogK : Int := 5
def q11EdgeS004G028082F04LogDown : Rat := ((1446669998341 : Rat) / 1099511627776)
def q11EdgeS004G028082F04LogUp : Rat := ((723334999171 : Rat) / 549755813888)
def q11EdgeS004G028082F04LogY : Rat := ((347158370565 : Rat) / 2546181626117)
theorem q11EdgeS004G028082F04LogK_exact : logRed q11EdgeS004G028082F04LogArgument = q11EdgeS004G028082F04LogK := by
  have hBridge1 : q11EdgeS004G028082F04LogArgument = N3.frac (1594733088162518574513016145767963742361556841) (37876372454591236829372080539739446025000000) := rfl
  have hInt2 : (37876372454591236829372080539739446025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (16077925363005558791598794215831855936684761 : Int) * 1594733088162518574513016145767963742361556841 + (-676939155040026787574543369055161818667170088 : Int) * 37876372454591236829372080539739446025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G028082F04LogArgument.num = (1594733088162518574513016145767963742361556841 : Int) ∧ q11EdgeS004G028082F04LogArgument.den = (37876372454591236829372080539739446025000000 : Nat) := N3.canonical hInt2 (16077925363005558791598794215831855936684761) (-676939155040026787574543369055161818667170088) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 1594733088162518574513016145767963742361556841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1594733088162518574513016145767963742361556841 : Nat) < 2 ^ (150 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1594733088162518574513016145767963742361556841 = 150 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 37876372454591236829372080539739446025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (37876372454591236829372080539739446025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 37876372454591236829372080539739446025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2424087837093839157079813154543324545600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1594733088162518574513016145767963742361556841 : Int) * 1 * (2424087837093839157079813154543324545600000000 : Int) = (1594733088162518574513016145767963742361556841 : Int) * 37876372454591236829372080539739446025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS004G028082F04LogArgument / pow2z (6 : Int)) = N3.frac (1594733088162518574513016145767963742361556841) (2424087837093839157079813154543324545600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2424087837093839157079813154543324545600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2424087837093839157079813154543324545599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1594733088162518574513016145767963742361556841 : Int) * 3 ≤ (4 : Int) * 2424087837093839157079813154543324545600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4912152083887800904780204180869406955315329477 rfl
  have hBridge42 : (q11EdgeS004G028082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2424087837093839157079813154543324545600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2424087837093839157079813154543324545599999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (1594733088162518574513016145767963742361556841 : Int) * 3 < (2 : Int) * 2424087837093839157079813154543324545600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63976409700122590620577871782757864115329476 rfl
  have hBridge46 : (q11EdgeS004G028082F04LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 144 = 6 := rfl
  have he : (Nat.log2 q11EdgeS004G028082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G028082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1594733088162518574513016145767963742361556841 : Int) - (Nat.log2 37876372454591236829372080539739446025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G028082F04LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS004G028082F04LogDown_exact : rdn (q11EdgeS004G028082F04LogArgument / pow2z q11EdgeS004G028082F04LogK) = q11EdgeS004G028082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G028082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G028082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F04LogArgument = N3.frac (1594733088162518574513016145767963742361556841) (37876372454591236829372080539739446025000000) := rfl
  have hInt10 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1212043918546919578539906577271662272800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1594733088162518574513016145767963742361556841 : Int) * 1 * (1212043918546919578539906577271662272800000000 : Int) = (1594733088162518574513016145767963742361556841 : Int) * 37876372454591236829372080539739446025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F04LogArgument / pow2z q11EdgeS004G028082F04LogK) = N3.frac (1594733088162518574513016145767963742361556841) (1212043918546919578539906577271662272800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1212043918546919578539906577271662272800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1446669998341 : Int) * 1212043918546919578539906577271662272800000000 ≤ (1594733088162518574513016145767963742361556841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 326828877654461588812859459015759148658415616 rfl
  have hInt18 : (1594733088162518574513016145767963742361556841 : Int) * 1099511627776 < ((1446669998341 : Int)+1) * 1212043918546919578539906577271662272800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 885215040892457989727047118255903124141584383 rfl
  have hBridge19 : (rdn (q11EdgeS004G028082F04LogArgument / pow2z q11EdgeS004G028082F04LogK)) = N3.frac (1446669998341) 1099511627776 := root129_rdn_cert (1446669998341 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082F04LogDown = N3.frac (1446669998341) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1446669998341 : Int) * 1099511627776 = (1446669998341 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G028082F04LogArgument / pow2z q11EdgeS004G028082F04LogK)) = q11EdgeS004G028082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082F04LogUp_exact : rup (q11EdgeS004G028082F04LogArgument / pow2z q11EdgeS004G028082F04LogK) = q11EdgeS004G028082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G028082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G028082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F04LogArgument = N3.frac (1594733088162518574513016145767963742361556841) (37876372454591236829372080539739446025000000) := rfl
  have hInt10 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1212043918546919578539906577271662272800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1594733088162518574513016145767963742361556841 : Int) * 1 * (1212043918546919578539906577271662272800000000 : Int) = (1594733088162518574513016145767963742361556841 : Int) * 37876372454591236829372080539739446025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F04LogArgument / pow2z q11EdgeS004G028082F04LogK) = N3.frac (1594733088162518574513016145767963742361556841) (1212043918546919578539906577271662272800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1212043918546919578539906577271662272800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1446669998342 : Int)-1) * 1212043918546919578539906577271662272800000000 < (1594733088162518574513016145767963742361556841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326828877654461588812859459015759148658415615 rfl
  have hInt18 : (1594733088162518574513016145767963742361556841 : Int) * 1099511627776 ≤ (1446669998342 : Int) * 1212043918546919578539906577271662272800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 885215040892457989727047118255903124141584384 rfl
  have hBridge19 : (rup (q11EdgeS004G028082F04LogArgument / pow2z q11EdgeS004G028082F04LogK)) = N3.frac (1446669998342) 1099511627776 := root129_rup_cert (1446669998342 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082F04LogUp = N3.frac (723334999171) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1446669998342 : Int) * 549755813888 = (723334999171 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G028082F04LogArgument / pow2z q11EdgeS004G028082F04LogK)) = q11EdgeS004G028082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082F04LogY_exact : logCoordinate q11EdgeS004G028082F04LogDown = q11EdgeS004G028082F04LogY := by
  have hBridge1 : q11EdgeS004G028082F04LogDown = N3.frac (1446669998341) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1446669998341 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (347158370565 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G028082F04LogDown - (1 : Rat)) = N3.frac (347158370565) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1446669998341 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2546181626117 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G028082F04LogDown + (1 : Rat)) = N3.frac (2546181626117) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (347158370565 : Int) * 1099511627776 * (2546181626117 : Int) = (347158370565 : Int) * 1099511627776 * (2546181626117 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G028082F04LogDown - (1 : Rat)) / (q11EdgeS004G028082F04LogDown + (1 : Rat))) = N3.frac (347158370565) (2546181626117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G028082F04LogDown = ((q11EdgeS004G028082F04LogDown - (1 : Rat)) / (q11EdgeS004G028082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G028082F04LogDown = N3.frac (347158370565) (2546181626117) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G028082F04LogY = N3.frac (347158370565) (2546181626117) := rfl
  have hInt23 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (347158370565 : Int) * 2546181626117 = (347158370565 : Int) * 2546181626117 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G028082F04LogDown = q11EdgeS004G028082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G028082F04LogH0 : Rat := ((887355434024873271361577123978145193857145683961127746743356530576929088733306938939797997928715452971793017226292997527932348 : Rat) / 881829297553434822047208110964462137244728892732725387231292898592399166204823231951671802124060263819770441988636495123193573)
def q11EdgeS004G028082F04LogH1 : Rat := ((137558546439395654731874082627341584942111364007921931525688393808527386008335800125975770575510997837 : Rat) / 408062812561657405029668004101589670253202831655188994711998779678552803388815254766315963664818763271)
def q11EdgeS004G028082F04LogH2 : Rat := ((21263725465894295633287233380581723525538210863520393155593060913015523125088 : Rat) / 104905198178953223966155132923365902217811401678631981828358841643130431101065)
def q11EdgeS004G028082F04LogH3 : Rat := ((469114387469457544496557774812144204638112797026631 : Rat) / 3236296060171649385872113617277832493065116320235517)
def q11EdgeS004G028082F04LogH4 : Rat := ((72398120013214026867247604 : Rat) / 641821046444405227273271211)
def q11EdgeS004G028082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082F04LogP1 : Rat := ((120518934253345858419225 : Rat) / 6483040873175810376497689)
def q11EdgeS004G028082F04LogP2 : Rat := ((14524813513562301644183968190473998815849600625 : Rat) / 42029818963268173842494982042569253156689822340721)
def q11EdgeS004G028082F04LogP3 : Rat := ((1750515044883124484716100037929589329846822892994596972872510072015625 : Rat) / 272481034231047334977026319281469875890419225139303848904828160112027093769)
def q11EdgeS004G028082F04LogP4 : Rat := ((210970207603762054208967021200969785719124869109225336135014518555835061104668339972000390625 : Rat) / 1766505682085096991470424260180041862567977626212939371047613764842219928090109327992709799414799841)
def q11EdgeS004G028082F04LogP5 : Rat := ((25425904579612525509172125570396686796695432895997762468498141601651109631345906760589658812955313513987645009765625 : Rat) / 11452328539654997688924780661876131652528946658866563470536271410290898262400301713658075352260522906750265480371902534067449)
def q11EdgeS004G028082F04LogP6 : Rat := ((3064302922362167329220471226314510678768180654409810233151225361298565999018869667207237769811655233945210199468758949143711123750244140625 : Rat) / 74245914015621189528351866446044307235159451739153804381530131973224734160394854571983855427326257271500767559035587866273184486853539818328318625361)
theorem q11EdgeS004G028082F04LogH6_exact : hsum (q11EdgeS004G028082F04LogY ^ 2) 6 0 = q11EdgeS004G028082F04LogH6 := by
  have hBridge1 : q11EdgeS004G028082F04LogY = N3.frac (347158370565) (2546181626117) := rfl
  have hInt2 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (347158370565 : Int) * (347158370565 : Int) * (6483040873175810376497689 : Int) = (120518934253345858419225 : Int) * 2546181626117 * 2546181626117 := rfl
  have hBridge6 : (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogY) = N3.frac (120518934253345858419225) (6483040873175810376497689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F04LogY ^ 2) = (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogY) := pow_two q11EdgeS004G028082F04LogY
  have hBridge8 : (q11EdgeS004G028082F04LogY ^ 2) = N3.frac (120518934253345858419225) (6483040873175810376497689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G028082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G028082F04LogH5_exact : hsum (q11EdgeS004G028082F04LogY ^ 2) 5 1 = q11EdgeS004G028082F04LogH5 := by
  have hBridge1 : q11EdgeS004G028082F04LogY = N3.frac (347158370565) (2546181626117) := rfl
  have hInt2 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (347158370565 : Int) * (347158370565 : Int) * (6483040873175810376497689 : Int) = (120518934253345858419225 : Int) * 2546181626117 * 2546181626117 := rfl
  have hBridge6 : (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogY) = N3.frac (120518934253345858419225) (6483040873175810376497689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F04LogY ^ 2) = (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogY) := pow_two q11EdgeS004G028082F04LogY
  have hBridge8 : (q11EdgeS004G028082F04LogY ^ 2) = N3.frac (120518934253345858419225) (6483040873175810376497689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120518934253345858419225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6483040873175810376497689 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G028082F04LogY ^ 2) * q11EdgeS004G028082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082F04LogY ^ 2) * q11EdgeS004G028082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082F04LogY ^ 2) * q11EdgeS004G028082F04LogH6)) = q11EdgeS004G028082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F04LogY ^ 2) 5 0 q11EdgeS004G028082F04LogH6 q11EdgeS004G028082F04LogH5 q11EdgeS004G028082F04LogH6_exact hBridge32
theorem q11EdgeS004G028082F04LogH4_exact : hsum (q11EdgeS004G028082F04LogY ^ 2) 4 2 = q11EdgeS004G028082F04LogH4 := by
  have hBridge1 : q11EdgeS004G028082F04LogY = N3.frac (347158370565) (2546181626117) := rfl
  have hInt2 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (347158370565 : Int) * (347158370565 : Int) * (6483040873175810376497689 : Int) = (120518934253345858419225 : Int) * 2546181626117 * 2546181626117 := rfl
  have hBridge6 : (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogY) = N3.frac (120518934253345858419225) (6483040873175810376497689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F04LogY ^ 2) = (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogY) := pow_two q11EdgeS004G028082F04LogY
  have hBridge8 : (q11EdgeS004G028082F04LogY ^ 2) = N3.frac (120518934253345858419225) (6483040873175810376497689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F04LogH4 = N3.frac (72398120013214026867247604) (641821046444405227273271211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71313449604933914141474579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120518934253345858419225 : Int) * (1 : Int) * (71313449604933914141474579 : Int) = (120518934253345858419225 : Int) * 6483040873175810376497689 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G028082F04LogY ^ 2) * q11EdgeS004G028082F04LogH5) = N3.frac (120518934253345858419225) (71313449604933914141474579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71313449604933914141474579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (641821046444405227273271211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71313449604933914141474579 + (120518934253345858419225 : Int) * 9) * (641821046444405227273271211 : Int) = (72398120013214026867247604 : Int) * 9 * 71313449604933914141474579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082F04LogY ^ 2) * q11EdgeS004G028082F04LogH5)) = N3.frac (72398120013214026867247604) (641821046444405227273271211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (641821046444405227273271211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (641821046444405227273271211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72398120013214026867247604 : Int) * 641821046444405227273271211 = (72398120013214026867247604 : Int) * 641821046444405227273271211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082F04LogY ^ 2) * q11EdgeS004G028082F04LogH5)) = q11EdgeS004G028082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F04LogY ^ 2) 4 1 q11EdgeS004G028082F04LogH5 q11EdgeS004G028082F04LogH4 q11EdgeS004G028082F04LogH5_exact hBridge32
theorem q11EdgeS004G028082F04LogH3_exact : hsum (q11EdgeS004G028082F04LogY ^ 2) 3 3 = q11EdgeS004G028082F04LogH3 := by
  have hBridge1 : q11EdgeS004G028082F04LogY = N3.frac (347158370565) (2546181626117) := rfl
  have hInt2 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (347158370565 : Int) * (347158370565 : Int) * (6483040873175810376497689 : Int) = (120518934253345858419225 : Int) * 2546181626117 * 2546181626117 := rfl
  have hBridge6 : (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogY) = N3.frac (120518934253345858419225) (6483040873175810376497689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F04LogY ^ 2) = (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogY) := pow_two q11EdgeS004G028082F04LogY
  have hBridge8 : (q11EdgeS004G028082F04LogY ^ 2) = N3.frac (120518934253345858419225) (6483040873175810376497689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F04LogH3 = N3.frac (469114387469457544496557774812144204638112797026631) (3236296060171649385872113617277832493065116320235517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F04LogH4 = N3.frac (72398120013214026867247604) (641821046444405227273271211) := rfl
  have hInt19 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (641821046444405227273271211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (462328008595949912267444802468261784723588045747931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120518934253345858419225 : Int) * (72398120013214026867247604 : Int) * (462328008595949912267444802468261784723588045747931 : Int) = (969482696215376032730424620554631416360678754100 : Int) * 6483040873175810376497689 * 641821046444405227273271211 := rfl
  have hBridge23 : ((q11EdgeS004G028082F04LogY ^ 2) * q11EdgeS004G028082F04LogH4) = N3.frac (969482696215376032730424620554631416360678754100) (462328008595949912267444802468261784723588045747931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (462328008595949912267444802468261784723588045747931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3236296060171649385872113617277832493065116320235517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 462328008595949912267444802468261784723588045747931 + (969482696215376032730424620554631416360678754100 : Int) * 7) * (3236296060171649385872113617277832493065116320235517 : Int) = (469114387469457544496557774812144204638112797026631 : Int) * 7 * 462328008595949912267444802468261784723588045747931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082F04LogY ^ 2) * q11EdgeS004G028082F04LogH4)) = N3.frac (469114387469457544496557774812144204638112797026631) (3236296060171649385872113617277832493065116320235517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3236296060171649385872113617277832493065116320235517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3236296060171649385872113617277832493065116320235517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (469114387469457544496557774812144204638112797026631 : Int) * 3236296060171649385872113617277832493065116320235517 = (469114387469457544496557774812144204638112797026631 : Int) * 3236296060171649385872113617277832493065116320235517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082F04LogY ^ 2) * q11EdgeS004G028082F04LogH4)) = q11EdgeS004G028082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F04LogY ^ 2) 3 2 q11EdgeS004G028082F04LogH4 q11EdgeS004G028082F04LogH3 q11EdgeS004G028082F04LogH4_exact hBridge32
theorem q11EdgeS004G028082F04LogH2_exact : hsum (q11EdgeS004G028082F04LogY ^ 2) 2 4 = q11EdgeS004G028082F04LogH2 := by
  have hBridge1 : q11EdgeS004G028082F04LogY = N3.frac (347158370565) (2546181626117) := rfl
  have hInt2 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (347158370565 : Int) * (347158370565 : Int) * (6483040873175810376497689 : Int) = (120518934253345858419225 : Int) * 2546181626117 * 2546181626117 := rfl
  have hBridge6 : (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogY) = N3.frac (120518934253345858419225) (6483040873175810376497689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F04LogY ^ 2) = (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogY) := pow_two q11EdgeS004G028082F04LogY
  have hBridge8 : (q11EdgeS004G028082F04LogY ^ 2) = N3.frac (120518934253345858419225) (6483040873175810376497689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F04LogH2 = N3.frac (21263725465894295633287233380581723525538210863520393155593060913015523125088) (104905198178953223966155132923365902217811401678631981828358841643130431101065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F04LogH3 = N3.frac (469114387469457544496557774812144204638112797026631) (3236296060171649385872113617277832493065116320235517) := rfl
  have hInt19 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3236296060171649385872113617277832493065116320235517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20981039635790644793231026584673180443562280335726396365671768328626086220213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120518934253345858419225 : Int) * (469114387469457544496557774812144204638112797026631 : Int) * (20981039635790644793231026584673180443562280335726396365671768328626086220213 : Int) = (56537166020730168011241359181708616395186105558799357984258516877887380975 : Int) * 6483040873175810376497689 * 3236296060171649385872113617277832493065116320235517 := rfl
  have hBridge23 : ((q11EdgeS004G028082F04LogY ^ 2) * q11EdgeS004G028082F04LogH3) = N3.frac (56537166020730168011241359181708616395186105558799357984258516877887380975) (20981039635790644793231026584673180443562280335726396365671768328626086220213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20981039635790644793231026584673180443562280335726396365671768328626086220213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (104905198178953223966155132923365902217811401678631981828358841643130431101065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20981039635790644793231026584673180443562280335726396365671768328626086220213 + (56537166020730168011241359181708616395186105558799357984258516877887380975 : Int) * 5) * (104905198178953223966155132923365902217811401678631981828358841643130431101065 : Int) = (21263725465894295633287233380581723525538210863520393155593060913015523125088 : Int) * 5 * 20981039635790644793231026584673180443562280335726396365671768328626086220213 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082F04LogY ^ 2) * q11EdgeS004G028082F04LogH3)) = N3.frac (21263725465894295633287233380581723525538210863520393155593060913015523125088) (104905198178953223966155132923365902217811401678631981828358841643130431101065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104905198178953223966155132923365902217811401678631981828358841643130431101065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (104905198178953223966155132923365902217811401678631981828358841643130431101065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21263725465894295633287233380581723525538210863520393155593060913015523125088 : Int) * 104905198178953223966155132923365902217811401678631981828358841643130431101065 = (21263725465894295633287233380581723525538210863520393155593060913015523125088 : Int) * 104905198178953223966155132923365902217811401678631981828358841643130431101065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082F04LogY ^ 2) * q11EdgeS004G028082F04LogH3)) = q11EdgeS004G028082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F04LogY ^ 2) 2 3 q11EdgeS004G028082F04LogH3 q11EdgeS004G028082F04LogH2 q11EdgeS004G028082F04LogH3_exact hBridge32
theorem q11EdgeS004G028082F04LogH1_exact : hsum (q11EdgeS004G028082F04LogY ^ 2) 1 5 = q11EdgeS004G028082F04LogH1 := by
  have hBridge1 : q11EdgeS004G028082F04LogY = N3.frac (347158370565) (2546181626117) := rfl
  have hInt2 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (347158370565 : Int) * (347158370565 : Int) * (6483040873175810376497689 : Int) = (120518934253345858419225 : Int) * 2546181626117 * 2546181626117 := rfl
  have hBridge6 : (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogY) = N3.frac (120518934253345858419225) (6483040873175810376497689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F04LogY ^ 2) = (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogY) := pow_two q11EdgeS004G028082F04LogY
  have hBridge8 : (q11EdgeS004G028082F04LogY ^ 2) = N3.frac (120518934253345858419225) (6483040873175810376497689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F04LogH1 = N3.frac (137558546439395654731874082627341584942111364007921931525688393808527386008335800125975770575510997837) (408062812561657405029668004101589670253202831655188994711998779678552803388815254766315963664818763271) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F04LogH2 = N3.frac (21263725465894295633287233380581723525538210863520393155593060913015523125088) (104905198178953223966155132923365902217811401678631981828358841643130431101065) := rfl
  have hInt19 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (104905198178953223966155132923365902217811401678631981828358841643130431101065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136020937520552468343222668033863223417734277218396331570666259892850934462938418255438654554939587757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120518934253345858419225 : Int) * (21263725465894295633287233380581723525538210863520393155593060913015523125088 : Int) * (136020937520552468343222668033863223417734277218396331570666259892850934462938418255438654554939587757 : Int) = (512536306281062129550471531159453841459028929841866651674044638558817181799127290179038673523803360 : Int) * 6483040873175810376497689 * 104905198178953223966155132923365902217811401678631981828358841643130431101065 := rfl
  have hBridge23 : ((q11EdgeS004G028082F04LogY ^ 2) * q11EdgeS004G028082F04LogH2) = N3.frac (512536306281062129550471531159453841459028929841866651674044638558817181799127290179038673523803360) (136020937520552468343222668033863223417734277218396331570666259892850934462938418255438654554939587757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (136020937520552468343222668033863223417734277218396331570666259892850934462938418255438654554939587757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (408062812561657405029668004101589670253202831655188994711998779678552803388815254766315963664818763271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 136020937520552468343222668033863223417734277218396331570666259892850934462938418255438654554939587757 + (512536306281062129550471531159453841459028929841866651674044638558817181799127290179038673523803360 : Int) * 3) * (408062812561657405029668004101589670253202831655188994711998779678552803388815254766315963664818763271 : Int) = (137558546439395654731874082627341584942111364007921931525688393808527386008335800125975770575510997837 : Int) * 3 * 136020937520552468343222668033863223417734277218396331570666259892850934462938418255438654554939587757 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082F04LogY ^ 2) * q11EdgeS004G028082F04LogH2)) = N3.frac (137558546439395654731874082627341584942111364007921931525688393808527386008335800125975770575510997837) (408062812561657405029668004101589670253202831655188994711998779678552803388815254766315963664818763271) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (408062812561657405029668004101589670253202831655188994711998779678552803388815254766315963664818763271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (408062812561657405029668004101589670253202831655188994711998779678552803388815254766315963664818763271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (137558546439395654731874082627341584942111364007921931525688393808527386008335800125975770575510997837 : Int) * 408062812561657405029668004101589670253202831655188994711998779678552803388815254766315963664818763271 = (137558546439395654731874082627341584942111364007921931525688393808527386008335800125975770575510997837 : Int) * 408062812561657405029668004101589670253202831655188994711998779678552803388815254766315963664818763271 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082F04LogY ^ 2) * q11EdgeS004G028082F04LogH2)) = q11EdgeS004G028082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F04LogY ^ 2) 1 4 q11EdgeS004G028082F04LogH2 q11EdgeS004G028082F04LogH1 q11EdgeS004G028082F04LogH2_exact hBridge32
theorem q11EdgeS004G028082F04LogH0_exact : hsum (q11EdgeS004G028082F04LogY ^ 2) 0 6 = q11EdgeS004G028082F04LogH0 := by
  have hBridge1 : q11EdgeS004G028082F04LogY = N3.frac (347158370565) (2546181626117) := rfl
  have hInt2 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (347158370565 : Int) * (347158370565 : Int) * (6483040873175810376497689 : Int) = (120518934253345858419225 : Int) * 2546181626117 * 2546181626117 := rfl
  have hBridge6 : (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogY) = N3.frac (120518934253345858419225) (6483040873175810376497689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F04LogY ^ 2) = (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogY) := pow_two q11EdgeS004G028082F04LogY
  have hBridge8 : (q11EdgeS004G028082F04LogY ^ 2) = N3.frac (120518934253345858419225) (6483040873175810376497689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F04LogH0 = N3.frac (887355434024873271361577123978145193857145683961127746743356530576929088733306938939797997928715452971793017226292997527932348) (881829297553434822047208110964462137244728892732725387231292898592399166204823231951671802124060263819770441988636495123193573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F04LogH1 = N3.frac (137558546439395654731874082627341584942111364007921931525688393808527386008335800125975770575510997837) (408062812561657405029668004101589670253202831655188994711998779678552803388815254766315963664818763271) := rfl
  have hInt19 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (408062812561657405029668004101589670253202831655188994711998779678552803388815254766315963664818763271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (881829297553434822047208110964462137244728892732725387231292898592399166204823231951671802124060263819770441988636495123193573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120518934253345858419225 : Int) * (137558546439395654731874082627341584942111364007921931525688393808527386008335800125975770575510997837 : Int) * (881829297553434822047208110964462137244728892732725387231292898592399166204823231951671802124060263819770441988636495123193573 : Int) = (5526136471438449314369013013683056612416791228402359512063631984529922528483706988126195804655189152022575237656502404738775 : Int) * 6483040873175810376497689 * 408062812561657405029668004101589670253202831655188994711998779678552803388815254766315963664818763271 := rfl
  have hBridge23 : ((q11EdgeS004G028082F04LogY ^ 2) * q11EdgeS004G028082F04LogH1) = N3.frac (5526136471438449314369013013683056612416791228402359512063631984529922528483706988126195804655189152022575237656502404738775) (881829297553434822047208110964462137244728892732725387231292898592399166204823231951671802124060263819770441988636495123193573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (881829297553434822047208110964462137244728892732725387231292898592399166204823231951671802124060263819770441988636495123193573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (881829297553434822047208110964462137244728892732725387231292898592399166204823231951671802124060263819770441988636495123193573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 881829297553434822047208110964462137244728892732725387231292898592399166204823231951671802124060263819770441988636495123193573 + (5526136471438449314369013013683056612416791228402359512063631984529922528483706988126195804655189152022575237656502404738775 : Int) * 1) * (881829297553434822047208110964462137244728892732725387231292898592399166204823231951671802124060263819770441988636495123193573 : Int) = (887355434024873271361577123978145193857145683961127746743356530576929088733306938939797997928715452971793017226292997527932348 : Int) * 1 * 881829297553434822047208110964462137244728892732725387231292898592399166204823231951671802124060263819770441988636495123193573 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082F04LogY ^ 2) * q11EdgeS004G028082F04LogH1)) = N3.frac (887355434024873271361577123978145193857145683961127746743356530576929088733306938939797997928715452971793017226292997527932348) (881829297553434822047208110964462137244728892732725387231292898592399166204823231951671802124060263819770441988636495123193573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (881829297553434822047208110964462137244728892732725387231292898592399166204823231951671802124060263819770441988636495123193573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (881829297553434822047208110964462137244728892732725387231292898592399166204823231951671802124060263819770441988636495123193573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (887355434024873271361577123978145193857145683961127746743356530576929088733306938939797997928715452971793017226292997527932348 : Int) * 881829297553434822047208110964462137244728892732725387231292898592399166204823231951671802124060263819770441988636495123193573 = (887355434024873271361577123978145193857145683961127746743356530576929088733306938939797997928715452971793017226292997527932348 : Int) * 881829297553434822047208110964462137244728892732725387231292898592399166204823231951671802124060263819770441988636495123193573 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082F04LogY ^ 2) * q11EdgeS004G028082F04LogH1)) = q11EdgeS004G028082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F04LogY ^ 2) 0 5 q11EdgeS004G028082F04LogH1 q11EdgeS004G028082F04LogH0 q11EdgeS004G028082F04LogH1_exact hBridge32
theorem q11EdgeS004G028082F04LogP0_exact : (q11EdgeS004G028082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G028082F04LogP0 := by
  have hBridge1 : q11EdgeS004G028082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G028082F04LogP1_exact : (q11EdgeS004G028082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G028082F04LogP1 := by
  have hBridge1 : q11EdgeS004G028082F04LogP1 = N3.frac (120518934253345858419225) (6483040873175810376497689) := rfl
  have hBridge2 : q11EdgeS004G028082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082F04LogY = N3.frac (347158370565) (2546181626117) := rfl
  have hInt4 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (347158370565 : Int) * (347158370565 : Int) * (6483040873175810376497689 : Int) = (120518934253345858419225 : Int) * 2546181626117 * 2546181626117 := rfl
  have hBridge8 : (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogY) = N3.frac (120518934253345858419225) (6483040873175810376497689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F04LogY ^ 2) = (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogY) := pow_two q11EdgeS004G028082F04LogY
  have hBridge10 : (q11EdgeS004G028082F04LogY ^ 2) = N3.frac (120518934253345858419225) (6483040873175810376497689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (120518934253345858419225 : Int) * (6483040873175810376497689 : Int) = (120518934253345858419225 : Int) * 1 * 6483040873175810376497689 := rfl
  have hBridge15 : (q11EdgeS004G028082F04LogP0 * (q11EdgeS004G028082F04LogY ^ 2)) = N3.frac (120518934253345858419225) (6483040873175810376497689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120518934253345858419225 : Int) * 6483040873175810376497689 = (120518934253345858419225 : Int) * 6483040873175810376497689 := rfl
  have hBridge19 : (q11EdgeS004G028082F04LogP0 * (q11EdgeS004G028082F04LogY ^ 2)) = q11EdgeS004G028082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F04LogY ^ 2) 0 q11EdgeS004G028082F04LogP0 q11EdgeS004G028082F04LogP1 q11EdgeS004G028082F04LogP0_exact hBridge19
theorem q11EdgeS004G028082F04LogP2_exact : (q11EdgeS004G028082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G028082F04LogP2 := by
  have hBridge1 : q11EdgeS004G028082F04LogP2 = N3.frac (14524813513562301644183968190473998815849600625) (42029818963268173842494982042569253156689822340721) := rfl
  have hBridge2 : q11EdgeS004G028082F04LogP1 = N3.frac (120518934253345858419225) (6483040873175810376497689) := rfl
  have hBridge3 : q11EdgeS004G028082F04LogY = N3.frac (347158370565) (2546181626117) := rfl
  have hInt4 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (347158370565 : Int) * (347158370565 : Int) * (6483040873175810376497689 : Int) = (120518934253345858419225 : Int) * 2546181626117 * 2546181626117 := rfl
  have hBridge8 : (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogY) = N3.frac (120518934253345858419225) (6483040873175810376497689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F04LogY ^ 2) = (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogY) := pow_two q11EdgeS004G028082F04LogY
  have hBridge10 : (q11EdgeS004G028082F04LogY ^ 2) = N3.frac (120518934253345858419225) (6483040873175810376497689) := hBridge9.trans hBridge8
  have hInt11 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42029818963268173842494982042569253156689822340721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120518934253345858419225 : Int) * (120518934253345858419225 : Int) * (42029818963268173842494982042569253156689822340721 : Int) = (14524813513562301644183968190473998815849600625 : Int) * 6483040873175810376497689 * 6483040873175810376497689 := rfl
  have hBridge15 : (q11EdgeS004G028082F04LogP1 * (q11EdgeS004G028082F04LogY ^ 2)) = N3.frac (14524813513562301644183968190473998815849600625) (42029818963268173842494982042569253156689822340721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42029818963268173842494982042569253156689822340721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42029818963268173842494982042569253156689822340721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14524813513562301644183968190473998815849600625 : Int) * 42029818963268173842494982042569253156689822340721 = (14524813513562301644183968190473998815849600625 : Int) * 42029818963268173842494982042569253156689822340721 := rfl
  have hBridge19 : (q11EdgeS004G028082F04LogP1 * (q11EdgeS004G028082F04LogY ^ 2)) = q11EdgeS004G028082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F04LogY ^ 2) 1 q11EdgeS004G028082F04LogP1 q11EdgeS004G028082F04LogP2 q11EdgeS004G028082F04LogP1_exact hBridge19
theorem q11EdgeS004G028082F04LogP3_exact : (q11EdgeS004G028082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G028082F04LogP3 := by
  have hBridge1 : q11EdgeS004G028082F04LogP3 = N3.frac (1750515044883124484716100037929589329846822892994596972872510072015625) (272481034231047334977026319281469875890419225139303848904828160112027093769) := rfl
  have hBridge2 : q11EdgeS004G028082F04LogP2 = N3.frac (14524813513562301644183968190473998815849600625) (42029818963268173842494982042569253156689822340721) := rfl
  have hBridge3 : q11EdgeS004G028082F04LogY = N3.frac (347158370565) (2546181626117) := rfl
  have hInt4 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (347158370565 : Int) * (347158370565 : Int) * (6483040873175810376497689 : Int) = (120518934253345858419225 : Int) * 2546181626117 * 2546181626117 := rfl
  have hBridge8 : (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogY) = N3.frac (120518934253345858419225) (6483040873175810376497689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F04LogY ^ 2) = (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogY) := pow_two q11EdgeS004G028082F04LogY
  have hBridge10 : (q11EdgeS004G028082F04LogY ^ 2) = N3.frac (120518934253345858419225) (6483040873175810376497689) := hBridge9.trans hBridge8
  have hInt11 : (42029818963268173842494982042569253156689822340721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (272481034231047334977026319281469875890419225139303848904828160112027093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14524813513562301644183968190473998815849600625 : Int) * (120518934253345858419225 : Int) * (272481034231047334977026319281469875890419225139303848904828160112027093769 : Int) = (1750515044883124484716100037929589329846822892994596972872510072015625 : Int) * 42029818963268173842494982042569253156689822340721 * 6483040873175810376497689 := rfl
  have hBridge15 : (q11EdgeS004G028082F04LogP2 * (q11EdgeS004G028082F04LogY ^ 2)) = N3.frac (1750515044883124484716100037929589329846822892994596972872510072015625) (272481034231047334977026319281469875890419225139303848904828160112027093769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (272481034231047334977026319281469875890419225139303848904828160112027093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (272481034231047334977026319281469875890419225139303848904828160112027093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1750515044883124484716100037929589329846822892994596972872510072015625 : Int) * 272481034231047334977026319281469875890419225139303848904828160112027093769 = (1750515044883124484716100037929589329846822892994596972872510072015625 : Int) * 272481034231047334977026319281469875890419225139303848904828160112027093769 := rfl
  have hBridge19 : (q11EdgeS004G028082F04LogP2 * (q11EdgeS004G028082F04LogY ^ 2)) = q11EdgeS004G028082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F04LogY ^ 2) 2 q11EdgeS004G028082F04LogP2 q11EdgeS004G028082F04LogP3 q11EdgeS004G028082F04LogP2_exact hBridge19
theorem q11EdgeS004G028082F04LogP4_exact : (q11EdgeS004G028082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G028082F04LogP4 := by
  have hBridge1 : q11EdgeS004G028082F04LogP4 = N3.frac (210970207603762054208967021200969785719124869109225336135014518555835061104668339972000390625) (1766505682085096991470424260180041862567977626212939371047613764842219928090109327992709799414799841) := rfl
  have hBridge2 : q11EdgeS004G028082F04LogP3 = N3.frac (1750515044883124484716100037929589329846822892994596972872510072015625) (272481034231047334977026319281469875890419225139303848904828160112027093769) := rfl
  have hBridge3 : q11EdgeS004G028082F04LogY = N3.frac (347158370565) (2546181626117) := rfl
  have hInt4 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (347158370565 : Int) * (347158370565 : Int) * (6483040873175810376497689 : Int) = (120518934253345858419225 : Int) * 2546181626117 * 2546181626117 := rfl
  have hBridge8 : (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogY) = N3.frac (120518934253345858419225) (6483040873175810376497689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F04LogY ^ 2) = (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogY) := pow_two q11EdgeS004G028082F04LogY
  have hBridge10 : (q11EdgeS004G028082F04LogY ^ 2) = N3.frac (120518934253345858419225) (6483040873175810376497689) := hBridge9.trans hBridge8
  have hInt11 : (272481034231047334977026319281469875890419225139303848904828160112027093769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1766505682085096991470424260180041862567977626212939371047613764842219928090109327992709799414799841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1750515044883124484716100037929589329846822892994596972872510072015625 : Int) * (120518934253345858419225 : Int) * (1766505682085096991470424260180041862567977626212939371047613764842219928090109327992709799414799841 : Int) = (210970207603762054208967021200969785719124869109225336135014518555835061104668339972000390625 : Int) * 272481034231047334977026319281469875890419225139303848904828160112027093769 * 6483040873175810376497689 := rfl
  have hBridge15 : (q11EdgeS004G028082F04LogP3 * (q11EdgeS004G028082F04LogY ^ 2)) = N3.frac (210970207603762054208967021200969785719124869109225336135014518555835061104668339972000390625) (1766505682085096991470424260180041862567977626212939371047613764842219928090109327992709799414799841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1766505682085096991470424260180041862567977626212939371047613764842219928090109327992709799414799841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1766505682085096991470424260180041862567977626212939371047613764842219928090109327992709799414799841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (210970207603762054208967021200969785719124869109225336135014518555835061104668339972000390625 : Int) * 1766505682085096991470424260180041862567977626212939371047613764842219928090109327992709799414799841 = (210970207603762054208967021200969785719124869109225336135014518555835061104668339972000390625 : Int) * 1766505682085096991470424260180041862567977626212939371047613764842219928090109327992709799414799841 := rfl
  have hBridge19 : (q11EdgeS004G028082F04LogP3 * (q11EdgeS004G028082F04LogY ^ 2)) = q11EdgeS004G028082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F04LogY ^ 2) 3 q11EdgeS004G028082F04LogP3 q11EdgeS004G028082F04LogP4 q11EdgeS004G028082F04LogP3_exact hBridge19
theorem q11EdgeS004G028082F04LogP5_exact : (q11EdgeS004G028082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G028082F04LogP5 := by
  have hBridge1 : q11EdgeS004G028082F04LogP5 = N3.frac (25425904579612525509172125570396686796695432895997762468498141601651109631345906760589658812955313513987645009765625) (11452328539654997688924780661876131652528946658866563470536271410290898262400301713658075352260522906750265480371902534067449) := rfl
  have hBridge2 : q11EdgeS004G028082F04LogP4 = N3.frac (210970207603762054208967021200969785719124869109225336135014518555835061104668339972000390625) (1766505682085096991470424260180041862567977626212939371047613764842219928090109327992709799414799841) := rfl
  have hBridge3 : q11EdgeS004G028082F04LogY = N3.frac (347158370565) (2546181626117) := rfl
  have hInt4 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (347158370565 : Int) * (347158370565 : Int) * (6483040873175810376497689 : Int) = (120518934253345858419225 : Int) * 2546181626117 * 2546181626117 := rfl
  have hBridge8 : (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogY) = N3.frac (120518934253345858419225) (6483040873175810376497689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F04LogY ^ 2) = (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogY) := pow_two q11EdgeS004G028082F04LogY
  have hBridge10 : (q11EdgeS004G028082F04LogY ^ 2) = N3.frac (120518934253345858419225) (6483040873175810376497689) := hBridge9.trans hBridge8
  have hInt11 : (1766505682085096991470424260180041862567977626212939371047613764842219928090109327992709799414799841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11452328539654997688924780661876131652528946658866563470536271410290898262400301713658075352260522906750265480371902534067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (210970207603762054208967021200969785719124869109225336135014518555835061104668339972000390625 : Int) * (120518934253345858419225 : Int) * (11452328539654997688924780661876131652528946658866563470536271410290898262400301713658075352260522906750265480371902534067449 : Int) = (25425904579612525509172125570396686796695432895997762468498141601651109631345906760589658812955313513987645009765625 : Int) * 1766505682085096991470424260180041862567977626212939371047613764842219928090109327992709799414799841 * 6483040873175810376497689 := rfl
  have hBridge15 : (q11EdgeS004G028082F04LogP4 * (q11EdgeS004G028082F04LogY ^ 2)) = N3.frac (25425904579612525509172125570396686796695432895997762468498141601651109631345906760589658812955313513987645009765625) (11452328539654997688924780661876131652528946658866563470536271410290898262400301713658075352260522906750265480371902534067449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11452328539654997688924780661876131652528946658866563470536271410290898262400301713658075352260522906750265480371902534067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11452328539654997688924780661876131652528946658866563470536271410290898262400301713658075352260522906750265480371902534067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25425904579612525509172125570396686796695432895997762468498141601651109631345906760589658812955313513987645009765625 : Int) * 11452328539654997688924780661876131652528946658866563470536271410290898262400301713658075352260522906750265480371902534067449 = (25425904579612525509172125570396686796695432895997762468498141601651109631345906760589658812955313513987645009765625 : Int) * 11452328539654997688924780661876131652528946658866563470536271410290898262400301713658075352260522906750265480371902534067449 := rfl
  have hBridge19 : (q11EdgeS004G028082F04LogP4 * (q11EdgeS004G028082F04LogY ^ 2)) = q11EdgeS004G028082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F04LogY ^ 2) 4 q11EdgeS004G028082F04LogP4 q11EdgeS004G028082F04LogP5 q11EdgeS004G028082F04LogP4_exact hBridge19
theorem q11EdgeS004G028082F04LogP6_exact : (q11EdgeS004G028082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G028082F04LogP6 := by
  have hBridge1 : q11EdgeS004G028082F04LogP6 = N3.frac (3064302922362167329220471226314510678768180654409810233151225361298565999018869667207237769811655233945210199468758949143711123750244140625) (74245914015621189528351866446044307235159451739153804381530131973224734160394854571983855427326257271500767559035587866273184486853539818328318625361) := rfl
  have hBridge2 : q11EdgeS004G028082F04LogP5 = N3.frac (25425904579612525509172125570396686796695432895997762468498141601651109631345906760589658812955313513987645009765625) (11452328539654997688924780661876131652528946658866563470536271410290898262400301713658075352260522906750265480371902534067449) := rfl
  have hBridge3 : q11EdgeS004G028082F04LogY = N3.frac (347158370565) (2546181626117) := rfl
  have hInt4 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (347158370565 : Int) * (347158370565 : Int) * (6483040873175810376497689 : Int) = (120518934253345858419225 : Int) * 2546181626117 * 2546181626117 := rfl
  have hBridge8 : (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogY) = N3.frac (120518934253345858419225) (6483040873175810376497689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F04LogY ^ 2) = (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogY) := pow_two q11EdgeS004G028082F04LogY
  have hBridge10 : (q11EdgeS004G028082F04LogY ^ 2) = N3.frac (120518934253345858419225) (6483040873175810376497689) := hBridge9.trans hBridge8
  have hInt11 : (11452328539654997688924780661876131652528946658866563470536271410290898262400301713658075352260522906750265480371902534067449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (74245914015621189528351866446044307235159451739153804381530131973224734160394854571983855427326257271500767559035587866273184486853539818328318625361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25425904579612525509172125570396686796695432895997762468498141601651109631345906760589658812955313513987645009765625 : Int) * (120518934253345858419225 : Int) * (74245914015621189528351866446044307235159451739153804381530131973224734160394854571983855427326257271500767559035587866273184486853539818328318625361 : Int) = (3064302922362167329220471226314510678768180654409810233151225361298565999018869667207237769811655233945210199468758949143711123750244140625 : Int) * 11452328539654997688924780661876131652528946658866563470536271410290898262400301713658075352260522906750265480371902534067449 * 6483040873175810376497689 := rfl
  have hBridge15 : (q11EdgeS004G028082F04LogP5 * (q11EdgeS004G028082F04LogY ^ 2)) = N3.frac (3064302922362167329220471226314510678768180654409810233151225361298565999018869667207237769811655233945210199468758949143711123750244140625) (74245914015621189528351866446044307235159451739153804381530131973224734160394854571983855427326257271500767559035587866273184486853539818328318625361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74245914015621189528351866446044307235159451739153804381530131973224734160394854571983855427326257271500767559035587866273184486853539818328318625361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (74245914015621189528351866446044307235159451739153804381530131973224734160394854571983855427326257271500767559035587866273184486853539818328318625361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3064302922362167329220471226314510678768180654409810233151225361298565999018869667207237769811655233945210199468758949143711123750244140625 : Int) * 74245914015621189528351866446044307235159451739153804381530131973224734160394854571983855427326257271500767559035587866273184486853539818328318625361 = (3064302922362167329220471226314510678768180654409810233151225361298565999018869667207237769811655233945210199468758949143711123750244140625 : Int) * 74245914015621189528351866446044307235159451739153804381530131973224734160394854571983855427326257271500767559035587866273184486853539818328318625361 := rfl
  have hBridge19 : (q11EdgeS004G028082F04LogP5 * (q11EdgeS004G028082F04LogY ^ 2)) = q11EdgeS004G028082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F04LogY ^ 2) 5 q11EdgeS004G028082F04LogP5 q11EdgeS004G028082F04LogP6 q11EdgeS004G028082F04LogP5_exact hBridge19
def q11EdgeS004G028082F04LogPositive : QI := ⟨((4112320996999 : Rat) / 1099511627776), ((2056160498513 : Rat) / 549755813888)⟩
theorem q11EdgeS004G028082F04LogPositive_exact : logPos q11EdgeS004G028082F04LogArgument q11EdgeS004G028082F04LogK = q11EdgeS004G028082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G028082F04LogArgument q11EdgeS004G028082F04LogK q11EdgeS004G028082F04LogDown q11EdgeS004G028082F04LogUp q11EdgeS004G028082F04LogY q11EdgeS004G028082F04LogH0 q11EdgeS004G028082F04LogP6 q11EdgeS004G028082F04LogPositive
    q11EdgeS004G028082F04LogDown_exact q11EdgeS004G028082F04LogUp_exact q11EdgeS004G028082F04LogY_exact q11EdgeS004G028082F04LogH0_exact q11EdgeS004G028082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F04LogDown = N3.frac (1446669998341) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G028082F04LogUp = N3.frac (723334999171) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G028082F04LogY = N3.frac (347158370565) (2546181626117) := rfl
  have hBridge7 : q11EdgeS004G028082F04LogH0 = N3.frac (887355434024873271361577123978145193857145683961127746743356530576929088733306938939797997928715452971793017226292997527932348) (881829297553434822047208110964462137244728892732725387231292898592399166204823231951671802124060263819770441988636495123193573) := rfl
  have hBridge8 : q11EdgeS004G028082F04LogP6 = N3.frac (3064302922362167329220471226314510678768180654409810233151225361298565999018869667207237769811655233945210199468758949143711123750244140625) (74245914015621189528351866446044307235159451739153804381530131973224734160394854571983855427326257271500767559035587866273184486853539818328318625361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1446669998341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1446669998340 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G028082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2546181626117 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2546181626116 rfl
  have hInt15 : (0 : Int) * 2546181626117 ≤ (347158370565 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 347158370565 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G028082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (881829297553434822047208110964462137244728892732725387231292898592399166204823231951671802124060263819770441988636495123193573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2245297554802216524898932870915405981808061042085023590321781860926309289383751768219247180688935617103127125796278286388384551943303346041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (347158370565 : Int) * (887355434024873271361577123978145193857145683961127746743356530576929088733306938939797997928715452971793017226292997527932348 : Int) * (2245297554802216524898932870915405981808061042085023590321781860926309289383751768219247180688935617103127125796278286388384551943303346041 : Int) = (308052866588073364566506193308831876170432743025767563359233638393938301826205136766348221591182101677223550766724852897066567005234536620 : Int) * 2546181626117 * 881829297553434822047208110964462137244728892732725387231292898592399166204823231951671802124060263819770441988636495123193573 := rfl
  have hBridge21 : (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogH0) = N3.frac (308052866588073364566506193308831876170432743025767563359233638393938301826205136766348221591182101677223550766724852897066567005234536620) (2245297554802216524898932870915405981808061042085023590321781860926309289383751768219247180688935617103127125796278286388384551943303346041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2245297554802216524898932870915405981808061042085023590321781860926309289383751768219247180688935617103127125796278286388384551943303346041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2245297554802216524898932870915405981808061042085023590321781860926309289383751768219247180688935617103127125796278286388384551943303346041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (308052866588073364566506193308831876170432743025767563359233638393938301826205136766348221591182101677223550766724852897066567005234536620 : Int) * (2245297554802216524898932870915405981808061042085023590321781860926309289383751768219247180688935617103127125796278286388384551943303346041 : Int) = (616105733176146729133012386617663752340865486051535126718467276787876603652410273532696443182364203354447101533449705794133134010469073240 : Int) * 1 * 2245297554802216524898932870915405981808061042085023590321781860926309289383751768219247180688935617103127125796278286388384551943303346041 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogH0)) = N3.frac (616105733176146729133012386617663752340865486051535126718467276787876603652410273532696443182364203354447101533449705794133134010469073240) (2245297554802216524898932870915405981808061042085023590321781860926309289383751768219247180688935617103127125796278286388384551943303346041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (74245914015621189528351866446044307235159451739153804381530131973224734160394854571983855427326257271500767559035587866273184486853539818328318625361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (189043582080837321693180807582541103838249041144980817357731310908218967528799209512893585042620605657041319904478873909620491217288684223448807078112169096153237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (347158370565 : Int) * (3064302922362167329220471226314510678768180654409810233151225361298565999018869667207237769811655233945210199468758949143711123750244140625 : Int) * (189043582080837321693180807582541103838249041144980817357731310908218967528799209512893585042620605657041319904478873909620491217288684223448807078112169096153237 : Int) = (1063798409444817710814056702568812877456453737354465102291642141661513584690502182355768478342338777961973049333992985407492455738199827880313720703125 : Int) * 2546181626117 * 74245914015621189528351866446044307235159451739153804381530131973224734160394854571983855427326257271500767559035587866273184486853539818328318625361 := rfl
  have hBridge31 : (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogP6) = N3.frac (1063798409444817710814056702568812877456453737354465102291642141661513584690502182355768478342338777961973049333992985407492455738199827880313720703125) (189043582080837321693180807582541103838249041144980817357731310908218967528799209512893585042620605657041319904478873909620491217288684223448807078112169096153237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2546181626117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (347158370565 : Int) * (347158370565 : Int) * (6483040873175810376497689 : Int) = (120518934253345858419225 : Int) * 2546181626117 * 2546181626117 := rfl
  have hBridge36 : (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogY) = N3.frac (120518934253345858419225) (6483040873175810376497689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G028082F04LogY ^ 2) = (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogY) := pow_two q11EdgeS004G028082F04LogY
  have hBridge38 : (q11EdgeS004G028082F04LogY ^ 2) = N3.frac (120518934253345858419225) (6483040873175810376497689) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6483040873175810376497689 - (120518934253345858419225 : Int) * 1) * (6483040873175810376497689 : Int) = (6362521938922464518078464 : Int) * 1 * 6483040873175810376497689 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G028082F04LogY ^ 2)) = N3.frac (6362521938922464518078464) (6483040873175810376497689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (189043582080837321693180807582541103838249041144980817357731310908218967528799209512893585042620605657041319904478873909620491217288684223448807078112169096153237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6483040873175810376497689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (185529285088806067760116414328586012056145757819162338536727120419027001497517537014639979285223702406322691675731840007141720552794472303180148537339969181581312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6362521938922464518078464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1063798409444817710814056702568812877456453737354465102291642141661513584690502182355768478342338777961973049333992985407492455738199827880313720703125 : Int) * 6483040873175810376497689 * (185529285088806067760116414328586012056145757819162338536727120419027001497517537014639979285223702406322691675731840007141720552794472303180148537339969181581312 : Int) = (1063798409444817710814056702568812877456453737354465102291642141661513584690502182355768478342338777961973049333992985407492455738199827880313720703125 : Int) * 189043582080837321693180807582541103838249041144980817357731310908218967528799209512893585042620605657041319904478873909620491217288684223448807078112169096153237 * (6362521938922464518078464 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogP6) / ((1 : Rat) - (q11EdgeS004G028082F04LogY ^ 2))) = N3.frac (1063798409444817710814056702568812877456453737354465102291642141661513584690502182355768478342338777961973049333992985407492455738199827880313720703125) (185529285088806067760116414328586012056145757819162338536727120419027001497517537014639979285223702406322691675731840007141720552794472303180148537339969181581312) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (185529285088806067760116414328586012056145757819162338536727120419027001497517537014639979285223702406322691675731840007141720552794472303180148537339969181581312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (92764642544403033880058207164293006028072878909581169268363560209513500748758768507319989642611851203161345837865920003570860276397236151590074268669984590790656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1063798409444817710814056702568812877456453737354465102291642141661513584690502182355768478342338777961973049333992985407492455738199827880313720703125 : Int) * (92764642544403033880058207164293006028072878909581169268363560209513500748758768507319989642611851203161345837865920003570860276397236151590074268669984590790656 : Int) = (1063798409444817710814056702568812877456453737354465102291642141661513584690502182355768478342338777961973049333992985407492455738199827880313720703125 : Int) * 1 * 185529285088806067760116414328586012056145757819162338536727120419027001497517537014639979285223702406322691675731840007141720552794472303180148537339969181581312 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogP6) / ((1 : Rat) - (q11EdgeS004G028082F04LogY ^ 2)))) = N3.frac (1063798409444817710814056702568812877456453737354465102291642141661513584690502182355768478342338777961973049333992985407492455738199827880313720703125) (92764642544403033880058207164293006028072878909581169268363560209513500748758768507319989642611851203161345837865920003570860276397236151590074268669984590790656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G028082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G028082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G028082F04LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G028082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((723334999171 : Int) * 1099511627776 - (1446669998341 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G028082F04LogUp - q11EdgeS004G028082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1446669998341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1446669998341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1446669998341 : Int) = (1 : Int) * 1099511627776 * (1446669998341 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G028082F04LogUp - q11EdgeS004G028082F04LogDown) / q11EdgeS004G028082F04LogDown) = N3.frac (1) (1446669998341) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2245297554802216524898932870915405981808061042085023590321781860926309289383751768219247180688935617103127125796278286388384551943303346041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (92764642544403033880058207164293006028072878909581169268363560209513500748758768507319989642611851203161345837865920003570860276397236151590074268669984590790656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7142877475919033608764481951650561464161611676037750033663994136132539557654425175063639202481112542643423629515675840274956241282587183672435718687588813490880512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((616105733176146729133012386617663752340865486051535126718467276787876603652410273532696443182364203354447101533449705794133134010469073240 : Int) * 92764642544403033880058207164293006028072878909581169268363560209513500748758768507319989642611851203161345837865920003570860276397236151590074268669984590790656 - (1063798409444817710814056702568812877456453737354465102291642141661513584690502182355768478342338777961973049333992985407492455738199827880313720703125 : Int) * 2245297554802216524898932870915405981808061042085023590321781860926309289383751768219247180688935617103127125796278286388384551943303346041) * (7142877475919033608764481951650561464161611676037750033663994136132539557654425175063639202481112542643423629515675840274956241282587183672435718687588813490880512 : Int) = (1959993121932659352800473012125076258222271926637193793864154557935518831861628597861803088150572067143423088113309198930968469094448494192286794226836215347211055 : Int) * 2245297554802216524898932870915405981808061042085023590321781860926309289383751768219247180688935617103127125796278286388384551943303346041 * 92764642544403033880058207164293006028072878909581169268363560209513500748758768507319989642611851203161345837865920003570860276397236151590074268669984590790656 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogP6) / ((1 : Rat) - (q11EdgeS004G028082F04LogY ^ 2))))) = N3.frac (1959993121932659352800473012125076258222271926637193793864154557935518831861628597861803088150572067143423088113309198930968469094448494192286794226836215347211055) (7142877475919033608764481951650561464161611676037750033663994136132539557654425175063639202481112542643423629515675840274956241282587183672435718687588813490880512) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G028082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7142877475919033608764481951650561464161611676037750033663994136132539557654425175063639202481112542643423629515675840274956241282587183672435718687588813490880512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (681197879402068482281158633389526506820832412341856959692382253278020816579287068849910660026656393303243983222549041774268745544680326812022754544028169011200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1959993121932659352800473012125076258222271926637193793864154557935518831861628597861803088150572067143423088113309198930968469094448494192286794226836215347211055 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 7142877475919033608764481951650561464161611676037750033663994136132539557654425175063639202481112542643423629515675840274956241282587183672435718687588813490880512) * (681197879402068482281158633389526506820832412341856959692382253278020816579287068849910660026656393303243983222549041774268745544680326812022754544028169011200000000000000000000 : Int) = (2547771457626795131293116470275758860321727874631800162593980513456533923038361752758754666699233256113024296167225249097954902325604644387370019188253097064379063099658561801727 : Int) * 7142877475919033608764481951650561464161611676037750033663994136132539557654425175063639202481112542643423629515675840274956241282587183672435718687588813490880512 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogP6) / ((1 : Rat) - (q11EdgeS004G028082F04LogY ^ 2))))) + ((q11EdgeS004G028082F04LogK : Rat) * L2.lo)) = N3.frac (2547771457626795131293116470275758860321727874631800162593980513456533923038361752758754666699233256113024296167225249097954902325604644387370019188253097064379063099658561801727) (681197879402068482281158633389526506820832412341856959692382253278020816579287068849910660026656393303243983222549041774268745544680326812022754544028169011200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2245297554802216524898932870915405981808061042085023590321781860926309289383751768219247180688935617103127125796278286388384551943303346041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (92764642544403033880058207164293006028072878909581169268363560209513500748758768507319989642611851203161345837865920003570860276397236151590074268669984590790656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7142877475919033608764481951650561464161611676037750033663994136132539557654425175063639202481112542643423629515675840274956241282587183672435718687588813490880512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((616105733176146729133012386617663752340865486051535126718467276787876603652410273532696443182364203354447101533449705794133134010469073240 : Int) * 92764642544403033880058207164293006028072878909581169268363560209513500748758768507319989642611851203161345837865920003570860276397236151590074268669984590790656 + (1063798409444817710814056702568812877456453737354465102291642141661513584690502182355768478342338777961973049333992985407492455738199827880313720703125 : Int) * 2245297554802216524898932870915405981808061042085023590321781860926309289383751768219247180688935617103127125796278286388384551943303346041) * (7142877475919033608764481951650561464161611676037750033663994136132539557654425175063639202481112542643423629515675840274956241282587183672435718687588813490880512 : Int) = (1959993122096484307854974939590440990417869109765487669416742183688431721677501689904140424233360412808143259919453048528403388847202332375969567720404528335492305 : Int) * 2245297554802216524898932870915405981808061042085023590321781860926309289383751768219247180688935617103127125796278286388384551943303346041 * 92764642544403033880058207164293006028072878909581169268363560209513500748758768507319989642611851203161345837865920003570860276397236151590074268669984590790656 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogP6) / ((1 : Rat) - (q11EdgeS004G028082F04LogY ^ 2))))) = N3.frac (1959993122096484307854974939590440990417869109765487669416742183688431721677501689904140424233360412808143259919453048528403388847202332375969567720404528335492305) (7142877475919033608764481951650561464161611676037750033663994136132539557654425175063639202481112542643423629515675840274956241282587183672435718687588813490880512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7142877475919033608764481951650561464161611676037750033663994136132539557654425175063639202481112542643423629515675840274956241282587183672435718687588813490880512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1446669998341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (7142877475919033608764481951650561464161611676037750033663994136132539557654425175063639202481112542643423629515675840274956241282587183672435718687588813490880512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1959993122096484307854974939590440990417869109765487669416742183688431721677501689904140424233360412808143259919453048528403388847202332375969567720404528335492305 : Int) * 1446669998341 + (1 : Int) * 7142877475919033608764481951650561464161611676037750033663994136132539557654425175063639202481112542643423629515675840274956241282587183672435718687588813490880512) * (7142877475919033608764481951650561464161611676037750033663994136132539557654425175063639202481112542643423629515675840274956241282587183672435718687588813490880512 : Int) = (1959993122101421769393619054904489853847440211601995006696704733946003845944573443460049141718561738273128440706400893271891641364861485581662035492540702965961937 : Int) * 7142877475919033608764481951650561464161611676037750033663994136132539557654425175063639202481112542643423629515675840274956241282587183672435718687588813490880512 * 1446669998341 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogP6) / ((1 : Rat) - (q11EdgeS004G028082F04LogY ^ 2))))) + ((q11EdgeS004G028082F04LogUp - q11EdgeS004G028082F04LogDown) / q11EdgeS004G028082F04LogDown)) = N3.frac (1959993122101421769393619054904489853847440211601995006696704733946003845944573443460049141718561738273128440706400893271891641364861485581662035492540702965961937) (7142877475919033608764481951650561464161611676037750033663994136132539557654425175063639202481112542643423629515675840274956241282587183672435718687588813490880512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G028082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7142877475919033608764481951650561464161611676037750033663994136132539557654425175063639202481112542643423629515675840274956241282587183672435718687588813490880512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (681197879402068482281158633389526506820832412341856959692382253278020816579287068849910660026656393303243983222549041774268745544680326812022754544028169011200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1959993122101421769393619054904489853847440211601995006696704733946003845944573443460049141718561738273128440706400893271891641364861485581662035492540702965961937 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 7142877475919033608764481951650561464161611676037750033663994136132539557654425175063639202481112542643423629515675840274956241282587183672435718687588813490880512) * (681197879402068482281158633389526506820832412341856959692382253278020816579287068849910660026656393303243983222549041774268745544680326812022754544028169011200000000000000000000 : Int) = (2547771457642889569524475993110442160689940640775890244777184995953813449200629897011427696728173628294442099798578365806151570036671021129804522979310438023652693298465128428033 : Int) * 7142877475919033608764481951650561464161611676037750033663994136132539557654425175063639202481112542643423629515675840274956241282587183672435718687588813490880512 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogP6) / ((1 : Rat) - (q11EdgeS004G028082F04LogY ^ 2))))) + ((q11EdgeS004G028082F04LogUp - q11EdgeS004G028082F04LogDown) / q11EdgeS004G028082F04LogDown)) + ((q11EdgeS004G028082F04LogK : Rat) * L2.hi)) = N3.frac (2547771457642889569524475993110442160689940640775890244777184995953813449200629897011427696728173628294442099798578365806151570036671021129804522979310438023652693298465128428033) (681197879402068482281158633389526506820832412341856959692382253278020816579287068849910660026656393303243983222549041774268745544680326812022754544028169011200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (681197879402068482281158633389526506820832412341856959692382253278020816579287068849910660026656393303243983222549041774268745544680326812022754544028169011200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (4112320996999 : Int) * 681197879402068482281158633389526506820832412341856959692382253278020816579287068849910660026656393303243983222549041774268745544680326812022754544028169011200000000000000000000 ≤ (2547771457626795131293116470275758860321727874631800162593980513456533923038361752758754666699233256113024296167225249097954902325604644387370019188253097064379063099658561801727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150897684837088923561168852014314712563968525624636784133185574062330762625840484212543214750282486361647169606522746199809657424266866924339301450290738010601396431949137969152 rfl
  have hInt114 : (2547771457626795131293116470275758860321727874631800162593980513456533923038361752758754666699233256113024296167225249097954902325604644387370019188253097064379063099658561801727 : Int) * 1099511627776 < ((4112320996999 : Int)+1) * 681197879402068482281158633389526506820832412341856959692382253278020816579287068849910660026656393303243983222549041774268745544680326812022754544028169011200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 530300194564979558719989781375211794256863886717220175559196679215690053953446584637367445276373906941596813616026295574459088120413459887683453093737431000598603568050862030847 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogP6) / ((1 : Rat) - (q11EdgeS004G028082F04LogY ^ 2))))) + ((q11EdgeS004G028082F04LogK : Rat) * L2.lo))) = N3.frac (4112320996999) 1099511627776 := root129_rdn_cert (4112320996999 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (681197879402068482281158633389526506820832412341856959692382253278020816579287068849910660026656393303243983222549041774268745544680326812022754544028169011200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((4112320997026 : Int)-1) * 681197879402068482281158633389526506820832412341856959692382253278020816579287068849910660026656393303243983222549041774268745544680326812022754544028169011200000000000000000000 < (2547771457642889569524475993110442160689940640775890244777184995953813449200629897011427696728173628294442099798578365806151570036671021129804522979310438023652693298465128428033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135774798285703825692321721184184206214435028369132230574760291187215131011678980329223059691173510733092787100468576602394214119207926184047633590744806201879960279455899844607 rfl
  have hInt118 : (2547771457642889569524475993110442160689940640775890244777184995953813449200629897011427696728173628294442099798578365806151570036671021129804522979310438023652693298465128428033 : Int) * 1099511627776 ≤ (4112320997026 : Int) * 681197879402068482281158633389526506820832412341856959692382253278020816579287068849910660026656393303243983222549041774268745544680326812022754544028169011200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 545423081116364656588836912205342300606397383972724729117621962090805685567608088520687600335482882570151196122080465171874531425472400627975120953283362809320039720544100155392 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogP6) / ((1 : Rat) - (q11EdgeS004G028082F04LogY ^ 2))))) + ((q11EdgeS004G028082F04LogUp - q11EdgeS004G028082F04LogDown) / q11EdgeS004G028082F04LogDown)) + ((q11EdgeS004G028082F04LogK : Rat) * L2.hi))) = N3.frac (4112320997026) 1099511627776 := root129_rup_cert (4112320997026 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G028082F04LogPositive.lo = N3.frac (4112320996999) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G028082F04LogPositive.hi = N3.frac (2056160498513) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (4112320996999 : Int) * 1099511627776 = (4112320996999 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogP6) / ((1 : Rat) - (q11EdgeS004G028082F04LogY ^ 2))))) + ((q11EdgeS004G028082F04LogK : Rat) * L2.lo))) = q11EdgeS004G028082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (4112320997026 : Int) * 549755813888 = (2056160498513 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G028082F04LogY * q11EdgeS004G028082F04LogP6) / ((1 : Rat) - (q11EdgeS004G028082F04LogY ^ 2))))) + ((q11EdgeS004G028082F04LogUp - q11EdgeS004G028082F04LogDown) / q11EdgeS004G028082F04LogDown)) + ((q11EdgeS004G028082F04LogK : Rat) * L2.hi))) = q11EdgeS004G028082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G028082F04LogValue : QI := ⟨((4112320996999 : Rat) / 1099511627776), ((2056160498513 : Rat) / 549755813888)⟩
theorem q11EdgeS004G028082F04LogValue_exact : logI q11EdgeS004G028082F04LogArgument = q11EdgeS004G028082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G028082F04LogArgument q11EdgeS004G028082F04LogK q11EdgeS004G028082F04LogPositive q11EdgeS004G028082F04LogValue q11EdgeS004G028082F04LogK_exact q11EdgeS004G028082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F04LogArgument = N3.frac (1594733088162518574513016145767963742361556841) (37876372454591236829372080539739446025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37876372454591236829372080539739446025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37876372454591236829372080539739446024999999 rfl
  have hInt7 : (0 : Int) * 37876372454591236829372080539739446025000000 < (1594733088162518574513016145767963742361556841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1594733088162518574513016145767963742361556840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G028082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082F04LogPositive.lo = N3.frac (4112320996999) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G028082F04LogPositive.hi = N3.frac (2056160498513) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G028082F04LogValue.lo = N3.frac (4112320996999) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G028082F04LogValue.hi = N3.frac (2056160498513) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4112320996999 : Int) * 1099511627776 = (4112320996999 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G028082F04LogPositive.lo = q11EdgeS004G028082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2056160498513 : Int) * 549755813888 = (2056160498513 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G028082F04LogPositive.hi = q11EdgeS004G028082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G028082F04AtanMagnitude : Rat := ((39553314798279578474221 : Rat) / 5501670349150000000000)
def q11EdgeS004G028082F04AtanReduced : Rat := ((5501670349150000000000 : Rat) / 39553314798279578474221)
def q11EdgeS004G028082F04AtanRatio : Rat := ((-17546633401679578474221 : Rat) / 163714929542268313896884)
def q11EdgeS004G028082F04AtanDown : Rat := ((-117843421535 : Rat) / 1099511627776)
def q11EdgeS004G028082F04AtanUp : Rat := ((-58921710767 : Rat) / 549755813888)
def q11EdgeS004G028082F04AtanIndex : Nat := 1
theorem q11EdgeS004G028082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G028082F04AtanArgument = q11EdgeS004G028082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G028082F04AtanArgument = N3.frac (39553314798279578474221) (5501670349150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt5 : (0 : Int) * 5501670349150000000000 ≤ (39553314798279578474221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39553314798279578474221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G028082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G028082F04AtanMagnitude = N3.frac (39553314798279578474221) (5501670349150000000000) := rfl
  have hInt8 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39553314798279578474221 : Int) * 5501670349150000000000 = (39553314798279578474221 : Int) * 5501670349150000000000 := rfl
  have hBridge11 : q11EdgeS004G028082F04AtanArgument = q11EdgeS004G028082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G028082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G028082F04AtanMagnitude = q11EdgeS004G028082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G028082F04AtanMagnitude = N3.frac (39553314798279578474221) (5501670349150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt5 : (1 : Int) * 5501670349150000000000 < (39553314798279578474221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34051644449129578474220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G028082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39553314798279578474221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39553314798279578474221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5501670349150000000000 * (39553314798279578474221 : Int) = (5501670349150000000000 : Int) * 1 * (39553314798279578474221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G028082F04AtanMagnitude) = N3.frac (5501670349150000000000) (39553314798279578474221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G028082F04AtanReduced = N3.frac (5501670349150000000000) (39553314798279578474221) := rfl
  have hInt14 : (39553314798279578474221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (39553314798279578474221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5501670349150000000000 : Int) * 39553314798279578474221 = (5501670349150000000000 : Int) * 39553314798279578474221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G028082F04AtanMagnitude) = q11EdgeS004G028082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G028082F04AtanIndex_exact : atIdx q11EdgeS004G028082F04AtanReduced = q11EdgeS004G028082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G028082F04AtanReduced = N3.frac (5501670349150000000000) (39553314798279578474221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (39553314798279578474221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39553314798279578474220 rfl
  have hInt12 : (1 : Int) * 39553314798279578474221 ≤ (5501670349150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4460047994920421525779 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (39553314798279578474221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39553314798279578474220 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (5501670349150000000000 : Int) * 8 < (3 : Int) * 39553314798279578474221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74646581601638735422662 rfl
  have hBridge25 : q11EdgeS004G028082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G028082F04AtanIndex]
theorem q11EdgeS004G028082F04AtanRatio_exact : (q11EdgeS004G028082F04AtanReduced - (q11EdgeS004G028082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G028082F04AtanReduced * ((q11EdgeS004G028082F04AtanIndex : Rat) / 4)) = q11EdgeS004G028082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G028082F04AtanReduced = N3.frac (5501670349150000000000) (39553314798279578474221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G028082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G028082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G028082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G028082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (39553314798279578474221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (158213259193118313896884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5501670349150000000000 : Int) * 4 - (1 : Int) * 39553314798279578474221) * (158213259193118313896884 : Int) = (-17546633401679578474221 : Int) * 39553314798279578474221 * 4 := rfl
  have hBridge16 : (q11EdgeS004G028082F04AtanReduced - ((q11EdgeS004G028082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-17546633401679578474221) (158213259193118313896884) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (39553314798279578474221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39553314798279578474221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5501670349150000000000 : Int) * (1 : Int) * (39553314798279578474221 : Int) = (1375417587287500000000 : Int) * 39553314798279578474221 * 4 := rfl
  have hBridge22 : (q11EdgeS004G028082F04AtanReduced * ((q11EdgeS004G028082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1375417587287500000000) (39553314798279578474221) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39553314798279578474221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39553314798279578474221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 39553314798279578474221 + (1375417587287500000000 : Int) * 1) * (39553314798279578474221 : Int) = (40928732385567078474221 : Int) * 1 * 39553314798279578474221 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G028082F04AtanReduced * ((q11EdgeS004G028082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (40928732385567078474221) (39553314798279578474221) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (158213259193118313896884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39553314798279578474221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (163714929542268313896884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40928732385567078474221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-17546633401679578474221 : Int) * 39553314798279578474221 * (163714929542268313896884 : Int) = (-17546633401679578474221 : Int) * 158213259193118313896884 * (40928732385567078474221 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G028082F04AtanReduced - ((q11EdgeS004G028082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082F04AtanReduced * ((q11EdgeS004G028082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-17546633401679578474221) (163714929542268313896884) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G028082F04AtanRatio = N3.frac (-17546633401679578474221) (163714929542268313896884) := rfl
  have hInt35 : (163714929542268313896884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (163714929542268313896884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-17546633401679578474221 : Int) * 163714929542268313896884 = (-17546633401679578474221 : Int) * 163714929542268313896884 := rfl
  have hBridge38 : ((q11EdgeS004G028082F04AtanReduced - ((q11EdgeS004G028082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082F04AtanReduced * ((q11EdgeS004G028082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G028082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G028082F04AtanDown_exact : rdn q11EdgeS004G028082F04AtanRatio = q11EdgeS004G028082F04AtanDown := by
  have hBridge1 : q11EdgeS004G028082F04AtanRatio = N3.frac (-17546633401679578474221) (163714929542268313896884) := rfl
  have hInt2 : 0 < (163714929542268313896884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-117843421535 : Int) * 163714929542268313896884 ≤ (-17546633401679578474221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152904134055937571434444 rfl
  have hInt4 : (-17546633401679578474221 : Int) * 1099511627776 < ((-117843421535 : Int)+1) * 163714929542268313896884 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10810795486330742462439 rfl
  have hBridge5 : (rdn q11EdgeS004G028082F04AtanRatio) = N3.frac (-117843421535) 1099511627776 := root129_rdn_cert (-117843421535 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082F04AtanDown = N3.frac (-117843421535) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-117843421535 : Int) * 1099511627776 = (-117843421535 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G028082F04AtanRatio) = q11EdgeS004G028082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G028082F04AtanUp_exact : rup q11EdgeS004G028082F04AtanRatio = q11EdgeS004G028082F04AtanUp := by
  have hBridge1 : q11EdgeS004G028082F04AtanRatio = N3.frac (-17546633401679578474221) (163714929542268313896884) := rfl
  have hInt2 : 0 < (163714929542268313896884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-117843421534 : Int)-1) * 163714929542268313896884 < (-17546633401679578474221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152904134055937571434443 rfl
  have hInt4 : (-17546633401679578474221 : Int) * 1099511627776 ≤ (-117843421534 : Int) * 163714929542268313896884 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10810795486330742462440 rfl
  have hBridge5 : (rup q11EdgeS004G028082F04AtanRatio) = N3.frac (-117843421534) 1099511627776 := root129_rup_cert (-117843421534 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082F04AtanUp = N3.frac (-58921710767) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-117843421534 : Int) * 549755813888 = (-58921710767 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G028082F04AtanRatio) = q11EdgeS004G028082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G028082F04AtanH0 : Rat := ((254670563682797988874379753031892370260105989764051298191462122162265113510737974202625736285709238060275660236977124431799 : Rat) / (99 * 2 ^ 400))
def q11EdgeS004G028082F04AtanH1 : Rat := ((70005703712824967750742713153772645540744252916005265685224518524891810409597611338993923599551753 : Rat) / (99 * 2 ^ 320))
def q11EdgeS004G028082F04AtanH2 : Rat := ((173495346102165113363737349033694606048503221304800654526651123805122983699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS004G028082F04AtanH3 : Rat := ((143408101822001155295365862673685679317435221732799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G028082F04AtanH4 : Rat := ((13173200367769239605961911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G028082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082F04AtanP1 : Rat := ((13887071999075701756225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G028082F04AtanP2 : Rat := ((192850768707512407479300373643445549326250625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G028082F04AtanP3 : Rat := ((2678132510118320116731370353531291161548855900137906412807003890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G028082F04AtanP4 : Rat := ((37191418991078446804397849056806436002174520112712128966554571455726676135875720312890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G028082F04AtanP5 : Rat := ((516479913276897785163888855722443373995995988363754609210595689878893467710361999118166505943132101818837890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G028082F04AtanP6 : Rat := ((7172393741752654002424555411308013430711775232682237852512841787079449831146826453172907509866284003328267641703523654483886962890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G028082F04AtanH6_exact : hsum (-q11EdgeS004G028082F04AtanDown ^ 2) 6 0 = q11EdgeS004G028082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G028082F04AtanDown = N3.frac (-117843421535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117843421535 : Int) * (-117843421535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13887071999075701756225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanDown) = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F04AtanDown ^ 2) = (q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanDown) := pow_two q11EdgeS004G028082F04AtanDown
  have hBridge8 : (q11EdgeS004G028082F04AtanDown ^ 2) = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F04AtanDown ^ 2)) = N3.frac (-13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G028082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G028082F04AtanH5_exact : hsum (-q11EdgeS004G028082F04AtanDown ^ 2) 5 1 = q11EdgeS004G028082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G028082F04AtanDown = N3.frac (-117843421535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117843421535 : Int) * (-117843421535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13887071999075701756225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanDown) = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F04AtanDown ^ 2) = (q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanDown) := pow_two q11EdgeS004G028082F04AtanDown
  have hBridge8 : (q11EdgeS004G028082F04AtanDown ^ 2) = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F04AtanDown ^ 2)) = N3.frac (-13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13887071999075701756225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F04AtanDown ^ 2)) * q11EdgeS004G028082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082F04AtanDown ^ 2)) * q11EdgeS004G028082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082F04AtanDown ^ 2)) * q11EdgeS004G028082F04AtanH6)) = q11EdgeS004G028082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F04AtanDown ^ 2) 5 0 q11EdgeS004G028082F04AtanH6 q11EdgeS004G028082F04AtanH5 q11EdgeS004G028082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a1ff8c29b7782e64 : q11EdgeS004G028082F04AtanH4 = N3.frac (13173200367769239605961911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G028082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F04AtanH4_exact : hsum (-q11EdgeS004G028082F04AtanDown ^ 2) 4 2 = q11EdgeS004G028082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G028082F04AtanDown = N3.frac (-117843421535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117843421535 : Int) * (-117843421535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13887071999075701756225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanDown) = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F04AtanDown ^ 2) = (q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanDown) := pow_two q11EdgeS004G028082F04AtanDown
  have hBridge8 : (q11EdgeS004G028082F04AtanDown ^ 2) = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F04AtanDown ^ 2)) = N3.frac (-13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F04AtanH4 = N3.frac (13173200367769239605961911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a1ff8c29b7782e64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13887071999075701756225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13887071999075701756225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F04AtanDown ^ 2)) * q11EdgeS004G028082F04AtanH5) = N3.frac (-13887071999075701756225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13887071999075701756225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13173200367769239605961911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082F04AtanDown ^ 2)) * q11EdgeS004G028082F04AtanH5)) = N3.frac (13173200367769239605961911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13173200367769239605961911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13173200367769239605961911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082F04AtanDown ^ 2)) * q11EdgeS004G028082F04AtanH5)) = q11EdgeS004G028082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F04AtanDown ^ 2) 4 1 q11EdgeS004G028082F04AtanH5 q11EdgeS004G028082F04AtanH4 q11EdgeS004G028082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_afd5ff4c62ec80bb : q11EdgeS004G028082F04AtanH3 = N3.frac (143408101822001155295365862673685679317435221732799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G028082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F04AtanH3_exact : hsum (-q11EdgeS004G028082F04AtanDown ^ 2) 3 3 = q11EdgeS004G028082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G028082F04AtanDown = N3.frac (-117843421535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117843421535 : Int) * (-117843421535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13887071999075701756225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanDown) = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F04AtanDown ^ 2) = (q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanDown) := pow_two q11EdgeS004G028082F04AtanDown
  have hBridge8 : (q11EdgeS004G028082F04AtanDown ^ 2) = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F04AtanDown ^ 2)) = N3.frac (-13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F04AtanH3 = N3.frac (143408101822001155295365862673685679317435221732799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_afd5ff4c62ec80bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F04AtanH4 = N3.frac (13173200367769239605961911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a1ff8c29b7782e64
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13887071999075701756225 : Int) * (13173200367769239605961911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-182937181965461943828419395032334232643157145975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F04AtanDown ^ 2)) * q11EdgeS004G028082F04AtanH4) = N3.frac (-182937181965461943828419395032334232643157145975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-182937181965461943828419395032334232643157145975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143408101822001155295365862673685679317435221732799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082F04AtanDown ^ 2)) * q11EdgeS004G028082F04AtanH4)) = N3.frac (143408101822001155295365862673685679317435221732799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143408101822001155295365862673685679317435221732799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143408101822001155295365862673685679317435221732799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082F04AtanDown ^ 2)) * q11EdgeS004G028082F04AtanH4)) = q11EdgeS004G028082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F04AtanDown ^ 2) 3 2 q11EdgeS004G028082F04AtanH4 q11EdgeS004G028082F04AtanH3 q11EdgeS004G028082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ae43db2d4ad63f79 : q11EdgeS004G028082F04AtanH2 = N3.frac (173495346102165113363737349033694606048503221304800654526651123805122983699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G028082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F04AtanH2_exact : hsum (-q11EdgeS004G028082F04AtanDown ^ 2) 2 4 = q11EdgeS004G028082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G028082F04AtanDown = N3.frac (-117843421535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117843421535 : Int) * (-117843421535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13887071999075701756225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanDown) = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F04AtanDown ^ 2) = (q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanDown) := pow_two q11EdgeS004G028082F04AtanDown
  have hBridge8 : (q11EdgeS004G028082F04AtanDown ^ 2) = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F04AtanDown ^ 2)) = N3.frac (-13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F04AtanH2 = N3.frac (173495346102165113363737349033694606048503221304800654526651123805122983699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ae43db2d4ad63f79
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F04AtanH3 = N3.frac (143408101822001155295365862673685679317435221732799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_afd5ff4c62ec80bb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13887071999075701756225 : Int) * (143408101822001155295365862673685679317435221732799 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-284502662178987053001820707970865403683536897177124465477578024569274825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F04AtanDown ^ 2)) * q11EdgeS004G028082F04AtanH3) = N3.frac (-284502662178987053001820707970865403683536897177124465477578024569274825) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-284502662178987053001820707970865403683536897177124465477578024569274825 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173495346102165113363737349033694606048503221304800654526651123805122983699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082F04AtanDown ^ 2)) * q11EdgeS004G028082F04AtanH3)) = N3.frac (173495346102165113363737349033694606048503221304800654526651123805122983699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173495346102165113363737349033694606048503221304800654526651123805122983699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173495346102165113363737349033694606048503221304800654526651123805122983699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082F04AtanDown ^ 2)) * q11EdgeS004G028082F04AtanH3)) = q11EdgeS004G028082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F04AtanDown ^ 2) 2 3 q11EdgeS004G028082F04AtanH3 q11EdgeS004G028082F04AtanH2 q11EdgeS004G028082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f958fdba694a1711 : q11EdgeS004G028082F04AtanH1 = N3.frac (70005703712824967750742713153772645540744252916005265685224518524891810409597611338993923599551753) (((99 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G028082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F04AtanH1_exact : hsum (-q11EdgeS004G028082F04AtanDown ^ 2) 1 5 = q11EdgeS004G028082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G028082F04AtanDown = N3.frac (-117843421535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117843421535 : Int) * (-117843421535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13887071999075701756225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanDown) = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F04AtanDown ^ 2) = (q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanDown) := pow_two q11EdgeS004G028082F04AtanDown
  have hBridge8 : (q11EdgeS004G028082F04AtanDown ^ 2) = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F04AtanDown ^ 2)) = N3.frac (-13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F04AtanH1 = N3.frac (70005703712824967750742713153772645540744252916005265685224518524891810409597611338993923599551753) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f958fdba694a1711
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F04AtanH2 = N3.frac (173495346102165113363737349033694606048503221304800654526651123805122983699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ae43db2d4ad63f79
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13887071999075701756225 : Int) * (173495346102165113363737349033694606048503221304800654526651123805122983699 : Int) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (-481868472565064968293003149822574241144996321764275723027854533241440541163526811763825269355255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F04AtanDown ^ 2)) * q11EdgeS004G028082F04AtanH2) = N3.frac (-481868472565064968293003149822574241144996321764275723027854533241440541163526811763825269355255) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 320 : Nat) : Int) + (-481868472565064968293003149822574241144996321764275723027854533241440541163526811763825269355255 : Int) * 3) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (70005703712824967750742713153772645540744252916005265685224518524891810409597611338993923599551753 : Int) * 3 * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082F04AtanDown ^ 2)) * q11EdgeS004G028082F04AtanH2)) = N3.frac (70005703712824967750742713153772645540744252916005265685224518524891810409597611338993923599551753) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (70005703712824967750742713153772645540744252916005265685224518524891810409597611338993923599551753 : Int) * ((99 * 2 ^ 320 : Nat) : Int) = (70005703712824967750742713153772645540744252916005265685224518524891810409597611338993923599551753 : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082F04AtanDown ^ 2)) * q11EdgeS004G028082F04AtanH2)) = q11EdgeS004G028082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F04AtanDown ^ 2) 1 4 q11EdgeS004G028082F04AtanH2 q11EdgeS004G028082F04AtanH1 q11EdgeS004G028082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8bff470a7f3f331b : q11EdgeS004G028082F04AtanH0 = N3.frac (254670563682797988874379753031892370260105989764051298191462122162265113510737974202625736285709238060275660236977124431799) (((99 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G028082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F04AtanH0_exact : hsum (-q11EdgeS004G028082F04AtanDown ^ 2) 0 6 = q11EdgeS004G028082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G028082F04AtanDown = N3.frac (-117843421535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117843421535 : Int) * (-117843421535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13887071999075701756225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanDown) = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F04AtanDown ^ 2) = (q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanDown) := pow_two q11EdgeS004G028082F04AtanDown
  have hBridge8 : (q11EdgeS004G028082F04AtanDown ^ 2) = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F04AtanDown ^ 2)) = N3.frac (-13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F04AtanH0 = N3.frac (254670563682797988874379753031892370260105989764051298191462122162265113510737974202625736285709238060275660236977124431799) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8bff470a7f3f331b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F04AtanH1 = N3.frac (70005703712824967750742713153772645540744252916005265685224518524891810409597611338993923599551753) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f958fdba694a1711
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13887071999075701756225 : Int) * (70005703712824967750742713153772645540744252916005265685224518524891810409597611338993923599551753 : Int) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (-972174247805961501556244996405805298534883726041829578773154135259001068929304065709153689024407251878753788324877412425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F04AtanDown ^ 2)) * q11EdgeS004G028082F04AtanH1) = N3.frac (-972174247805961501556244996405805298534883726041829578773154135259001068929304065709153689024407251878753788324877412425) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 400 : Nat) : Int) + (-972174247805961501556244996405805298534883726041829578773154135259001068929304065709153689024407251878753788324877412425 : Int) * 1) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (254670563682797988874379753031892370260105989764051298191462122162265113510737974202625736285709238060275660236977124431799 : Int) * 1 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082F04AtanDown ^ 2)) * q11EdgeS004G028082F04AtanH1)) = N3.frac (254670563682797988874379753031892370260105989764051298191462122162265113510737974202625736285709238060275660236977124431799) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (254670563682797988874379753031892370260105989764051298191462122162265113510737974202625736285709238060275660236977124431799 : Int) * ((99 * 2 ^ 400 : Nat) : Int) = (254670563682797988874379753031892370260105989764051298191462122162265113510737974202625736285709238060275660236977124431799 : Int) * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082F04AtanDown ^ 2)) * q11EdgeS004G028082F04AtanH1)) = q11EdgeS004G028082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F04AtanDown ^ 2) 0 5 q11EdgeS004G028082F04AtanH1 q11EdgeS004G028082F04AtanH0 q11EdgeS004G028082F04AtanH1_exact hBridge33
theorem q11EdgeS004G028082F04AtanP0_exact : (q11EdgeS004G028082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G028082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G028082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_69fac4ed78e34b5e : q11EdgeS004G028082F04AtanP1 = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G028082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F04AtanP1_exact : (q11EdgeS004G028082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G028082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G028082F04AtanP1 = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_69fac4ed78e34b5e
  have hBridge2 : q11EdgeS004G028082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082F04AtanDown = N3.frac (-117843421535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117843421535 : Int) * (-117843421535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13887071999075701756225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanDown) = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F04AtanDown ^ 2) = (q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanDown) := pow_two q11EdgeS004G028082F04AtanDown
  have hBridge10 : (q11EdgeS004G028082F04AtanDown ^ 2) = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13887071999075701756225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13887071999075701756225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F04AtanP0 * (q11EdgeS004G028082F04AtanDown ^ 2)) = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13887071999075701756225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13887071999075701756225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F04AtanP0 * (q11EdgeS004G028082F04AtanDown ^ 2)) = q11EdgeS004G028082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F04AtanDown ^ 2) 0 q11EdgeS004G028082F04AtanP0 q11EdgeS004G028082F04AtanP1 q11EdgeS004G028082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f09e57259a9cdab0 : q11EdgeS004G028082F04AtanP2 = N3.frac (192850768707512407479300373643445549326250625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G028082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F04AtanP2_exact : (q11EdgeS004G028082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G028082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G028082F04AtanP2 = N3.frac (192850768707512407479300373643445549326250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f09e57259a9cdab0
  have hBridge2 : q11EdgeS004G028082F04AtanP1 = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_69fac4ed78e34b5e
  have hBridge3 : q11EdgeS004G028082F04AtanDown = N3.frac (-117843421535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117843421535 : Int) * (-117843421535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13887071999075701756225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanDown) = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F04AtanDown ^ 2) = (q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanDown) := pow_two q11EdgeS004G028082F04AtanDown
  have hBridge10 : (q11EdgeS004G028082F04AtanDown ^ 2) = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13887071999075701756225 : Int) * (13887071999075701756225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (192850768707512407479300373643445549326250625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F04AtanP1 * (q11EdgeS004G028082F04AtanDown ^ 2)) = N3.frac (192850768707512407479300373643445549326250625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (192850768707512407479300373643445549326250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (192850768707512407479300373643445549326250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F04AtanP1 * (q11EdgeS004G028082F04AtanDown ^ 2)) = q11EdgeS004G028082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F04AtanDown ^ 2) 1 q11EdgeS004G028082F04AtanP1 q11EdgeS004G028082F04AtanP2 q11EdgeS004G028082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6b5531b5557b5a24 : q11EdgeS004G028082F04AtanP3 = N3.frac (2678132510118320116731370353531291161548855900137906412807003890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G028082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F04AtanP3_exact : (q11EdgeS004G028082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G028082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G028082F04AtanP3 = N3.frac (2678132510118320116731370353531291161548855900137906412807003890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6b5531b5557b5a24
  have hBridge2 : q11EdgeS004G028082F04AtanP2 = N3.frac (192850768707512407479300373643445549326250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f09e57259a9cdab0
  have hBridge3 : q11EdgeS004G028082F04AtanDown = N3.frac (-117843421535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117843421535 : Int) * (-117843421535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13887071999075701756225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanDown) = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F04AtanDown ^ 2) = (q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanDown) := pow_two q11EdgeS004G028082F04AtanDown
  have hBridge10 : (q11EdgeS004G028082F04AtanDown ^ 2) = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (192850768707512407479300373643445549326250625 : Int) * (13887071999075701756225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2678132510118320116731370353531291161548855900137906412807003890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F04AtanP2 * (q11EdgeS004G028082F04AtanDown ^ 2)) = N3.frac (2678132510118320116731370353531291161548855900137906412807003890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2678132510118320116731370353531291161548855900137906412807003890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2678132510118320116731370353531291161548855900137906412807003890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F04AtanP2 * (q11EdgeS004G028082F04AtanDown ^ 2)) = q11EdgeS004G028082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F04AtanDown ^ 2) 2 q11EdgeS004G028082F04AtanP2 q11EdgeS004G028082F04AtanP3 q11EdgeS004G028082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_de8a1f835775e23a : q11EdgeS004G028082F04AtanP4 = N3.frac (37191418991078446804397849056806436002174520112712128966554571455726676135875720312890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G028082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F04AtanP4_exact : (q11EdgeS004G028082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G028082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G028082F04AtanP4 = N3.frac (37191418991078446804397849056806436002174520112712128966554571455726676135875720312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_de8a1f835775e23a
  have hBridge2 : q11EdgeS004G028082F04AtanP3 = N3.frac (2678132510118320116731370353531291161548855900137906412807003890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6b5531b5557b5a24
  have hBridge3 : q11EdgeS004G028082F04AtanDown = N3.frac (-117843421535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117843421535 : Int) * (-117843421535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13887071999075701756225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanDown) = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F04AtanDown ^ 2) = (q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanDown) := pow_two q11EdgeS004G028082F04AtanDown
  have hBridge10 : (q11EdgeS004G028082F04AtanDown ^ 2) = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2678132510118320116731370353531291161548855900137906412807003890625 : Int) * (13887071999075701756225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (37191418991078446804397849056806436002174520112712128966554571455726676135875720312890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F04AtanP3 * (q11EdgeS004G028082F04AtanDown ^ 2)) = N3.frac (37191418991078446804397849056806436002174520112712128966554571455726676135875720312890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37191418991078446804397849056806436002174520112712128966554571455726676135875720312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (37191418991078446804397849056806436002174520112712128966554571455726676135875720312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F04AtanP3 * (q11EdgeS004G028082F04AtanDown ^ 2)) = q11EdgeS004G028082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F04AtanDown ^ 2) 3 q11EdgeS004G028082F04AtanP3 q11EdgeS004G028082F04AtanP4 q11EdgeS004G028082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b5e9f17805272f4d : q11EdgeS004G028082F04AtanP5 = N3.frac (516479913276897785163888855722443373995995988363754609210595689878893467710361999118166505943132101818837890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G028082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F04AtanP5_exact : (q11EdgeS004G028082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G028082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G028082F04AtanP5 = N3.frac (516479913276897785163888855722443373995995988363754609210595689878893467710361999118166505943132101818837890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b5e9f17805272f4d
  have hBridge2 : q11EdgeS004G028082F04AtanP4 = N3.frac (37191418991078446804397849056806436002174520112712128966554571455726676135875720312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_de8a1f835775e23a
  have hBridge3 : q11EdgeS004G028082F04AtanDown = N3.frac (-117843421535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117843421535 : Int) * (-117843421535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13887071999075701756225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanDown) = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F04AtanDown ^ 2) = (q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanDown) := pow_two q11EdgeS004G028082F04AtanDown
  have hBridge10 : (q11EdgeS004G028082F04AtanDown ^ 2) = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37191418991078446804397849056806436002174520112712128966554571455726676135875720312890625 : Int) * (13887071999075701756225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (516479913276897785163888855722443373995995988363754609210595689878893467710361999118166505943132101818837890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F04AtanP4 * (q11EdgeS004G028082F04AtanDown ^ 2)) = N3.frac (516479913276897785163888855722443373995995988363754609210595689878893467710361999118166505943132101818837890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (516479913276897785163888855722443373995995988363754609210595689878893467710361999118166505943132101818837890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (516479913276897785163888855722443373995995988363754609210595689878893467710361999118166505943132101818837890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F04AtanP4 * (q11EdgeS004G028082F04AtanDown ^ 2)) = q11EdgeS004G028082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F04AtanDown ^ 2) 4 q11EdgeS004G028082F04AtanP4 q11EdgeS004G028082F04AtanP5 q11EdgeS004G028082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e7abb2f56b7f2e50 : q11EdgeS004G028082F04AtanP6 = N3.frac (7172393741752654002424555411308013430711775232682237852512841787079449831146826453172907509866284003328267641703523654483886962890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G028082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F04AtanP6_exact : (q11EdgeS004G028082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G028082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G028082F04AtanP6 = N3.frac (7172393741752654002424555411308013430711775232682237852512841787079449831146826453172907509866284003328267641703523654483886962890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e7abb2f56b7f2e50
  have hBridge2 : q11EdgeS004G028082F04AtanP5 = N3.frac (516479913276897785163888855722443373995995988363754609210595689878893467710361999118166505943132101818837890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b5e9f17805272f4d
  have hBridge3 : q11EdgeS004G028082F04AtanDown = N3.frac (-117843421535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117843421535 : Int) * (-117843421535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13887071999075701756225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanDown) = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F04AtanDown ^ 2) = (q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanDown) := pow_two q11EdgeS004G028082F04AtanDown
  have hBridge10 : (q11EdgeS004G028082F04AtanDown ^ 2) = N3.frac (13887071999075701756225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (516479913276897785163888855722443373995995988363754609210595689878893467710361999118166505943132101818837890625 : Int) * (13887071999075701756225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7172393741752654002424555411308013430711775232682237852512841787079449831146826453172907509866284003328267641703523654483886962890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F04AtanP5 * (q11EdgeS004G028082F04AtanDown ^ 2)) = N3.frac (7172393741752654002424555411308013430711775232682237852512841787079449831146826453172907509866284003328267641703523654483886962890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7172393741752654002424555411308013430711775232682237852512841787079449831146826453172907509866284003328267641703523654483886962890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7172393741752654002424555411308013430711775232682237852512841787079449831146826453172907509866284003328267641703523654483886962890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F04AtanP5 * (q11EdgeS004G028082F04AtanDown ^ 2)) = q11EdgeS004G028082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F04AtanDown ^ 2) 5 q11EdgeS004G028082F04AtanP5 q11EdgeS004G028082F04AtanP6 q11EdgeS004G028082F04AtanP5_exact hBridge19
def q11EdgeS004G028082F04AtanSeries : QI := ⟨((-471657884301806729577495744293257524099510718279536441537371578846987499592034034189677791757109855035339420902161841384514068251363940741601909777097597770045 : Rat) / (1287 * 2 ^ 520)), ((-471657884297621685748252440212277489549283705608615111497482798134367525398200498629865184835659669792867212279176072527597669328362481896824490010761429657283 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS004G028082F04AtanShifted : QI := ⟨((291125630007213867793862946518918412944183469669637865354473796613066864857682365851804445372732156636930853126970214414341395801609530127171985774681664405660693873053147807 : Rat) / (613689422607421875 * 2 ^ 520)), ((291125630009209452204567701667600115202011571304301963669958102921767621052619218322099588976287344139579179466938447937315495569181119935193147695654394772057017446361455969 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G028082F04AtanPositive : QI := ⟨((3017641938342290109220142102313171092930764544971687544599725086602891972402338160621986974980839420358517509961326279835574392353637750837250248301290597248440828229659402911 : Rat) / (613689422607421875 * 2 ^ 520)), ((3017641938344285693641378991742758631655360084455894443187466438694736289557437503069131429074326648241502757823353109984181470027389765173743566745199713866986236340486528353 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS004G028082F04AtanValue : QI := ⟨((98446701043 : Rat) / 68719476736), ((787573608345 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5d5e4934449933f6 : q11EdgeS004G028082F04AtanSeries.lo = N3.frac (-471657884301806729577495744293257524099510718279536441537371578846987499592034034189677791757109855035339420902161841384514068251363940741601909777097597770045) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c97382f568fcc74a : q11EdgeS004G028082F04AtanSeries.hi = N3.frac (-471657884297621685748252440212277489549283705608615111497482798134367525398200498629865184835659669792867212279176072527597669328362481896824490010761429657283) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F04AtanSeries_exact : atser q11EdgeS004G028082F04AtanRatio = q11EdgeS004G028082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G028082F04AtanRatio q11EdgeS004G028082F04AtanDown q11EdgeS004G028082F04AtanUp q11EdgeS004G028082F04AtanH0 q11EdgeS004G028082F04AtanP6 q11EdgeS004G028082F04AtanSeries
    q11EdgeS004G028082F04AtanDown_exact q11EdgeS004G028082F04AtanUp_exact q11EdgeS004G028082F04AtanH0_exact q11EdgeS004G028082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F04AtanDown = N3.frac (-117843421535) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G028082F04AtanUp = N3.frac (-58921710767) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G028082F04AtanH0 = N3.frac (254670563682797988874379753031892370260105989764051298191462122162265113510737974202625736285709238060275660236977124431799) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8bff470a7f3f331b
  have hBridge7 : q11EdgeS004G028082F04AtanP6 = N3.frac (7172393741752654002424555411308013430711775232682237852512841787079449831146826453172907509866284003328267641703523654483886962890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e7abb2f56b7f2e50
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-117843421535 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117843421534 rfl
  have hBridge11 : q11EdgeS004G028082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (-117843421535 : Int) * (254670563682797988874379753031892370260105989764051298191462122162265113510737974202625736285709238060275660236977124431799 : Int) * (((99 * 2 ^ 440 : Nat) : Int) : Int) = (-30011250588628025431173773398206486887311967745543492322140453999953473441870518842891980144956578937180730367606533268568636915391465 : Int) * 1099511627776 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanH0) = N3.frac (-30011250588628025431173773398206486887311967745543492322140453999953473441870518842891980144956578937180730367606533268568636915391465) (((99 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G028082F04AtanDown) = N3.frac (117843421535) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-117843421535) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (117843421535 : Int) * (7172393741752654002424555411308013430711775232682237852512841787079449831146826453172907509866284003328267641703523654483886962890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (845219419124353935312721795369735532438809243833145663960803973715566322987720042198743877926739677288240386682568683510188384233210823974609375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G028082F04AtanDown) * q11EdgeS004G028082F04AtanP6) = N3.frac (845219419124353935312721795369735532438809243833145663960803973715566322987720042198743877926739677288240386682568683510188384233210823974609375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (845219419124353935312721795369735532438809243833145663960803973715566322987720042198743877926739677288240386682568683510188384233210823974609375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (845219419124353935312721795369735532438809243833145663960803973715566322987720042198743877926739677288240386682568683510188384233210823974609375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G028082F04AtanDown) * q11EdgeS004G028082F04AtanP6) / (13 : Rat)) = N3.frac (845219419124353935312721795369735532438809243833145663960803973715566322987720042198743877926739677288240386682568683510188384233210823974609375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt33 : ((-30011250588628025431173773398206486887311967745543492322140453999953473441870518842891980144956578937180730367606533268568636915391465 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (845219419124353935312721795369735532438809243833145663960803973715566322987720042198743877926739677288240386682568683510188384233210823974609375 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-471657884301806729577495744293257524099510718279536441537371578846987499592034034189677791757109855035339420902161841384514068251363940741601909777097597770045 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanH0) - (((-q11EdgeS004G028082F04AtanDown) * q11EdgeS004G028082F04AtanP6) / (13 : Rat))) = N3.frac (-471657884301806729577495744293257524099510718279536441537371578846987499592034034189677791757109855035339420902161841384514068251363940741601909777097597770045) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt38 : ((-30011250588628025431173773398206486887311967745543492322140453999953473441870518842891980144956578937180730367606533268568636915391465 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (845219419124353935312721795369735532438809243833145663960803973715566322987720042198743877926739677288240386682568683510188384233210823974609375 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-471657884301639376132509122214065605184027510644113557307092616005523260405238352057726223188754503747509926446058769787950919652028923441523734033950625113795 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanH0) + (((-q11EdgeS004G028082F04AtanDown) * q11EdgeS004G028082F04AtanP6) / (13 : Rat))) = N3.frac (-471657884301639376132509122214065605184027510644113557307092616005523260405238352057726223188754503747509926446058769787950919652028923441523734033950625113795) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-58921710767 : Int) * 1099511627776 - (-117843421535 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G028082F04AtanUp - q11EdgeS004G028082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt48 : ((-471657884301639376132509122214065605184027510644113557307092616005523260405238352057726223188754503747509926446058769787950919652028923441523734033950625113795 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 520 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (-471657884297621685748252440212277489549283705608615111497482798134367525398200498629865184835659669792867212279176072527597669328362481896824490010761429657283 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanH0) + (((-q11EdgeS004G028082F04AtanDown) * q11EdgeS004G028082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G028082F04AtanUp - q11EdgeS004G028082F04AtanDown)) = N3.frac (-471657884297621685748252440212277489549283705608615111497482798134367525398200498629865184835659669792867212279176072527597669328362481896824490010761429657283) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G028082F04AtanSeries.lo = N3.frac (-471657884301806729577495744293257524099510718279536441537371578846987499592034034189677791757109855035339420902161841384514068251363940741601909777097597770045) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d5e4934449933f6
  have hBridge53 : q11EdgeS004G028082F04AtanSeries.hi = N3.frac (-471657884297621685748252440212277489549283705608615111497482798134367525398200498629865184835659669792867212279176072527597669328362481896824490010761429657283) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c97382f568fcc74a
  have hInt54 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt56 : (-471657884301806729577495744293257524099510718279536441537371578846987499592034034189677791757109855035339420902161841384514068251363940741601909777097597770045 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (-471657884301806729577495744293257524099510718279536441537371578846987499592034034189677791757109855035339420902161841384514068251363940741601909777097597770045 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanH0) - (((-q11EdgeS004G028082F04AtanDown) * q11EdgeS004G028082F04AtanP6) / (13 : Rat))) = q11EdgeS004G028082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt60 : (-471657884297621685748252440212277489549283705608615111497482798134367525398200498629865184835659669792867212279176072527597669328362481896824490010761429657283 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (-471657884297621685748252440212277489549283705608615111497482798134367525398200498629865184835659669792867212279176072527597669328362481896824490010761429657283 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G028082F04AtanDown * q11EdgeS004G028082F04AtanH0) + (((-q11EdgeS004G028082F04AtanDown) * q11EdgeS004G028082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G028082F04AtanUp - q11EdgeS004G028082F04AtanDown)) = q11EdgeS004G028082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0dcc4dd41e84f587 : q11EdgeS004G028082F04AtanShifted.lo = N3.frac (291125630007213867793862946518918412944183469669637865354473796613066864857682365851804445372732156636930853126970214414341395801609530127171985774681664405660693873053147807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_92c82c87dad439d3 : q11EdgeS004G028082F04AtanShifted.hi = N3.frac (291125630009209452204567701667600115202011571304301963669958102921767621052619218322099588976287344139579179466938447937315495569181119935193147695654394772057017446361455969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F04AtanShifted_exact : atanS q11EdgeS004G028082F04AtanReduced = q11EdgeS004G028082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G028082F04AtanReduced q11EdgeS004G028082F04AtanRatio q11EdgeS004G028082F04AtanIndex q11EdgeS004G028082F04AtanSeries q11EdgeS004G028082F04AtanShifted
    q11EdgeS004G028082F04AtanIndex_exact q11EdgeS004G028082F04AtanRatio_exact q11EdgeS004G028082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G028082F04AtanSeries.lo = N3.frac (-471657884301806729577495744293257524099510718279536441537371578846987499592034034189677791757109855035339420902161841384514068251363940741601909777097597770045) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d5e4934449933f6
  have hBridge9 : q11EdgeS004G028082F04AtanSeries.hi = N3.frac (-471657884297621685748252440212277489549283705608615111497482798134367525398200498629865184835659669792867212279176072527597669328362481896824490010761429657283) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c97382f568fcc74a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (-471657884301806729577495744293257524099510718279536441537371578846987499592034034189677791757109855035339420902161841384514068251363940741601909777097597770045 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (291125630007213867793862946518918412944183469669637865354473796613066864857682365851804445372732156636930853126970214414341395801609530127171985774681664405660693873053147807 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G028082F04AtanSeries.lo) = N3.frac (291125630007213867793862946518918412944183469669637865354473796613066864857682365851804445372732156636930853126970214414341395801609530127171985774681664405660693873053147807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (-471657884297621685748252440212277489549283705608615111497482798134367525398200498629865184835659669792867212279176072527597669328362481896824490010761429657283 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (291125630009209452204567701667600115202011571304301963669958102921767621052619218322099588976287344139579179466938447937315495569181119935193147695654394772057017446361455969 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G028082F04AtanSeries.hi) = N3.frac (291125630009209452204567701667600115202011571304301963669958102921767621052619218322099588976287344139579179466938447937315495569181119935193147695654394772057017446361455969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G028082F04AtanShifted.lo = N3.frac (291125630007213867793862946518918412944183469669637865354473796613066864857682365851804445372732156636930853126970214414341395801609530127171985774681664405660693873053147807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0dcc4dd41e84f587
  have hBridge21 : q11EdgeS004G028082F04AtanShifted.hi = N3.frac (291125630009209452204567701667600115202011571304301963669958102921767621052619218322099588976287344139579179466938447937315495569181119935193147695654394772057017446361455969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92c82c87dad439d3
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (291125630007213867793862946518918412944183469669637865354473796613066864857682365851804445372732156636930853126970214414341395801609530127171985774681664405660693873053147807 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (291125630007213867793862946518918412944183469669637865354473796613066864857682365851804445372732156636930853126970214414341395801609530127171985774681664405660693873053147807 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G028082F04AtanSeries.lo) = q11EdgeS004G028082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (291125630009209452204567701667600115202011571304301963669958102921767621052619218322099588976287344139579179466938447937315495569181119935193147695654394772057017446361455969 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (291125630009209452204567701667600115202011571304301963669958102921767621052619218322099588976287344139579179466938447937315495569181119935193147695654394772057017446361455969 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G028082F04AtanSeries.hi) = q11EdgeS004G028082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G028082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4a2757e1b33dba94 : q11EdgeS004G028082F04AtanPositive.lo = N3.frac (3017641938342290109220142102313171092930764544971687544599725086602891972402338160621986974980839420358517509961326279835574392353637750837250248301290597248440828229659402911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5aa14cb7be435f0e : q11EdgeS004G028082F04AtanPositive.hi = N3.frac (3017641938344285693641378991742758631655360084455894443187466438694736289557437503069131429074326648241502757823353109984181470027389765173743566745199713866986236340486528353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F04AtanPositive_exact : atanP q11EdgeS004G028082F04AtanMagnitude = q11EdgeS004G028082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G028082F04AtanMagnitude q11EdgeS004G028082F04AtanReduced q11EdgeS004G028082F04AtanShifted q11EdgeS004G028082F04AtanPositive
    q11EdgeS004G028082F04AtanReduced_exact q11EdgeS004G028082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F04AtanMagnitude = N3.frac (39553314798279578474221) (5501670349150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt7 : (1 : Int) * 5501670349150000000000 < (39553314798279578474221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34051644449129578474220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G028082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G028082F04AtanShifted.lo = N3.frac (291125630007213867793862946518918412944183469669637865354473796613066864857682365851804445372732156636930853126970214414341395801609530127171985774681664405660693873053147807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0dcc4dd41e84f587
  have hBridge24 : q11EdgeS004G028082F04AtanShifted.hi = N3.frac (291125630009209452204567701667600115202011571304301963669958102921767621052619218322099588976287344139579179466938447937315495569181119935193147695654394772057017446361455969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92c82c87dad439d3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (291125630009209452204567701667600115202011571304301963669958102921767621052619218322099588976287344139579179466938447937315495569181119935193147695654394772057017446361455969 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (3017641938342290109220142102313171092930764544971687544599725086602891972402338160621986974980839420358517509961326279835574392353637750837250248301290597248440828229659402911 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G028082F04AtanShifted.hi) = N3.frac (3017641938342290109220142102313171092930764544971687544599725086602891972402338160621986974980839420358517509961326279835574392353637750837250248301290597248440828229659402911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (291125630007213867793862946518918412944183469669637865354473796613066864857682365851804445372732156636930853126970214414341395801609530127171985774681664405660693873053147807 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (3017641938344285693641378991742758631655360084455894443187466438694736289557437503069131429074326648241502757823353109984181470027389765173743566745199713866986236340486528353 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G028082F04AtanShifted.lo) = N3.frac (3017641938344285693641378991742758631655360084455894443187466438694736289557437503069131429074326648241502757823353109984181470027389765173743566745199713866986236340486528353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G028082F04AtanPositive.lo = N3.frac (3017641938342290109220142102313171092930764544971687544599725086602891972402338160621986974980839420358517509961326279835574392353637750837250248301290597248440828229659402911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a2757e1b33dba94
  have hBridge46 : q11EdgeS004G028082F04AtanPositive.hi = N3.frac (3017641938344285693641378991742758631655360084455894443187466438694736289557437503069131429074326648241502757823353109984181470027389765173743566745199713866986236340486528353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5aa14cb7be435f0e
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (3017641938342290109220142102313171092930764544971687544599725086602891972402338160621986974980839420358517509961326279835574392353637750837250248301290597248440828229659402911 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (3017641938342290109220142102313171092930764544971687544599725086602891972402338160621986974980839420358517509961326279835574392353637750837250248301290597248440828229659402911 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G028082F04AtanShifted.hi) = q11EdgeS004G028082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (3017641938344285693641378991742758631655360084455894443187466438694736289557437503069131429074326648241502757823353109984181470027389765173743566745199713866986236340486528353 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (3017641938344285693641378991742758631655360084455894443187466438694736289557437503069131429074326648241502757823353109984181470027389765173743566745199713866986236340486528353 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G028082F04AtanShifted.lo) = q11EdgeS004G028082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G028082F04AtanValue_exact : atanI q11EdgeS004G028082F04AtanArgument = q11EdgeS004G028082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G028082F04AtanArgument q11EdgeS004G028082F04AtanMagnitude q11EdgeS004G028082F04AtanPositive q11EdgeS004G028082F04AtanValue
    q11EdgeS004G028082F04AtanMagnitude_exact q11EdgeS004G028082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F04AtanArgument = N3.frac (39553314798279578474221) (5501670349150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt7 : (0 : Int) * 5501670349150000000000 ≤ (39553314798279578474221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39553314798279578474221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G028082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082F04AtanPositive.lo = N3.frac (3017641938342290109220142102313171092930764544971687544599725086602891972402338160621986974980839420358517509961326279835574392353637750837250248301290597248440828229659402911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a2757e1b33dba94
  have hBridge10 : q11EdgeS004G028082F04AtanPositive.hi = N3.frac (3017641938344285693641378991742758631655360084455894443187466438694736289557437503069131429074326648241502757823353109984181470027389765173743566745199713866986236340486528353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5aa14cb7be435f0e
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1575147216688 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (3017641938342290109220142102313171092930764544971687544599725086602891972402338160621986974980839420358517509961326279835574392353637750837250248301290597248440828229659402911 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1235494239618921381112290877659033506814673290707741282070527923503089901777271646076323307443127854757414915226454527023803667400873825615653858708647996810422456737842855936 rfl
  have hInt13 : (3017641938342290109220142102313171092930764544971687544599725086602891972402338160621986974980839420358517509961326279835574392353637750837250248301290597248440828229659402911 : Int) * 1099511627776 < ((1575147216688 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 870932616562245912241196692249526547636735865920970909961970071866772196209136429991060996968591470369180666009630378670627637186403424814163048795115459189577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS004G028082F04AtanPositive.lo) = N3.frac (1575147216688) 1099511627776 := root129_rdn_cert (1575147216688 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1575147216690 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (3017641938344285693641378991742758631655360084455894443187466438694736289557437503069131429074326648241502757823353109984181470027389765173743566745199713866986236340486528353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1323235658796353247783526147115950037872470644655078687808917737311707276837913533349987412918372860602763209270809573430917115290253737196273117067959082116188161206206332927 rfl
  have hInt17 : (3017641938344285693641378991742758631655360084455894443187466438694736289557437503069131429074326648241502757823353109984181470027389765173743566745199713866986236340486528353 : Int) * 1099511627776 ≤ (1575147216690 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 783191197384814045569961422792610016578938511973633504223580258058154821148494542717396891493346464523832371965275332263514189297023513233543790435804373883811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS004G028082F04AtanPositive.hi) = N3.frac (1575147216690) 1099511627776 := root129_rup_cert (1575147216690 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G028082F04AtanValue.lo = N3.frac (98446701043) (68719476736) := rfl
  have hBridge20 : q11EdgeS004G028082F04AtanValue.hi = N3.frac (787573608345) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1575147216688 : Int) * 68719476736 = (98446701043 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G028082F04AtanPositive.lo) = q11EdgeS004G028082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1575147216690 : Int) * 549755813888 = (787573608345 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G028082F04AtanPositive.hi) = q11EdgeS004G028082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G028082F04 : EV := ⟨⟨((7556339939809 : Rat) / 1099511627776), ((3778169969949 : Rat) / 549755813888)⟩, ⟨((4112320996999 : Rat) / 2199023255552), ((2056160498513 : Rat) / 1099511627776)⟩, ⟨((98446701043 : Rat) / 68719476736), ((787573608345 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G028082F04AtU_exact : edge q11EdgeS004G028082F04U q11EdgeS004G028082Y = q11EdgeS004G028082F04 := by
  refine q11Edge082_exact q11EdgeS004G028082F04U q11EdgeS004G028082Y q11EdgeS004G028082F04LogArgument q11EdgeS004G028082F04AtanArgument q11EdgeS004G028082F04LogValue q11EdgeS004G028082F04AtanValue q11EdgeS004G028082F04
    q11EdgeS004G028082F04LogArgument_exact q11EdgeS004G028082F04AtanArgument_exact q11EdgeS004G028082F04LogValue_exact q11EdgeS004G028082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F04U = N3.frac (39553314798279578474221) (6154378315848907645000) := rfl
  have hBridge5 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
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
  have hInt17 : 0 < (6154378315848907645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6154378315848907644999 rfl
  have hInt18 : (0 : Int) * 6154378315848907645000 ≤ (39553314798279578474221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39553314798279578474221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G028082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1230875663169781529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1230875663169781528 rfl
  have hInt22 : (0 : Int) * 1230875663169781529 ≤ (1100334069830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1100334069830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G028082F04LogValue.lo = N3.frac (4112320996999) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G028082F04LogValue.hi = N3.frac (2056160498513) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4112320996999 : Int) * (2199023255552 : Int) = (4112320996999 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F04LogValue.lo) = N3.frac (4112320996999) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2056160498513 : Int) * (1099511627776 : Int) = (2056160498513 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F04LogValue.hi) = N3.frac (2056160498513) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G028082F04AtanValue.lo = N3.frac (98446701043) (68719476736) := rfl
  have hBridge37 : q11EdgeS004G028082F04AtanValue.hi = N3.frac (787573608345) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4112320996999 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1913297741447 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F04LogValue.lo) - (1 : Rat)) = N3.frac (1913297741447) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39553314798279578474221 : Int) * (1913297741447 : Int) * (13533621040016699808050881495040000 : Int) = (75677267870290519895990237612737787 : Int) * 6154378315848907645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F04LogValue.lo) - (1 : Rat))) = N3.frac (75677267870290519895990237612737787) (13533621040016699808050881495040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (660821339844565420314984448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1100334069830000000 : Int) * (98446701043 : Int) * (660821339844565420314984448 : Int) = (846283275156105436192890625 : Int) * 1230875663169781529 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS004G028082Y * q11EdgeS004G028082F04AtanValue.lo) = N3.frac (846283275156105436192890625) (660821339844565420314984448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (660821339844565420314984448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((75677267870290519895990237612737787 : Int) * 660821339844565420314984448 + (846283275156105436192890625 : Int) * 13533621040016699808050881495040000) * (13533621040016699808050881495040000 : Int) = (93009149345487559229220637612737787 : Int) * 13533621040016699808050881495040000 * 660821339844565420314984448 := rfl
  have hBridge57 : ((q11EdgeS004G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F04AtanValue.lo)) = N3.frac (93009149345487559229220637612737787) (13533621040016699808050881495040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2056160498513 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (956648870737 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F04LogValue.hi) - (1 : Rat)) = N3.frac (956648870737) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6766810520008349904025440747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (39553314798279578474221 : Int) * (956648870737 : Int) * (6766810520008349904025440747520000 : Int) = (37838633935679229697771893115770877 : Int) * 6154378315848907645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F04LogValue.hi) - (1 : Rat))) = N3.frac (37838633935679229697771893115770877) (6766810520008349904025440747520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5286570718756523362519875584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1100334069830000000 : Int) * (787573608345 : Int) * (5286570718756523362519875584 : Int) = (6770266201257439849463671875 : Int) * 1230875663169781529 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G028082Y * q11EdgeS004G028082F04AtanValue.hi) = N3.frac (6770266201257439849463671875) (5286570718756523362519875584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6766810520008349904025440747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5286570718756523362519875584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6766810520008349904025440747520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((37838633935679229697771893115770877 : Int) * 5286570718756523362519875584 + (6770266201257439849463671875 : Int) * 6766810520008349904025440747520000) * (6766810520008349904025440747520000 : Int) = (46504574673288752705085393115770877 : Int) * 6766810520008349904025440747520000 * 5286570718756523362519875584 := rfl
  have hBridge77 : ((q11EdgeS004G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F04AtanValue.hi)) = N3.frac (46504574673288752705085393115770877) (6766810520008349904025440747520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13533621040016699808050881495040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7556339939809 : Int) * 13533621040016699808050881495040000 ≤ (93009149345487559229220637612737787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 505840555575435593989364186611712 rfl
  have hInt80 : (93009149345487559229220637612737787 : Int) * 1099511627776 < ((7556339939809 : Int)+1) * 13533621040016699808050881495040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13027780484441264214061517308428287 rfl
  have hBridge81 : (rdn ((q11EdgeS004G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F04AtanValue.lo))) = N3.frac (7556339939809) 1099511627776 := root129_rdn_cert (7556339939809 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6766810520008349904025440747520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7556339939898 : Int)-1) * 6766810520008349904025440747520000 < (46504574673288752705085393115770877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3977844319419201327889835519639551 rfl
  have hInt84 : (46504574673288752705085393115770877 : Int) * 1099511627776 ≤ (7556339939898 : Int) * 6766810520008349904025440747520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2788966200589148576135605227880448 rfl
  have hBridge85 : (rup ((q11EdgeS004G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F04AtanValue.hi))) = N3.frac (7556339939898) 1099511627776 := root129_rup_cert (7556339939898 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G028082F04.g.lo = N3.frac (7556339939809) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7556339939809 : Int) * 1099511627776 = (7556339939809 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F04AtanValue.lo))) = q11EdgeS004G028082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G028082F04.g.hi = N3.frac (3778169969949) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7556339939898 : Int) * 549755813888 = (3778169969949 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G028082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F04AtanValue.hi))) = q11EdgeS004G028082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G028082F04.l.lo = N3.frac (4112320996999) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4112320996999 : Int) * 2199023255552 = (4112320996999 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F04LogValue.lo) = q11EdgeS004G028082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G028082F04.l.hi = N3.frac (2056160498513) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2056160498513 : Int) * 1099511627776 = (2056160498513 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F04LogValue.hi) = q11EdgeS004G028082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G028082F04.a.lo = N3.frac (98446701043) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (98446701043 : Int) * 68719476736 = (98446701043 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS004G028082F04AtanValue.lo = q11EdgeS004G028082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G028082F04.a.hi = N3.frac (787573608345) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (787573608345 : Int) * 549755813888 = (787573608345 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G028082F04AtanValue.hi = q11EdgeS004G028082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G028082F04_exact : edge (q11EdgeS004G028082X + frequencyEdge 4) q11EdgeS004G028082Y = q11EdgeS004G028082F04 := by
  rw [q11EdgeS004G028082F04U_exact]
  exact q11EdgeS004G028082F04AtU_exact

end Li2Lean.P0.Q11Data
end
