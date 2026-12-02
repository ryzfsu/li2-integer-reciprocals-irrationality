/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G016.Coordinates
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
def q11EdgeS004G016082P05U : Rat := ((26657004968478889 : Rat) / 21562885464305000)
def q11EdgeS004G016082P05LogArgument : Rat := ((959593754962382967934818094924321 : Rat) / 464958029546735855429133025000000)
def q11EdgeS004G016082P05AtanArgument : Rat := ((26657004968478889 : Rat) / 15779665429687500)
theorem q11EdgeS004G016082P05U_exact : q11EdgeS004G016082X - pinnedEdge 5 = q11EdgeS004G016082P05U := by
  have hBridge1 : q11EdgeS004G016082X = N3.frac (11381132437436441) (5390721366076250) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5390721366076250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11381132437436441 : Int) * 32 - (28 : Int) * 5390721366076250) * (21562885464305000 : Int) = (26657004968478889 : Int) * 5390721366076250 * 32 := rfl
  have hBridge7 : (q11EdgeS004G016082X - pinnedEdge 5) = N3.frac (26657004968478889) (21562885464305000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G016082P05U = N3.frac (26657004968478889) (21562885464305000) := rfl
  have hInt9 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (26657004968478889 : Int) * 21562885464305000 = (26657004968478889 : Int) * 21562885464305000 := rfl
  have hBridge12 : (q11EdgeS004G016082X - pinnedEdge 5) = q11EdgeS004G016082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G016082P05LogArgument_exact : q11EdgeS004G016082P05U ^ 2 + q11EdgeS004G016082Y ^ 2 = q11EdgeS004G016082P05LogArgument := by
  have hBridge1 : q11EdgeS004G016082P05U = N3.frac (26657004968478889) (21562885464305000) := rfl
  have hInt2 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26657004968478889 : Int) * (26657004968478889 : Int) * (464958029546735855429133025000000 : Int) = (710595913889508173928470438674321 : Int) * 21562885464305000 * 21562885464305000 := rfl
  have hBridge6 : (q11EdgeS004G016082P05U * q11EdgeS004G016082P05U) = N3.frac (710595913889508173928470438674321) (464958029546735855429133025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P05U ^ 2) = (q11EdgeS004G016082P05U * q11EdgeS004G016082P05U) := pow_two q11EdgeS004G016082P05U
  have hBridge8 : (q11EdgeS004G016082P05U ^ 2) = N3.frac (710595913889508173928470438674321) (464958029546735855429133025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
  have hInt10 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74393284727477736868661284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6311866171875 : Int) * (6311866171875 : Int) * (74393284727477736868661284 : Int) = (39839654571659967041015625 : Int) * 8625154185722 * 8625154185722 := rfl
  have hBridge14 : (q11EdgeS004G016082Y * q11EdgeS004G016082Y) = N3.frac (39839654571659967041015625) (74393284727477736868661284) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G016082Y ^ 2) = (q11EdgeS004G016082Y * q11EdgeS004G016082Y) := pow_two q11EdgeS004G016082Y
  have hBridge16 : (q11EdgeS004G016082Y ^ 2) = N3.frac (39839654571659967041015625) (74393284727477736868661284) := hBridge15.trans hBridge14
  have hInt17 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74393284727477736868661284 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((710595913889508173928470438674321 : Int) * 74393284727477736868661284 + (39839654571659967041015625 : Int) * 464958029546735855429133025000000) * (464958029546735855429133025000000 : Int) = (959593754962382967934818094924321 : Int) * 464958029546735855429133025000000 * 74393284727477736868661284 := rfl
  have hBridge21 : ((q11EdgeS004G016082P05U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = N3.frac (959593754962382967934818094924321) (464958029546735855429133025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G016082P05LogArgument = N3.frac (959593754962382967934818094924321) (464958029546735855429133025000000) := rfl
  have hInt23 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (959593754962382967934818094924321 : Int) * 464958029546735855429133025000000 = (959593754962382967934818094924321 : Int) * 464958029546735855429133025000000 := rfl
  have hBridge26 : ((q11EdgeS004G016082P05U ^ 2) + (q11EdgeS004G016082Y ^ 2)) = q11EdgeS004G016082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G016082P05AtanArgument_exact : q11EdgeS004G016082P05U / q11EdgeS004G016082Y = q11EdgeS004G016082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G016082P05U = N3.frac (26657004968478889) (21562885464305000) := rfl
  have hBridge2 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
  have hInt3 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15779665429687500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6311866171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (26657004968478889 : Int) * 8625154185722 * (15779665429687500 : Int) = (26657004968478889 : Int) * 21562885464305000 * (6311866171875 : Int) := rfl
  have hBridge8 : (q11EdgeS004G016082P05U / q11EdgeS004G016082Y) = N3.frac (26657004968478889) (15779665429687500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G016082P05AtanArgument = N3.frac (26657004968478889) (15779665429687500) := rfl
  have hInt10 : (15779665429687500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15779665429687500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26657004968478889 : Int) * 15779665429687500 = (26657004968478889 : Int) * 15779665429687500 := rfl
  have hBridge13 : (q11EdgeS004G016082P05U / q11EdgeS004G016082Y) = q11EdgeS004G016082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G016082P05LogK : Int := 1
def q11EdgeS004G016082P05LogDown : Rat := ((1134601861323 : Rat) / 1099511627776)
def q11EdgeS004G016082P05LogUp : Rat := ((283650465331 : Rat) / 274877906944)
def q11EdgeS004G016082P05LogY : Rat := ((35090233547 : Rat) / 2234113489099)
theorem q11EdgeS004G016082P05LogK_exact : logRed q11EdgeS004G016082P05LogArgument = q11EdgeS004G016082P05LogK := by
  have hBridge1 : q11EdgeS004G016082P05LogArgument = N3.frac (959593754962382967934818094924321) (464958029546735855429133025000000) := rfl
  have hInt2 : (464958029546735855429133025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (57734019849501614802696701530081 : Int) * 959593754962382967934818094924321 + (-119153130768520868091872769383544 : Int) * 464958029546735855429133025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G016082P05LogArgument.num = (959593754962382967934818094924321 : Int) ∧ q11EdgeS004G016082P05LogArgument.den = (464958029546735855429133025000000 : Nat) := N3.canonical hInt2 (57734019849501614802696701530081) (-119153130768520868091872769383544) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 109 ≤ 959593754962382967934818094924321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (959593754962382967934818094924321 : Nat) < 2 ^ (109 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 959593754962382967934818094924321 = 109 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 108 ≤ 464958029546735855429133025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (464958029546735855429133025000000 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 464958029546735855429133025000000 = 108 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (929916059093471710858266050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (959593754962382967934818094924321 : Int) * 1 * (929916059093471710858266050000000 : Int) = (959593754962382967934818094924321 : Int) * 464958029546735855429133025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G016082P05LogArgument / pow2z (1 : Int)) = N3.frac (959593754962382967934818094924321) (929916059093471710858266050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (929916059093471710858266050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 929916059093471710858266049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (959593754962382967934818094924321 : Int) * 3 ≤ (4 : Int) * 929916059093471710858266050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 840882971486737939628609915227037 rfl
  have hBridge42 : (q11EdgeS004G016082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (929916059093471710858266050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 929916059093471710858266049999999 rfl
  have hInt45 : (2 : Int) * 929916059093471710858266050000000 ≤ (959593754962382967934818094924321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1018949146700205482087922184772963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G016082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (109 : Int) - 108 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G016082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G016082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 959593754962382967934818094924321 : Int) - (Nat.log2 464958029546735855429133025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G016082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G016082P05LogDown_exact : rdn (q11EdgeS004G016082P05LogArgument / pow2z q11EdgeS004G016082P05LogK) = q11EdgeS004G016082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G016082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G016082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P05LogArgument = N3.frac (959593754962382967934818094924321) (464958029546735855429133025000000) := rfl
  have hInt10 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (929916059093471710858266050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (959593754962382967934818094924321 : Int) * 1 * (929916059093471710858266050000000 : Int) = (959593754962382967934818094924321 : Int) * 464958029546735855429133025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P05LogArgument / pow2z q11EdgeS004G016082P05LogK) = N3.frac (959593754962382967934818094924321) (929916059093471710858266050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (929916059093471710858266050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1134601861323 : Int) * 929916059093471710858266050000000 ≤ (959593754962382967934818094924321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 771911544075926446360482091540096 rfl
  have hInt18 : (959593754962382967934818094924321 : Int) * 1099511627776 < ((1134601861323 : Int)+1) * 929916059093471710858266050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158004515017545264497783958459903 rfl
  have hBridge19 : (rdn (q11EdgeS004G016082P05LogArgument / pow2z q11EdgeS004G016082P05LogK)) = N3.frac (1134601861323) 1099511627776 := root129_rdn_cert (1134601861323 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082P05LogDown = N3.frac (1134601861323) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134601861323 : Int) * 1099511627776 = (1134601861323 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G016082P05LogArgument / pow2z q11EdgeS004G016082P05LogK)) = q11EdgeS004G016082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082P05LogUp_exact : rup (q11EdgeS004G016082P05LogArgument / pow2z q11EdgeS004G016082P05LogK) = q11EdgeS004G016082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G016082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G016082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G016082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P05LogArgument = N3.frac (959593754962382967934818094924321) (464958029546735855429133025000000) := rfl
  have hInt10 : (464958029546735855429133025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (929916059093471710858266050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (959593754962382967934818094924321 : Int) * 1 * (929916059093471710858266050000000 : Int) = (959593754962382967934818094924321 : Int) * 464958029546735855429133025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P05LogArgument / pow2z q11EdgeS004G016082P05LogK) = N3.frac (959593754962382967934818094924321) (929916059093471710858266050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (929916059093471710858266050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1134601861324 : Int)-1) * 929916059093471710858266050000000 < (959593754962382967934818094924321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 771911544075926446360482091540095 rfl
  have hInt18 : (959593754962382967934818094924321 : Int) * 1099511627776 ≤ (1134601861324 : Int) * 929916059093471710858266050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 158004515017545264497783958459904 rfl
  have hBridge19 : (rup (q11EdgeS004G016082P05LogArgument / pow2z q11EdgeS004G016082P05LogK)) = N3.frac (1134601861324) 1099511627776 := root129_rup_cert (1134601861324 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G016082P05LogUp = N3.frac (283650465331) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134601861324 : Int) * 274877906944 = (283650465331 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G016082P05LogArgument / pow2z q11EdgeS004G016082P05LogK)) = q11EdgeS004G016082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G016082P05LogY_exact : logCoordinate q11EdgeS004G016082P05LogDown = q11EdgeS004G016082P05LogY := by
  have hBridge1 : q11EdgeS004G016082P05LogDown = N3.frac (1134601861323) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1134601861323 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (35090233547 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G016082P05LogDown - (1 : Rat)) = N3.frac (35090233547) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1134601861323 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2234113489099 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G016082P05LogDown + (1 : Rat)) = N3.frac (2234113489099) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35090233547 : Int) * 1099511627776 * (2234113489099 : Int) = (35090233547 : Int) * 1099511627776 * (2234113489099 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G016082P05LogDown - (1 : Rat)) / (q11EdgeS004G016082P05LogDown + (1 : Rat))) = N3.frac (35090233547) (2234113489099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G016082P05LogDown = ((q11EdgeS004G016082P05LogDown - (1 : Rat)) / (q11EdgeS004G016082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G016082P05LogDown = N3.frac (35090233547) (2234113489099) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G016082P05LogY = N3.frac (35090233547) (2234113489099) := rfl
  have hInt23 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35090233547 : Int) * 2234113489099 = (35090233547 : Int) * 2234113489099 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G016082P05LogDown = q11EdgeS004G016082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G016082P05LogH0 : Rat := ((10734733401502473064938157172108780315423396146183470650350608749071359968438074404314387642904098322714005877145651026353904268 : Rat) / 10733850604931760410031991954472634118418313443392433091536060253231190406235049633181185017099669822063850435472869938751938465)
def q11EdgeS004G016082P05LogH1 : Rat := ((716948763390599433082842978148363216518347893335696641239621095821814506148344227993313447479596427267 : Rat) / 2150527918126944600320679535179514733415902684843997878294438157743317347889034934132263216197188351465)
def q11EdgeS004G016082P05LogH2 : Rat := ((86186879072163211158148251753147333334273534543251536504670227619304256323168 : Rat) / 430858458614890713082007649554347711715368149427054518695676863783870411364465)
def q11EdgeS004G016082P05LogH3 : Rat := ((2466831335474292064298750785275689212296796551592895 : Rat) / 17264506058743601414185713638929459281678209708195493)
def q11EdgeS004G016082P05LogH4 : Rat := ((54914975824328630547960692 : Rat) / 494135045135236651591348299)
def q11EdgeS004G016082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082P05LogP1 : Rat := ((1231324490383004201209 : Rat) / 4991263082174107591831801)
def q11EdgeS004G016082P05LogP2 : Rat := ((1516160000616965005589750834963744157061681 : Rat) / 24912707155474172314842299623274833018294674903601)
def q11EdgeS004G016082P05LogP3 : Rat := ((1866884940098779770796984725228615181187083875218940167947772329 : Rat) / 124345875502132961928429336090720840321895569820217754313326656214681215401)
def q11EdgeS004G016082P05LogP4 : Rat := ((2298741147470835326130559069999621961373403754620995004655119518654438055699638545761 : Rat) / 620642977814414026066574180426988379052208567054544842220617072941794328395103877094448258642767201)
def q11EdgeS004G016082P05LogP5 : Rat := ((2830496271931968614795021674990772593230701202970576175015568301494934712945616647569516097739218198025049 : Rat) / 3097792382375688430023662901723703930279455539218595408812715801798323349562784886920976916911881622529249764927235191559001)
def q11EdgeS004G016082P05LogP6 : Rat := ((3485259379567624532964842604997384313965452680606225388605896286740741043454306166595385764155827984995188503876750273618084241 : Rat) / 15461896754391950286801977798756989624099445040177045005536942899683609542235874410079291277159148919780394205878446477069889409310082358050559590801)
theorem q11EdgeS004G016082P05LogH6_exact : hsum (q11EdgeS004G016082P05LogY ^ 2) 6 0 = q11EdgeS004G016082P05LogH6 := by
  have hBridge1 : q11EdgeS004G016082P05LogY = N3.frac (35090233547) (2234113489099) := rfl
  have hInt2 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35090233547 : Int) * (35090233547 : Int) * (4991263082174107591831801 : Int) = (1231324490383004201209 : Int) * 2234113489099 * 2234113489099 := rfl
  have hBridge6 : (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogY) = N3.frac (1231324490383004201209) (4991263082174107591831801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P05LogY ^ 2) = (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogY) := pow_two q11EdgeS004G016082P05LogY
  have hBridge8 : (q11EdgeS004G016082P05LogY ^ 2) = N3.frac (1231324490383004201209) (4991263082174107591831801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G016082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G016082P05LogH5_exact : hsum (q11EdgeS004G016082P05LogY ^ 2) 5 1 = q11EdgeS004G016082P05LogH5 := by
  have hBridge1 : q11EdgeS004G016082P05LogY = N3.frac (35090233547) (2234113489099) := rfl
  have hInt2 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35090233547 : Int) * (35090233547 : Int) * (4991263082174107591831801 : Int) = (1231324490383004201209 : Int) * 2234113489099 * 2234113489099 := rfl
  have hBridge6 : (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogY) = N3.frac (1231324490383004201209) (4991263082174107591831801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P05LogY ^ 2) = (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogY) := pow_two q11EdgeS004G016082P05LogY
  have hBridge8 : (q11EdgeS004G016082P05LogY ^ 2) = N3.frac (1231324490383004201209) (4991263082174107591831801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1231324490383004201209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4991263082174107591831801 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G016082P05LogY ^ 2) * q11EdgeS004G016082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082P05LogY ^ 2) * q11EdgeS004G016082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G016082P05LogY ^ 2) * q11EdgeS004G016082P05LogH6)) = q11EdgeS004G016082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P05LogY ^ 2) 5 0 q11EdgeS004G016082P05LogH6 q11EdgeS004G016082P05LogH5 q11EdgeS004G016082P05LogH6_exact hBridge32
theorem q11EdgeS004G016082P05LogH4_exact : hsum (q11EdgeS004G016082P05LogY ^ 2) 4 2 = q11EdgeS004G016082P05LogH4 := by
  have hBridge1 : q11EdgeS004G016082P05LogY = N3.frac (35090233547) (2234113489099) := rfl
  have hInt2 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35090233547 : Int) * (35090233547 : Int) * (4991263082174107591831801 : Int) = (1231324490383004201209 : Int) * 2234113489099 * 2234113489099 := rfl
  have hBridge6 : (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogY) = N3.frac (1231324490383004201209) (4991263082174107591831801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P05LogY ^ 2) = (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogY) := pow_two q11EdgeS004G016082P05LogY
  have hBridge8 : (q11EdgeS004G016082P05LogY ^ 2) = N3.frac (1231324490383004201209) (4991263082174107591831801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P05LogH4 = N3.frac (54914975824328630547960692) (494135045135236651591348299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54903893903915183510149811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1231324490383004201209 : Int) * (1 : Int) * (54903893903915183510149811 : Int) = (1231324490383004201209 : Int) * 4991263082174107591831801 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G016082P05LogY ^ 2) * q11EdgeS004G016082P05LogH5) = N3.frac (1231324490383004201209) (54903893903915183510149811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54903893903915183510149811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (494135045135236651591348299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54903893903915183510149811 + (1231324490383004201209 : Int) * 9) * (494135045135236651591348299 : Int) = (54914975824328630547960692 : Int) * 9 * 54903893903915183510149811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082P05LogY ^ 2) * q11EdgeS004G016082P05LogH5)) = N3.frac (54914975824328630547960692) (494135045135236651591348299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (494135045135236651591348299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (494135045135236651591348299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54914975824328630547960692 : Int) * 494135045135236651591348299 = (54914975824328630547960692 : Int) * 494135045135236651591348299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G016082P05LogY ^ 2) * q11EdgeS004G016082P05LogH5)) = q11EdgeS004G016082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P05LogY ^ 2) 4 1 q11EdgeS004G016082P05LogH5 q11EdgeS004G016082P05LogH4 q11EdgeS004G016082P05LogH5_exact hBridge32
theorem q11EdgeS004G016082P05LogH3_exact : hsum (q11EdgeS004G016082P05LogY ^ 2) 3 3 = q11EdgeS004G016082P05LogH3 := by
  have hBridge1 : q11EdgeS004G016082P05LogY = N3.frac (35090233547) (2234113489099) := rfl
  have hInt2 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35090233547 : Int) * (35090233547 : Int) * (4991263082174107591831801 : Int) = (1231324490383004201209 : Int) * 2234113489099 * 2234113489099 := rfl
  have hBridge6 : (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogY) = N3.frac (1231324490383004201209) (4991263082174107591831801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P05LogY ^ 2) = (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogY) := pow_two q11EdgeS004G016082P05LogY
  have hBridge8 : (q11EdgeS004G016082P05LogY ^ 2) = N3.frac (1231324490383004201209) (4991263082174107591831801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P05LogH3 = N3.frac (2466831335474292064298750785275689212296796551592895) (17264506058743601414185713638929459281678209708195493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P05LogH4 = N3.frac (54914975824328630547960692) (494135045135236651591348299) := rfl
  have hInt19 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (494135045135236651591348299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2466358008391943059169387662704208468811172815456499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1231324490383004201209 : Int) * (54914975824328630547960692 : Int) * (2466358008391943059169387662704208468811172815456499 : Int) = (67618154621286447051874653068677640803390876628 : Int) * 4991263082174107591831801 * 494135045135236651591348299 := rfl
  have hBridge23 : ((q11EdgeS004G016082P05LogY ^ 2) * q11EdgeS004G016082P05LogH4) = N3.frac (67618154621286447051874653068677640803390876628) (2466358008391943059169387662704208468811172815456499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2466358008391943059169387662704208468811172815456499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17264506058743601414185713638929459281678209708195493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2466358008391943059169387662704208468811172815456499 + (67618154621286447051874653068677640803390876628 : Int) * 7) * (17264506058743601414185713638929459281678209708195493 : Int) = (2466831335474292064298750785275689212296796551592895 : Int) * 7 * 2466358008391943059169387662704208468811172815456499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082P05LogY ^ 2) * q11EdgeS004G016082P05LogH4)) = N3.frac (2466831335474292064298750785275689212296796551592895) (17264506058743601414185713638929459281678209708195493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17264506058743601414185713638929459281678209708195493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17264506058743601414185713638929459281678209708195493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2466831335474292064298750785275689212296796551592895 : Int) * 17264506058743601414185713638929459281678209708195493 = (2466831335474292064298750785275689212296796551592895 : Int) * 17264506058743601414185713638929459281678209708195493 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G016082P05LogY ^ 2) * q11EdgeS004G016082P05LogH4)) = q11EdgeS004G016082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P05LogY ^ 2) 3 2 q11EdgeS004G016082P05LogH4 q11EdgeS004G016082P05LogH3 q11EdgeS004G016082P05LogH4_exact hBridge32
theorem q11EdgeS004G016082P05LogH2_exact : hsum (q11EdgeS004G016082P05LogY ^ 2) 2 4 = q11EdgeS004G016082P05LogH2 := by
  have hBridge1 : q11EdgeS004G016082P05LogY = N3.frac (35090233547) (2234113489099) := rfl
  have hInt2 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35090233547 : Int) * (35090233547 : Int) * (4991263082174107591831801 : Int) = (1231324490383004201209 : Int) * 2234113489099 * 2234113489099 := rfl
  have hBridge6 : (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogY) = N3.frac (1231324490383004201209) (4991263082174107591831801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P05LogY ^ 2) = (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogY) := pow_two q11EdgeS004G016082P05LogY
  have hBridge8 : (q11EdgeS004G016082P05LogY ^ 2) = N3.frac (1231324490383004201209) (4991263082174107591831801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P05LogH2 = N3.frac (86186879072163211158148251753147333334273534543251536504670227619304256323168) (430858458614890713082007649554347711715368149427054518695676863783870411364465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P05LogH3 = N3.frac (2466831335474292064298750785275689212296796551592895) (17264506058743601414185713638929459281678209708195493) := rfl
  have hInt19 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17264506058743601414185713638929459281678209708195493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86171691722978142616401529910869542343073629885410903739135372756774082272893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1231324490383004201209 : Int) * (2466831335474292064298750785275689212296796551592895 : Int) * (86171691722978142616401529910869542343073629885410903739135372756774082272893 : Int) = (3037469837013708349344368455558198239980931568126553106970972506034810055 : Int) * 4991263082174107591831801 * 17264506058743601414185713638929459281678209708195493 := rfl
  have hBridge23 : ((q11EdgeS004G016082P05LogY ^ 2) * q11EdgeS004G016082P05LogH3) = N3.frac (3037469837013708349344368455558198239980931568126553106970972506034810055) (86171691722978142616401529910869542343073629885410903739135372756774082272893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86171691722978142616401529910869542343073629885410903739135372756774082272893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (430858458614890713082007649554347711715368149427054518695676863783870411364465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 86171691722978142616401529910869542343073629885410903739135372756774082272893 + (3037469837013708349344368455558198239980931568126553106970972506034810055 : Int) * 5) * (430858458614890713082007649554347711715368149427054518695676863783870411364465 : Int) = (86186879072163211158148251753147333334273534543251536504670227619304256323168 : Int) * 5 * 86171691722978142616401529910869542343073629885410903739135372756774082272893 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082P05LogY ^ 2) * q11EdgeS004G016082P05LogH3)) = N3.frac (86186879072163211158148251753147333334273534543251536504670227619304256323168) (430858458614890713082007649554347711715368149427054518695676863783870411364465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (430858458614890713082007649554347711715368149427054518695676863783870411364465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (430858458614890713082007649554347711715368149427054518695676863783870411364465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86186879072163211158148251753147333334273534543251536504670227619304256323168 : Int) * 430858458614890713082007649554347711715368149427054518695676863783870411364465 = (86186879072163211158148251753147333334273534543251536504670227619304256323168 : Int) * 430858458614890713082007649554347711715368149427054518695676863783870411364465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G016082P05LogY ^ 2) * q11EdgeS004G016082P05LogH3)) = q11EdgeS004G016082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P05LogY ^ 2) 2 3 q11EdgeS004G016082P05LogH3 q11EdgeS004G016082P05LogH2 q11EdgeS004G016082P05LogH3_exact hBridge32
theorem q11EdgeS004G016082P05LogH1_exact : hsum (q11EdgeS004G016082P05LogY ^ 2) 1 5 = q11EdgeS004G016082P05LogH1 := by
  have hBridge1 : q11EdgeS004G016082P05LogY = N3.frac (35090233547) (2234113489099) := rfl
  have hInt2 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35090233547 : Int) * (35090233547 : Int) * (4991263082174107591831801 : Int) = (1231324490383004201209 : Int) * 2234113489099 * 2234113489099 := rfl
  have hBridge6 : (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogY) = N3.frac (1231324490383004201209) (4991263082174107591831801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P05LogY ^ 2) = (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogY) := pow_two q11EdgeS004G016082P05LogY
  have hBridge8 : (q11EdgeS004G016082P05LogY ^ 2) = N3.frac (1231324490383004201209) (4991263082174107591831801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P05LogH1 = N3.frac (716948763390599433082842978148363216518347893335696641239621095821814506148344227993313447479596427267) (2150527918126944600320679535179514733415902684843997878294438157743317347889034934132263216197188351465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P05LogH2 = N3.frac (86186879072163211158148251753147333334273534543251536504670227619304256323168) (430858458614890713082007649554347711715368149427054518695676863783870411364465) := rfl
  have hInt19 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (430858458614890713082007649554347711715368149427054518695676863783870411364465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2150527918126944600320679535179514733415902684843997878294438157743317347889034934132263216197188351465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1231324490383004201209 : Int) * (86186879072163211158148251753147333334273534543251536504670227619304256323168 : Int) * (2150527918126944600320679535179514733415902684843997878294438157743317347889034934132263216197188351465 : Int) = (106124014951232975949799755191638713046998387697348474808376574042056851999249949225708747200310112 : Int) * 4991263082174107591831801 * 430858458614890713082007649554347711715368149427054518695676863783870411364465 := rfl
  have hBridge23 : ((q11EdgeS004G016082P05LogY ^ 2) * q11EdgeS004G016082P05LogH2) = N3.frac (106124014951232975949799755191638713046998387697348474808376574042056851999249949225708747200310112) (2150527918126944600320679535179514733415902684843997878294438157743317347889034934132263216197188351465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2150527918126944600320679535179514733415902684843997878294438157743317347889034934132263216197188351465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2150527918126944600320679535179514733415902684843997878294438157743317347889034934132263216197188351465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2150527918126944600320679535179514733415902684843997878294438157743317347889034934132263216197188351465 + (106124014951232975949799755191638713046998387697348474808376574042056851999249949225708747200310112 : Int) * 3) * (2150527918126944600320679535179514733415902684843997878294438157743317347889034934132263216197188351465 : Int) = (716948763390599433082842978148363216518347893335696641239621095821814506148344227993313447479596427267 : Int) * 3 * 2150527918126944600320679535179514733415902684843997878294438157743317347889034934132263216197188351465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082P05LogY ^ 2) * q11EdgeS004G016082P05LogH2)) = N3.frac (716948763390599433082842978148363216518347893335696641239621095821814506148344227993313447479596427267) (2150527918126944600320679535179514733415902684843997878294438157743317347889034934132263216197188351465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2150527918126944600320679535179514733415902684843997878294438157743317347889034934132263216197188351465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2150527918126944600320679535179514733415902684843997878294438157743317347889034934132263216197188351465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (716948763390599433082842978148363216518347893335696641239621095821814506148344227993313447479596427267 : Int) * 2150527918126944600320679535179514733415902684843997878294438157743317347889034934132263216197188351465 = (716948763390599433082842978148363216518347893335696641239621095821814506148344227993313447479596427267 : Int) * 2150527918126944600320679535179514733415902684843997878294438157743317347889034934132263216197188351465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G016082P05LogY ^ 2) * q11EdgeS004G016082P05LogH2)) = q11EdgeS004G016082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P05LogY ^ 2) 1 4 q11EdgeS004G016082P05LogH2 q11EdgeS004G016082P05LogH1 q11EdgeS004G016082P05LogH2_exact hBridge32
theorem q11EdgeS004G016082P05LogH0_exact : hsum (q11EdgeS004G016082P05LogY ^ 2) 0 6 = q11EdgeS004G016082P05LogH0 := by
  have hBridge1 : q11EdgeS004G016082P05LogY = N3.frac (35090233547) (2234113489099) := rfl
  have hInt2 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35090233547 : Int) * (35090233547 : Int) * (4991263082174107591831801 : Int) = (1231324490383004201209 : Int) * 2234113489099 * 2234113489099 := rfl
  have hBridge6 : (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogY) = N3.frac (1231324490383004201209) (4991263082174107591831801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P05LogY ^ 2) = (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogY) := pow_two q11EdgeS004G016082P05LogY
  have hBridge8 : (q11EdgeS004G016082P05LogY ^ 2) = N3.frac (1231324490383004201209) (4991263082174107591831801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G016082P05LogH0 = N3.frac (10734733401502473064938157172108780315423396146183470650350608749071359968438074404314387642904098322714005877145651026353904268) (10733850604931760410031991954472634118418313443392433091536060253231190406235049633181185017099669822063850435472869938751938465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G016082P05LogH1 = N3.frac (716948763390599433082842978148363216518347893335696641239621095821814506148344227993313447479596427267) (2150527918126944600320679535179514733415902684843997878294438157743317347889034934132263216197188351465) := rfl
  have hInt19 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2150527918126944600320679535179514733415902684843997878294438157743317347889034934132263216197188351465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10733850604931760410031991954472634118418313443392433091536060253231190406235049633181185017099669822063850435472869938751938465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1231324490383004201209 : Int) * (716948763390599433082842978148363216518347893335696641239621095821814506148344227993313447479596427267 : Int) * (10733850604931760410031991954472634118418313443392433091536060253231190406235049633181185017099669822063850435472869938751938465 : Int) = (882796570712654906165217636146197005082702791037558814548495840169562203024771133202625804428500650155441672781087601965803 : Int) * 4991263082174107591831801 * 2150527918126944600320679535179514733415902684843997878294438157743317347889034934132263216197188351465 := rfl
  have hBridge23 : ((q11EdgeS004G016082P05LogY ^ 2) * q11EdgeS004G016082P05LogH1) = N3.frac (882796570712654906165217636146197005082702791037558814548495840169562203024771133202625804428500650155441672781087601965803) (10733850604931760410031991954472634118418313443392433091536060253231190406235049633181185017099669822063850435472869938751938465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10733850604931760410031991954472634118418313443392433091536060253231190406235049633181185017099669822063850435472869938751938465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10733850604931760410031991954472634118418313443392433091536060253231190406235049633181185017099669822063850435472869938751938465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10733850604931760410031991954472634118418313443392433091536060253231190406235049633181185017099669822063850435472869938751938465 + (882796570712654906165217636146197005082702791037558814548495840169562203024771133202625804428500650155441672781087601965803 : Int) * 1) * (10733850604931760410031991954472634118418313443392433091536060253231190406235049633181185017099669822063850435472869938751938465 : Int) = (10734733401502473064938157172108780315423396146183470650350608749071359968438074404314387642904098322714005877145651026353904268 : Int) * 1 * 10733850604931760410031991954472634118418313443392433091536060253231190406235049633181185017099669822063850435472869938751938465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082P05LogY ^ 2) * q11EdgeS004G016082P05LogH1)) = N3.frac (10734733401502473064938157172108780315423396146183470650350608749071359968438074404314387642904098322714005877145651026353904268) (10733850604931760410031991954472634118418313443392433091536060253231190406235049633181185017099669822063850435472869938751938465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10733850604931760410031991954472634118418313443392433091536060253231190406235049633181185017099669822063850435472869938751938465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10733850604931760410031991954472634118418313443392433091536060253231190406235049633181185017099669822063850435472869938751938465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10734733401502473064938157172108780315423396146183470650350608749071359968438074404314387642904098322714005877145651026353904268 : Int) * 10733850604931760410031991954472634118418313443392433091536060253231190406235049633181185017099669822063850435472869938751938465 = (10734733401502473064938157172108780315423396146183470650350608749071359968438074404314387642904098322714005877145651026353904268 : Int) * 10733850604931760410031991954472634118418313443392433091536060253231190406235049633181185017099669822063850435472869938751938465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G016082P05LogY ^ 2) * q11EdgeS004G016082P05LogH1)) = q11EdgeS004G016082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G016082P05LogY ^ 2) 0 5 q11EdgeS004G016082P05LogH1 q11EdgeS004G016082P05LogH0 q11EdgeS004G016082P05LogH1_exact hBridge32
theorem q11EdgeS004G016082P05LogP0_exact : (q11EdgeS004G016082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G016082P05LogP0 := by
  have hBridge1 : q11EdgeS004G016082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G016082P05LogP1_exact : (q11EdgeS004G016082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G016082P05LogP1 := by
  have hBridge1 : q11EdgeS004G016082P05LogP1 = N3.frac (1231324490383004201209) (4991263082174107591831801) := rfl
  have hBridge2 : q11EdgeS004G016082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082P05LogY = N3.frac (35090233547) (2234113489099) := rfl
  have hInt4 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35090233547 : Int) * (35090233547 : Int) * (4991263082174107591831801 : Int) = (1231324490383004201209 : Int) * 2234113489099 * 2234113489099 := rfl
  have hBridge8 : (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogY) = N3.frac (1231324490383004201209) (4991263082174107591831801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P05LogY ^ 2) = (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogY) := pow_two q11EdgeS004G016082P05LogY
  have hBridge10 : (q11EdgeS004G016082P05LogY ^ 2) = N3.frac (1231324490383004201209) (4991263082174107591831801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1231324490383004201209 : Int) * (4991263082174107591831801 : Int) = (1231324490383004201209 : Int) * 1 * 4991263082174107591831801 := rfl
  have hBridge15 : (q11EdgeS004G016082P05LogP0 * (q11EdgeS004G016082P05LogY ^ 2)) = N3.frac (1231324490383004201209) (4991263082174107591831801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1231324490383004201209 : Int) * 4991263082174107591831801 = (1231324490383004201209 : Int) * 4991263082174107591831801 := rfl
  have hBridge19 : (q11EdgeS004G016082P05LogP0 * (q11EdgeS004G016082P05LogY ^ 2)) = q11EdgeS004G016082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P05LogY ^ 2) 0 q11EdgeS004G016082P05LogP0 q11EdgeS004G016082P05LogP1 q11EdgeS004G016082P05LogP0_exact hBridge19
theorem q11EdgeS004G016082P05LogP2_exact : (q11EdgeS004G016082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G016082P05LogP2 := by
  have hBridge1 : q11EdgeS004G016082P05LogP2 = N3.frac (1516160000616965005589750834963744157061681) (24912707155474172314842299623274833018294674903601) := rfl
  have hBridge2 : q11EdgeS004G016082P05LogP1 = N3.frac (1231324490383004201209) (4991263082174107591831801) := rfl
  have hBridge3 : q11EdgeS004G016082P05LogY = N3.frac (35090233547) (2234113489099) := rfl
  have hInt4 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35090233547 : Int) * (35090233547 : Int) * (4991263082174107591831801 : Int) = (1231324490383004201209 : Int) * 2234113489099 * 2234113489099 := rfl
  have hBridge8 : (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogY) = N3.frac (1231324490383004201209) (4991263082174107591831801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P05LogY ^ 2) = (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogY) := pow_two q11EdgeS004G016082P05LogY
  have hBridge10 : (q11EdgeS004G016082P05LogY ^ 2) = N3.frac (1231324490383004201209) (4991263082174107591831801) := hBridge9.trans hBridge8
  have hInt11 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24912707155474172314842299623274833018294674903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1231324490383004201209 : Int) * (1231324490383004201209 : Int) * (24912707155474172314842299623274833018294674903601 : Int) = (1516160000616965005589750834963744157061681 : Int) * 4991263082174107591831801 * 4991263082174107591831801 := rfl
  have hBridge15 : (q11EdgeS004G016082P05LogP1 * (q11EdgeS004G016082P05LogY ^ 2)) = N3.frac (1516160000616965005589750834963744157061681) (24912707155474172314842299623274833018294674903601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24912707155474172314842299623274833018294674903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24912707155474172314842299623274833018294674903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1516160000616965005589750834963744157061681 : Int) * 24912707155474172314842299623274833018294674903601 = (1516160000616965005589750834963744157061681 : Int) * 24912707155474172314842299623274833018294674903601 := rfl
  have hBridge19 : (q11EdgeS004G016082P05LogP1 * (q11EdgeS004G016082P05LogY ^ 2)) = q11EdgeS004G016082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P05LogY ^ 2) 1 q11EdgeS004G016082P05LogP1 q11EdgeS004G016082P05LogP2 q11EdgeS004G016082P05LogP1_exact hBridge19
theorem q11EdgeS004G016082P05LogP3_exact : (q11EdgeS004G016082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G016082P05LogP3 := by
  have hBridge1 : q11EdgeS004G016082P05LogP3 = N3.frac (1866884940098779770796984725228615181187083875218940167947772329) (124345875502132961928429336090720840321895569820217754313326656214681215401) := rfl
  have hBridge2 : q11EdgeS004G016082P05LogP2 = N3.frac (1516160000616965005589750834963744157061681) (24912707155474172314842299623274833018294674903601) := rfl
  have hBridge3 : q11EdgeS004G016082P05LogY = N3.frac (35090233547) (2234113489099) := rfl
  have hInt4 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35090233547 : Int) * (35090233547 : Int) * (4991263082174107591831801 : Int) = (1231324490383004201209 : Int) * 2234113489099 * 2234113489099 := rfl
  have hBridge8 : (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogY) = N3.frac (1231324490383004201209) (4991263082174107591831801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P05LogY ^ 2) = (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogY) := pow_two q11EdgeS004G016082P05LogY
  have hBridge10 : (q11EdgeS004G016082P05LogY ^ 2) = N3.frac (1231324490383004201209) (4991263082174107591831801) := hBridge9.trans hBridge8
  have hInt11 : (24912707155474172314842299623274833018294674903601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124345875502132961928429336090720840321895569820217754313326656214681215401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1516160000616965005589750834963744157061681 : Int) * (1231324490383004201209 : Int) * (124345875502132961928429336090720840321895569820217754313326656214681215401 : Int) = (1866884940098779770796984725228615181187083875218940167947772329 : Int) * 24912707155474172314842299623274833018294674903601 * 4991263082174107591831801 := rfl
  have hBridge15 : (q11EdgeS004G016082P05LogP2 * (q11EdgeS004G016082P05LogY ^ 2)) = N3.frac (1866884940098779770796984725228615181187083875218940167947772329) (124345875502132961928429336090720840321895569820217754313326656214681215401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124345875502132961928429336090720840321895569820217754313326656214681215401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124345875502132961928429336090720840321895569820217754313326656214681215401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1866884940098779770796984725228615181187083875218940167947772329 : Int) * 124345875502132961928429336090720840321895569820217754313326656214681215401 = (1866884940098779770796984725228615181187083875218940167947772329 : Int) * 124345875502132961928429336090720840321895569820217754313326656214681215401 := rfl
  have hBridge19 : (q11EdgeS004G016082P05LogP2 * (q11EdgeS004G016082P05LogY ^ 2)) = q11EdgeS004G016082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P05LogY ^ 2) 2 q11EdgeS004G016082P05LogP2 q11EdgeS004G016082P05LogP3 q11EdgeS004G016082P05LogP2_exact hBridge19
theorem q11EdgeS004G016082P05LogP4_exact : (q11EdgeS004G016082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G016082P05LogP4 := by
  have hBridge1 : q11EdgeS004G016082P05LogP4 = N3.frac (2298741147470835326130559069999621961373403754620995004655119518654438055699638545761) (620642977814414026066574180426988379052208567054544842220617072941794328395103877094448258642767201) := rfl
  have hBridge2 : q11EdgeS004G016082P05LogP3 = N3.frac (1866884940098779770796984725228615181187083875218940167947772329) (124345875502132961928429336090720840321895569820217754313326656214681215401) := rfl
  have hBridge3 : q11EdgeS004G016082P05LogY = N3.frac (35090233547) (2234113489099) := rfl
  have hInt4 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35090233547 : Int) * (35090233547 : Int) * (4991263082174107591831801 : Int) = (1231324490383004201209 : Int) * 2234113489099 * 2234113489099 := rfl
  have hBridge8 : (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogY) = N3.frac (1231324490383004201209) (4991263082174107591831801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P05LogY ^ 2) = (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogY) := pow_two q11EdgeS004G016082P05LogY
  have hBridge10 : (q11EdgeS004G016082P05LogY ^ 2) = N3.frac (1231324490383004201209) (4991263082174107591831801) := hBridge9.trans hBridge8
  have hInt11 : (124345875502132961928429336090720840321895569820217754313326656214681215401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (620642977814414026066574180426988379052208567054544842220617072941794328395103877094448258642767201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1866884940098779770796984725228615181187083875218940167947772329 : Int) * (1231324490383004201209 : Int) * (620642977814414026066574180426988379052208567054544842220617072941794328395103877094448258642767201 : Int) = (2298741147470835326130559069999621961373403754620995004655119518654438055699638545761 : Int) * 124345875502132961928429336090720840321895569820217754313326656214681215401 * 4991263082174107591831801 := rfl
  have hBridge15 : (q11EdgeS004G016082P05LogP3 * (q11EdgeS004G016082P05LogY ^ 2)) = N3.frac (2298741147470835326130559069999621961373403754620995004655119518654438055699638545761) (620642977814414026066574180426988379052208567054544842220617072941794328395103877094448258642767201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (620642977814414026066574180426988379052208567054544842220617072941794328395103877094448258642767201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (620642977814414026066574180426988379052208567054544842220617072941794328395103877094448258642767201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2298741147470835326130559069999621961373403754620995004655119518654438055699638545761 : Int) * 620642977814414026066574180426988379052208567054544842220617072941794328395103877094448258642767201 = (2298741147470835326130559069999621961373403754620995004655119518654438055699638545761 : Int) * 620642977814414026066574180426988379052208567054544842220617072941794328395103877094448258642767201 := rfl
  have hBridge19 : (q11EdgeS004G016082P05LogP3 * (q11EdgeS004G016082P05LogY ^ 2)) = q11EdgeS004G016082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P05LogY ^ 2) 3 q11EdgeS004G016082P05LogP3 q11EdgeS004G016082P05LogP4 q11EdgeS004G016082P05LogP3_exact hBridge19
theorem q11EdgeS004G016082P05LogP5_exact : (q11EdgeS004G016082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G016082P05LogP5 := by
  have hBridge1 : q11EdgeS004G016082P05LogP5 = N3.frac (2830496271931968614795021674990772593230701202970576175015568301494934712945616647569516097739218198025049) (3097792382375688430023662901723703930279455539218595408812715801798323349562784886920976916911881622529249764927235191559001) := rfl
  have hBridge2 : q11EdgeS004G016082P05LogP4 = N3.frac (2298741147470835326130559069999621961373403754620995004655119518654438055699638545761) (620642977814414026066574180426988379052208567054544842220617072941794328395103877094448258642767201) := rfl
  have hBridge3 : q11EdgeS004G016082P05LogY = N3.frac (35090233547) (2234113489099) := rfl
  have hInt4 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35090233547 : Int) * (35090233547 : Int) * (4991263082174107591831801 : Int) = (1231324490383004201209 : Int) * 2234113489099 * 2234113489099 := rfl
  have hBridge8 : (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogY) = N3.frac (1231324490383004201209) (4991263082174107591831801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P05LogY ^ 2) = (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogY) := pow_two q11EdgeS004G016082P05LogY
  have hBridge10 : (q11EdgeS004G016082P05LogY ^ 2) = N3.frac (1231324490383004201209) (4991263082174107591831801) := hBridge9.trans hBridge8
  have hInt11 : (620642977814414026066574180426988379052208567054544842220617072941794328395103877094448258642767201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3097792382375688430023662901723703930279455539218595408812715801798323349562784886920976916911881622529249764927235191559001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2298741147470835326130559069999621961373403754620995004655119518654438055699638545761 : Int) * (1231324490383004201209 : Int) * (3097792382375688430023662901723703930279455539218595408812715801798323349562784886920976916911881622529249764927235191559001 : Int) = (2830496271931968614795021674990772593230701202970576175015568301494934712945616647569516097739218198025049 : Int) * 620642977814414026066574180426988379052208567054544842220617072941794328395103877094448258642767201 * 4991263082174107591831801 := rfl
  have hBridge15 : (q11EdgeS004G016082P05LogP4 * (q11EdgeS004G016082P05LogY ^ 2)) = N3.frac (2830496271931968614795021674990772593230701202970576175015568301494934712945616647569516097739218198025049) (3097792382375688430023662901723703930279455539218595408812715801798323349562784886920976916911881622529249764927235191559001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3097792382375688430023662901723703930279455539218595408812715801798323349562784886920976916911881622529249764927235191559001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3097792382375688430023662901723703930279455539218595408812715801798323349562784886920976916911881622529249764927235191559001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2830496271931968614795021674990772593230701202970576175015568301494934712945616647569516097739218198025049 : Int) * 3097792382375688430023662901723703930279455539218595408812715801798323349562784886920976916911881622529249764927235191559001 = (2830496271931968614795021674990772593230701202970576175015568301494934712945616647569516097739218198025049 : Int) * 3097792382375688430023662901723703930279455539218595408812715801798323349562784886920976916911881622529249764927235191559001 := rfl
  have hBridge19 : (q11EdgeS004G016082P05LogP4 * (q11EdgeS004G016082P05LogY ^ 2)) = q11EdgeS004G016082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P05LogY ^ 2) 4 q11EdgeS004G016082P05LogP4 q11EdgeS004G016082P05LogP5 q11EdgeS004G016082P05LogP4_exact hBridge19
theorem q11EdgeS004G016082P05LogP6_exact : (q11EdgeS004G016082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G016082P05LogP6 := by
  have hBridge1 : q11EdgeS004G016082P05LogP6 = N3.frac (3485259379567624532964842604997384313965452680606225388605896286740741043454306166595385764155827984995188503876750273618084241) (15461896754391950286801977798756989624099445040177045005536942899683609542235874410079291277159148919780394205878446477069889409310082358050559590801) := rfl
  have hBridge2 : q11EdgeS004G016082P05LogP5 = N3.frac (2830496271931968614795021674990772593230701202970576175015568301494934712945616647569516097739218198025049) (3097792382375688430023662901723703930279455539218595408812715801798323349562784886920976916911881622529249764927235191559001) := rfl
  have hBridge3 : q11EdgeS004G016082P05LogY = N3.frac (35090233547) (2234113489099) := rfl
  have hInt4 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35090233547 : Int) * (35090233547 : Int) * (4991263082174107591831801 : Int) = (1231324490383004201209 : Int) * 2234113489099 * 2234113489099 := rfl
  have hBridge8 : (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogY) = N3.frac (1231324490383004201209) (4991263082174107591831801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P05LogY ^ 2) = (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogY) := pow_two q11EdgeS004G016082P05LogY
  have hBridge10 : (q11EdgeS004G016082P05LogY ^ 2) = N3.frac (1231324490383004201209) (4991263082174107591831801) := hBridge9.trans hBridge8
  have hInt11 : (3097792382375688430023662901723703930279455539218595408812715801798323349562784886920976916911881622529249764927235191559001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15461896754391950286801977798756989624099445040177045005536942899683609542235874410079291277159148919780394205878446477069889409310082358050559590801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2830496271931968614795021674990772593230701202970576175015568301494934712945616647569516097739218198025049 : Int) * (1231324490383004201209 : Int) * (15461896754391950286801977798756989624099445040177045005536942899683609542235874410079291277159148919780394205878446477069889409310082358050559590801 : Int) = (3485259379567624532964842604997384313965452680606225388605896286740741043454306166595385764155827984995188503876750273618084241 : Int) * 3097792382375688430023662901723703930279455539218595408812715801798323349562784886920976916911881622529249764927235191559001 * 4991263082174107591831801 := rfl
  have hBridge15 : (q11EdgeS004G016082P05LogP5 * (q11EdgeS004G016082P05LogY ^ 2)) = N3.frac (3485259379567624532964842604997384313965452680606225388605896286740741043454306166595385764155827984995188503876750273618084241) (15461896754391950286801977798756989624099445040177045005536942899683609542235874410079291277159148919780394205878446477069889409310082358050559590801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15461896754391950286801977798756989624099445040177045005536942899683609542235874410079291277159148919780394205878446477069889409310082358050559590801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15461896754391950286801977798756989624099445040177045005536942899683609542235874410079291277159148919780394205878446477069889409310082358050559590801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3485259379567624532964842604997384313965452680606225388605896286740741043454306166595385764155827984995188503876750273618084241 : Int) * 15461896754391950286801977798756989624099445040177045005536942899683609542235874410079291277159148919780394205878446477069889409310082358050559590801 = (3485259379567624532964842604997384313965452680606225388605896286740741043454306166595385764155827984995188503876750273618084241 : Int) * 15461896754391950286801977798756989624099445040177045005536942899683609542235874410079291277159148919780394205878446477069889409310082358050559590801 := rfl
  have hBridge19 : (q11EdgeS004G016082P05LogP5 * (q11EdgeS004G016082P05LogY ^ 2)) = q11EdgeS004G016082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P05LogY ^ 2) 5 q11EdgeS004G016082P05LogP5 q11EdgeS004G016082P05LogP6 q11EdgeS004G016082P05LogP5_exact hBridge19
def q11EdgeS004G016082P05LogPositive : QI := ⟨((796665312175 : Rat) / 1099511627776), ((796665312177 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G016082P05LogPositive_exact : logPos q11EdgeS004G016082P05LogArgument q11EdgeS004G016082P05LogK = q11EdgeS004G016082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G016082P05LogArgument q11EdgeS004G016082P05LogK q11EdgeS004G016082P05LogDown q11EdgeS004G016082P05LogUp q11EdgeS004G016082P05LogY q11EdgeS004G016082P05LogH0 q11EdgeS004G016082P05LogP6 q11EdgeS004G016082P05LogPositive
    q11EdgeS004G016082P05LogDown_exact q11EdgeS004G016082P05LogUp_exact q11EdgeS004G016082P05LogY_exact q11EdgeS004G016082P05LogH0_exact q11EdgeS004G016082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P05LogDown = N3.frac (1134601861323) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G016082P05LogUp = N3.frac (283650465331) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G016082P05LogY = N3.frac (35090233547) (2234113489099) := rfl
  have hBridge7 : q11EdgeS004G016082P05LogH0 = N3.frac (10734733401502473064938157172108780315423396146183470650350608749071359968438074404314387642904098322714005877145651026353904268) (10733850604931760410031991954472634118418313443392433091536060253231190406235049633181185017099669822063850435472869938751938465) := rfl
  have hBridge8 : q11EdgeS004G016082P05LogP6 = N3.frac (3485259379567624532964842604997384313965452680606225388605896286740741043454306166595385764155827984995188503876750273618084241) (15461896754391950286801977798756989624099445040177045005536942899683609542235874410079291277159148919780394205878446477069889409310082358050559590801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1134601861323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134601861322 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G016082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2234113489099 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2234113489098 rfl
  have hInt15 : (0 : Int) * 2234113489099 ≤ (35090233547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35090233547 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G016082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10733850604931760410031991954472634118418313443392433091536060253231190406235049633181185017099669822063850435472869938751938465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23980640426451507066456888427619952968812768186236485721226534817722628287167001940291857341392005323611945389552784016820123673490896293035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35090233547 : Int) * (10734733401502473064938157172108780315423396146183470650350608749071359968438074404314387642904098322714005877145651026353904268 : Int) * (23980640426451507066456888427619952968812768186236485721226534817722628287167001940291857341392005323611945389552784016820123673490896293035 : Int) = (376684302123503500546756832281090175757523296957477737831822838438535540661398579654354766801795647467485441116971484250118752639400078596 : Int) * 2234113489099 * 10733850604931760410031991954472634118418313443392433091536060253231190406235049633181185017099669822063850435472869938751938465 := rfl
  have hBridge21 : (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogH0) = N3.frac (376684302123503500546756832281090175757523296957477737831822838438535540661398579654354766801795647467485441116971484250118752639400078596) (23980640426451507066456888427619952968812768186236485721226534817722628287167001940291857341392005323611945389552784016820123673490896293035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (23980640426451507066456888427619952968812768186236485721226534817722628287167001940291857341392005323611945389552784016820123673490896293035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23980640426451507066456888427619952968812768186236485721226534817722628287167001940291857341392005323611945389552784016820123673490896293035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (376684302123503500546756832281090175757523296957477737831822838438535540661398579654354766801795647467485441116971484250118752639400078596 : Int) * (23980640426451507066456888427619952968812768186236485721226534817722628287167001940291857341392005323611945389552784016820123673490896293035 : Int) = (753368604247007001093513664562180351515046593914955475663645676877071081322797159308709533603591294934970882233942968500237505278800157192 : Int) * 1 * 23980640426451507066456888427619952968812768186236485721226534817722628287167001940291857341392005323611945389552784016820123673490896293035 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogH0)) = N3.frac (753368604247007001093513664562180351515046593914955475663645676877071081322797159308709533603591294934970882233942968500237505278800157192) (23980640426451507066456888427619952968812768186236485721226534817722628287167001940291857341392005323611945389552784016820123673490896293035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15461896754391950286801977798756989624099445040177045005536942899683609542235874410079291277159148919780394205878446477069889409310082358050559590801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34543632106043103907446520350474913754310551614459528254007691275554083257586959583949413768459142037879913356148739395168335326307816231343381079253839814178299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35090233547 : Int) * (3485259379567624532964842604997384313965452680606225388605896286740741043454306166595385764155827984995188503876750273618084241 : Int) * (34543632106043103907446520350474913754310551614459528254007691275554083257586959583949413768459142037879913356148739395168335326307816231343381079253839814178299 : Int) = (122298565600900264741743127349454084901162108252049646428301733442992682654660079008674376316787065294639576272324682004654728699410232827 : Int) * 2234113489099 * 15461896754391950286801977798756989624099445040177045005536942899683609542235874410079291277159148919780394205878446477069889409310082358050559590801 := rfl
  have hBridge31 : (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogP6) = N3.frac (122298565600900264741743127349454084901162108252049646428301733442992682654660079008674376316787065294639576272324682004654728699410232827) (34543632106043103907446520350474913754310551614459528254007691275554083257586959583949413768459142037879913356148739395168335326307816231343381079253839814178299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2234113489099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (35090233547 : Int) * (35090233547 : Int) * (4991263082174107591831801 : Int) = (1231324490383004201209 : Int) * 2234113489099 * 2234113489099 := rfl
  have hBridge36 : (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogY) = N3.frac (1231324490383004201209) (4991263082174107591831801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G016082P05LogY ^ 2) = (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogY) := pow_two q11EdgeS004G016082P05LogY
  have hBridge38 : (q11EdgeS004G016082P05LogY ^ 2) = N3.frac (1231324490383004201209) (4991263082174107591831801) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4991263082174107591831801 - (1231324490383004201209 : Int) * 1) * (4991263082174107591831801 : Int) = (4990031757683724587630592 : Int) * 1 * 4991263082174107591831801 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G016082P05LogY ^ 2)) = N3.frac (4990031757683724587630592) (4991263082174107591831801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (34543632106043103907446520350474913754310551614459528254007691275554083257586959583949413768459142037879913356148739395168335326307816231343381079253839814178299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4991263082174107591831801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34535110331193996123758396328302189777417852167477636147754204655605878564524693389469584242590233783109771771437106609656587163369835741217705413051704942788608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4990031757683724587630592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (122298565600900264741743127349454084901162108252049646428301733442992682654660079008674376316787065294639576272324682004654728699410232827 : Int) * 4991263082174107591831801 * (34535110331193996123758396328302189777417852167477636147754204655605878564524693389469584242590233783109771771437106609656587163369835741217705413051704942788608 : Int) = (122298565600900264741743127349454084901162108252049646428301733442992682654660079008674376316787065294639576272324682004654728699410232827 : Int) * 34543632106043103907446520350474913754310551614459528254007691275554083257586959583949413768459142037879913356148739395168335326307816231343381079253839814178299 * (4990031757683724587630592 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogP6) / ((1 : Rat) - (q11EdgeS004G016082P05LogY ^ 2))) = N3.frac (122298565600900264741743127349454084901162108252049646428301733442992682654660079008674376316787065294639576272324682004654728699410232827) (34535110331193996123758396328302189777417852167477636147754204655605878564524693389469584242590233783109771771437106609656587163369835741217705413051704942788608) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34535110331193996123758396328302189777417852167477636147754204655605878564524693389469584242590233783109771771437106609656587163369835741217705413051704942788608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17267555165596998061879198164151094888708926083738818073877102327802939282262346694734792121295116891554885885718553304828293581684917870608852706525852471394304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (122298565600900264741743127349454084901162108252049646428301733442992682654660079008674376316787065294639576272324682004654728699410232827 : Int) * (17267555165596998061879198164151094888708926083738818073877102327802939282262346694734792121295116891554885885718553304828293581684917870608852706525852471394304 : Int) = (122298565600900264741743127349454084901162108252049646428301733442992682654660079008674376316787065294639576272324682004654728699410232827 : Int) * 1 * 34535110331193996123758396328302189777417852167477636147754204655605878564524693389469584242590233783109771771437106609656587163369835741217705413051704942788608 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogP6) / ((1 : Rat) - (q11EdgeS004G016082P05LogY ^ 2)))) = N3.frac (122298565600900264741743127349454084901162108252049646428301733442992682654660079008674376316787065294639576272324682004654728699410232827) (17267555165596998061879198164151094888708926083738818073877102327802939282262346694734792121295116891554885885718553304828293581684917870608852706525852471394304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G016082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G016082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G016082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G016082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((283650465331 : Int) * 1099511627776 - (1134601861323 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G016082P05LogUp - q11EdgeS004G016082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1134601861323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1134601861323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1134601861323 : Int) = (1 : Int) * 1099511627776 * (1134601861323 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G016082P05LogUp - q11EdgeS004G016082P05LogDown) / q11EdgeS004G016082P05LogDown) = N3.frac (1) (1134601861323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (23980640426451507066456888427619952968812768186236485721226534817722628287167001940291857341392005323611945389552784016820123673490896293035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17267555165596998061879198164151094888708926083738818073877102327802939282262346694734792121295116891554885885718553304828293581684917870608852706525852471394304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2849146602323504680210067697084930656636972803816904982189721884087484981573287204631240700013694287106556171143561295296668440978011448650460696576765657780060160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((753368604247007001093513664562180351515046593914955475663645676877071081322797159308709533603591294934970882233942968500237505278800157192 : Int) * 17267555165596998061879198164151094888708926083738818073877102327802939282262346694734792121295116891554885885718553304828293581684917870608852706525852471394304 - (122298565600900264741743127349454084901162108252049646428301733442992682654660079008674376316787065294639576272324682004654728699410232827 : Int) * 23980640426451507066456888427619952968812768186236485721226534817722628287167001940291857341392005323611945389552784016820123673490896293035) * (2849146602323504680210067697084930656636972803816904982189721884087484981573287204631240700013694287106556171143561295296668440978011448650460696576765657780060160 : Int) = (89507934772248253474517593012314548426239036964774132212550081716040306465336661703033993067295437006561992401194551951157271743074908935465224174631369417012537 : Int) * 23980640426451507066456888427619952968812768186236485721226534817722628287167001940291857341392005323611945389552784016820123673490896293035 * 17267555165596998061879198164151094888708926083738818073877102327802939282262346694734792121295116891554885885718553304828293581684917870608852706525852471394304 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogP6) / ((1 : Rat) - (q11EdgeS004G016082P05LogY ^ 2))))) = N3.frac (89507934772248253474517593012314548426239036964774132212550081716040306465336661703033993067295437006561992401194551951157271743074908935465224174631369417012537) (2849146602323504680210067697084930656636972803816904982189721884087484981573287204631240700013694287106556171143561295296668440978011448650460696576765657780060160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G016082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2849146602323504680210067697084930656636972803816904982189721884087484981573287204631240700013694287106556171143561295296668440978011448650460696576765657780060160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (271715793831205814381605882366650643981644897824945924967739284905193803937271805251239843369836262427001587976795320062319606874276299347921437890698018816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((89507934772248253474517593012314548426239036964774132212550081716040306465336661703033993067295437006561992401194551951157271743074908935465224174631369417012537 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2849146602323504680210067697084930656636972803816904982189721884087484981573287204631240700013694287106556171143561295296668440978011448650460696576765657780060160) * (271715793831205814381605882366650643981644897824945924967739284905193803937271805251239843369836262427001587976795320062319606874276299347921437890698018816000000000000000000000 : Int) = (196875178258393597230086985029974217107052149307797792265012448265369423801208080065503718513685289635691975180824019226404428598802404743951652947960163159597463233290111505897 : Int) * 2849146602323504680210067697084930656636972803816904982189721884087484981573287204631240700013694287106556171143561295296668440978011448650460696576765657780060160 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogP6) / ((1 : Rat) - (q11EdgeS004G016082P05LogY ^ 2))))) + ((q11EdgeS004G016082P05LogK : Rat) * L2.lo)) = N3.frac (196875178258393597230086985029974217107052149307797792265012448265369423801208080065503718513685289635691975180824019226404428598802404743951652947960163159597463233290111505897) (271715793831205814381605882366650643981644897824945924967739284905193803937271805251239843369836262427001587976795320062319606874276299347921437890698018816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (23980640426451507066456888427619952968812768186236485721226534817722628287167001940291857341392005323611945389552784016820123673490896293035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17267555165596998061879198164151094888708926083738818073877102327802939282262346694734792121295116891554885885718553304828293581684917870608852706525852471394304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2849146602323504680210067697084930656636972803816904982189721884087484981573287204631240700013694287106556171143561295296668440978011448650460696576765657780060160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((753368604247007001093513664562180351515046593914955475663645676877071081322797159308709533603591294934970882233942968500237505278800157192 : Int) * 17267555165596998061879198164151094888708926083738818073877102327802939282262346694734792121295116891554885885718553304828293581684917870608852706525852471394304 + (122298565600900264741743127349454084901162108252049646428301733442992682654660079008674376316787065294639576272324682004654728699410232827 : Int) * 23980640426451507066456888427619952968812768186236485721226534817722628287167001940291857341392005323611945389552784016820123673490896293035) * (2849146602323504680210067697084930656636972803816904982189721884087484981573287204631240700013694287106556171143561295296668440978011448650460696576765657780060160 : Int) = (89507934772248253474557951538962845513603812196799452060567465211763482848658001275070180652571474832634854945379091682704502803244776080526760235102174793845447 : Int) * 23980640426451507066456888427619952968812768186236485721226534817722628287167001940291857341392005323611945389552784016820123673490896293035 * 17267555165596998061879198164151094888708926083738818073877102327802939282262346694734792121295116891554885885718553304828293581684917870608852706525852471394304 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogP6) / ((1 : Rat) - (q11EdgeS004G016082P05LogY ^ 2))))) = N3.frac (89507934772248253474557951538962845513603812196799452060567465211763482848658001275070180652571474832634854945379091682704502803244776080526760235102174793845447) (2849146602323504680210067697084930656636972803816904982189721884087484981573287204631240700013694287106556171143561295296668440978011448650460696576765657780060160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2849146602323504680210067697084930656636972803816904982189721884087484981573287204631240700013694287106556171143561295296668440978011448650460696576765657780060160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1134601861323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (407020943189072097172866813869275808090996114830986426027103126298212140224755314947320100001956326729508024449080185042381205854001635521494385225252236825722880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((89507934772248253474557951538962845513603812196799452060567465211763482848658001275070180652571474832634854945379091682704502803244776080526760235102174793845447 : Int) * 1134601861323 + (1 : Int) * 2849146602323504680210067697084930656636972803816904982189721884087484981573287204631240700013694287106556171143561295296668440978011448650460696576765657780060160) * (407020943189072097172866813869275808090996114830986426027103126298212140224755314947320100001956326729508024449080185042381205854001635521494385225252236825722880 : Int) = (12786847824965627952017103925187459291113203533505171933967072248410124334198464760129644488801694369641064985599427080155407883171110187607681504653672822812481 : Int) * 2849146602323504680210067697084930656636972803816904982189721884087484981573287204631240700013694287106556171143561295296668440978011448650460696576765657780060160 * 1134601861323 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogP6) / ((1 : Rat) - (q11EdgeS004G016082P05LogY ^ 2))))) + ((q11EdgeS004G016082P05LogUp - q11EdgeS004G016082P05LogDown) / q11EdgeS004G016082P05LogDown)) = N3.frac (12786847824965627952017103925187459291113203533505171933967072248410124334198464760129644488801694369641064985599427080155407883171110187607681504653672822812481) (407020943189072097172866813869275808090996114830986426027103126298212140224755314947320100001956326729508024449080185042381205854001635521494385225252236825722880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G016082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (407020943189072097172866813869275808090996114830986426027103126298212140224755314947320100001956326729508024449080185042381205854001635521494385225252236825722880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (38816541975886544911657983195235806283092128260706560709677040700741971991038829321605691909976608918143083996685045723188515267753757049703062555814002688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((12786847824965627952017103925187459291113203533505171933967072248410124334198464760129644488801694369641064985599427080155407883171110187607681504653672822812481 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 407020943189072097172866813869275808090996114830986426027103126298212140224755314947320100001956326729508024449080185042381205854001635521494385225252236825722880) * (38816541975886544911657983195235806283092128260706560709677040700741971991038829321605691909976608918143083996685045723188515267753757049703062555814002688000000000000000000000 : Int) = (28125025465519011201637924537852472823881511696305694310360408869467157066535921793387512135886469887813979405949352805825637283794467479719757341855255021282005129809800356209 : Int) * 407020943189072097172866813869275808090996114830986426027103126298212140224755314947320100001956326729508024449080185042381205854001635521494385225252236825722880 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogP6) / ((1 : Rat) - (q11EdgeS004G016082P05LogY ^ 2))))) + ((q11EdgeS004G016082P05LogUp - q11EdgeS004G016082P05LogDown) / q11EdgeS004G016082P05LogDown)) + ((q11EdgeS004G016082P05LogK : Rat) * L2.hi)) = N3.frac (28125025465519011201637924537852472823881511696305694310360408869467157066535921793387512135886469887813979405949352805825637283794467479719757341855255021282005129809800356209) (38816541975886544911657983195235806283092128260706560709677040700741971991038829321605691909976608918143083996685045723188515267753757049703062555814002688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (271715793831205814381605882366650643981644897824945924967739284905193803937271805251239843369836262427001587976795320062319606874276299347921437890698018816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (796665312175 : Int) * 271715793831205814381605882366650643981644897824945924967739284905193803937271805251239843369836262427001587976795320062319606874276299347921437890698018816000000000000000000000 ≤ (196875178258393597230086985029974217107052149307797792265012448265369423801208080065503718513685289635691975180824019226404428598802404743951652947960163159597463233290111505897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160989454351910858935032505884216838629618406244794752151835681083106699800936124334310154883262424454039007095763503245794886989885168889697325708890191755122533893357092995072 rfl
  have hInt114 : (196875178258393597230086985029974217107052149307797792265012448265369423801208080065503718513685289635691975180824019226404428598802404743951652947960163159597463233290111505897 : Int) * 1099511627776 < ((796665312175 : Int)+1) * 271715793831205814381605882366650643981644897824945924967739284905193803937271805251239843369836262427001587976795320062319606874276299347921437890698018816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110726339479294955446573376482433805352026491580151172815903603822087104136335680916929688486573837972962580881031816816524719884391130458224112181807827060877466106642907004927 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogP6) / ((1 : Rat) - (q11EdgeS004G016082P05LogY ^ 2))))) + ((q11EdgeS004G016082P05LogK : Rat) * L2.lo))) = N3.frac (796665312175) 1099511627776 := root129_rdn_cert (796665312175 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (38816541975886544911657983195235806283092128260706560709677040700741971991038829321605691909976608918143083996685045723188515267753757049703062555814002688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((796665312177 : Int)-1) * 38816541975886544911657983195235806283092128260706560709677040700741971991038829321605691909976608918143083996685045723188515267753757049703062555814002688000000000000000000000 < (28125025465519011201637924537852472823881511696305694310360408869467157066535921793387512135886469887813979405949352805825637283794467479719757341855255021282005129809800356209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21798000582840642013329353480111700372632814776079163296280860931175272589555774639494178454430960469032701932247107654421118151215584120179469001751853526355770932942218461183 rfl
  have hInt118 : (28125025465519011201637924537852472823881511696305694310360408869467157066535921793387512135886469887813979405949352805825637283794467479719757341855255021282005129809800356209 : Int) * 1099511627776 ≤ (796665312177 : Int) * 38816541975886544911657983195235806283092128260706560709677040700741971991038829321605691909976608918143083996685045723188515267753757049703062555814002688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17018541393045902898328629715124105910459313484627397413396179769566699401483054682111513455545648449110382064437938068767397116538172929523593554062149161644229067057781538816 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogP6) / ((1 : Rat) - (q11EdgeS004G016082P05LogY ^ 2))))) + ((q11EdgeS004G016082P05LogUp - q11EdgeS004G016082P05LogDown) / q11EdgeS004G016082P05LogDown)) + ((q11EdgeS004G016082P05LogK : Rat) * L2.hi))) = N3.frac (796665312177) 1099511627776 := root129_rup_cert (796665312177 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G016082P05LogPositive.lo = N3.frac (796665312175) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G016082P05LogPositive.hi = N3.frac (796665312177) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (796665312175 : Int) * 1099511627776 = (796665312175 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogP6) / ((1 : Rat) - (q11EdgeS004G016082P05LogY ^ 2))))) + ((q11EdgeS004G016082P05LogK : Rat) * L2.lo))) = q11EdgeS004G016082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (796665312177 : Int) * 1099511627776 = (796665312177 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G016082P05LogY * q11EdgeS004G016082P05LogP6) / ((1 : Rat) - (q11EdgeS004G016082P05LogY ^ 2))))) + ((q11EdgeS004G016082P05LogUp - q11EdgeS004G016082P05LogDown) / q11EdgeS004G016082P05LogDown)) + ((q11EdgeS004G016082P05LogK : Rat) * L2.hi))) = q11EdgeS004G016082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G016082P05LogValue : QI := ⟨((796665312175 : Rat) / 1099511627776), ((796665312177 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G016082P05LogValue_exact : logI q11EdgeS004G016082P05LogArgument = q11EdgeS004G016082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G016082P05LogArgument q11EdgeS004G016082P05LogK q11EdgeS004G016082P05LogPositive q11EdgeS004G016082P05LogValue q11EdgeS004G016082P05LogK_exact q11EdgeS004G016082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P05LogArgument = N3.frac (959593754962382967934818094924321) (464958029546735855429133025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (464958029546735855429133025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464958029546735855429133024999999 rfl
  have hInt7 : (0 : Int) * 464958029546735855429133025000000 < (959593754962382967934818094924321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 959593754962382967934818094924320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G016082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082P05LogPositive.lo = N3.frac (796665312175) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G016082P05LogPositive.hi = N3.frac (796665312177) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G016082P05LogValue.lo = N3.frac (796665312175) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G016082P05LogValue.hi = N3.frac (796665312177) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (796665312175 : Int) * 1099511627776 = (796665312175 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G016082P05LogPositive.lo = q11EdgeS004G016082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (796665312177 : Int) * 1099511627776 = (796665312177 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G016082P05LogPositive.hi = q11EdgeS004G016082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G016082P05AtanMagnitude : Rat := ((26657004968478889 : Rat) / 15779665429687500)
def q11EdgeS004G016082P05AtanReduced : Rat := ((15779665429687500 : Rat) / 26657004968478889)
def q11EdgeS004G016082P05AtanRatio : Rat := ((4902325890896111 : Rat) / 69093675366645278)
def q11EdgeS004G016082P05AtanDown : Rat := ((1218943949 : Rat) / 17179869184)
def q11EdgeS004G016082P05AtanUp : Rat := ((78012412737 : Rat) / 1099511627776)
def q11EdgeS004G016082P05AtanIndex : Nat := 2
theorem q11EdgeS004G016082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G016082P05AtanArgument = q11EdgeS004G016082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G016082P05AtanArgument = N3.frac (26657004968478889) (15779665429687500) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15779665429687500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15779665429687499 rfl
  have hInt5 : (0 : Int) * 15779665429687500 ≤ (26657004968478889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26657004968478889 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G016082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G016082P05AtanMagnitude = N3.frac (26657004968478889) (15779665429687500) := rfl
  have hInt8 : (15779665429687500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15779665429687500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (26657004968478889 : Int) * 15779665429687500 = (26657004968478889 : Int) * 15779665429687500 := rfl
  have hBridge11 : q11EdgeS004G016082P05AtanArgument = q11EdgeS004G016082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G016082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G016082P05AtanMagnitude = q11EdgeS004G016082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G016082P05AtanMagnitude = N3.frac (26657004968478889) (15779665429687500) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15779665429687500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15779665429687499 rfl
  have hInt5 : (1 : Int) * 15779665429687500 < (26657004968478889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10877339538791388 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G016082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (15779665429687500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26657004968478889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (26657004968478889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 15779665429687500 * (26657004968478889 : Int) = (15779665429687500 : Int) * 1 * (26657004968478889 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G016082P05AtanMagnitude) = N3.frac (15779665429687500) (26657004968478889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G016082P05AtanReduced = N3.frac (15779665429687500) (26657004968478889) := rfl
  have hInt14 : (26657004968478889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (26657004968478889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (15779665429687500 : Int) * 26657004968478889 = (15779665429687500 : Int) * 26657004968478889 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G016082P05AtanMagnitude) = q11EdgeS004G016082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G016082P05AtanIndex_exact : atIdx q11EdgeS004G016082P05AtanReduced = q11EdgeS004G016082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G016082P05AtanReduced = N3.frac (15779665429687500) (26657004968478889) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (26657004968478889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26657004968478888 rfl
  have hInt12 : (1 : Int) * 26657004968478889 ≤ (15779665429687500 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99580318469021111 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G016082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (26657004968478889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26657004968478888 rfl
  have hInt24 : (3 : Int) * 26657004968478889 ≤ (15779665429687500 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46266308532063333 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G016082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (26657004968478889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26657004968478888 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (15779665429687500 : Int) * 8 < (5 : Int) * 26657004968478889 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7047701404894444 rfl
  have hBridge37 : q11EdgeS004G016082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G016082P05AtanIndex]
theorem q11EdgeS004G016082P05AtanRatio_exact : (q11EdgeS004G016082P05AtanReduced - (q11EdgeS004G016082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G016082P05AtanReduced * ((q11EdgeS004G016082P05AtanIndex : Rat) / 4)) = q11EdgeS004G016082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G016082P05AtanReduced = N3.frac (15779665429687500) (26657004968478889) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G016082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G016082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G016082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G016082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (26657004968478889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53314009936957778 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((15779665429687500 : Int) * 2 - (1 : Int) * 26657004968478889) * (53314009936957778 : Int) = (4902325890896111 : Int) * 26657004968478889 * 2 := rfl
  have hBridge16 : (q11EdgeS004G016082P05AtanReduced - ((q11EdgeS004G016082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (4902325890896111) (53314009936957778) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (26657004968478889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26657004968478889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15779665429687500 : Int) * (1 : Int) * (26657004968478889 : Int) = (7889832714843750 : Int) * 26657004968478889 * 2 := rfl
  have hBridge22 : (q11EdgeS004G016082P05AtanReduced * ((q11EdgeS004G016082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (7889832714843750) (26657004968478889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26657004968478889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26657004968478889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 26657004968478889 + (7889832714843750 : Int) * 1) * (26657004968478889 : Int) = (34546837683322639 : Int) * 1 * 26657004968478889 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G016082P05AtanReduced * ((q11EdgeS004G016082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (34546837683322639) (26657004968478889) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (53314009936957778 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (26657004968478889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69093675366645278 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34546837683322639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4902325890896111 : Int) * 26657004968478889 * (69093675366645278 : Int) = (4902325890896111 : Int) * 53314009936957778 * (34546837683322639 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G016082P05AtanReduced - ((q11EdgeS004G016082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082P05AtanReduced * ((q11EdgeS004G016082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4902325890896111) (69093675366645278) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G016082P05AtanRatio = N3.frac (4902325890896111) (69093675366645278) := rfl
  have hInt35 : (69093675366645278 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (69093675366645278 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4902325890896111 : Int) * 69093675366645278 = (4902325890896111 : Int) * 69093675366645278 := rfl
  have hBridge38 : ((q11EdgeS004G016082P05AtanReduced - ((q11EdgeS004G016082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G016082P05AtanReduced * ((q11EdgeS004G016082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G016082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G016082P05AtanDown_exact : rdn q11EdgeS004G016082P05AtanRatio = q11EdgeS004G016082P05AtanDown := by
  have hBridge1 : q11EdgeS004G016082P05AtanRatio = N3.frac (4902325890896111) (69093675366645278) := rfl
  have hInt2 : 0 < (69093675366645278 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (78012412736 : Int) * 69093675366645278 ≤ (4902325890896111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37684829876518528 rfl
  have hInt4 : (4902325890896111 : Int) * 1099511627776 < ((78012412736 : Int)+1) * 69093675366645278 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31408845490126749 rfl
  have hBridge5 : (rdn q11EdgeS004G016082P05AtanRatio) = N3.frac (78012412736) 1099511627776 := root129_rdn_cert (78012412736 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082P05AtanDown = N3.frac (1218943949) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78012412736 : Int) * 17179869184 = (1218943949 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G016082P05AtanRatio) = q11EdgeS004G016082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G016082P05AtanUp_exact : rup q11EdgeS004G016082P05AtanRatio = q11EdgeS004G016082P05AtanUp := by
  have hBridge1 : q11EdgeS004G016082P05AtanRatio = N3.frac (4902325890896111) (69093675366645278) := rfl
  have hInt2 : 0 < (69093675366645278 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((78012412737 : Int)-1) * 69093675366645278 < (4902325890896111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37684829876518527 rfl
  have hInt4 : (4902325890896111 : Int) * 1099511627776 ≤ (78012412737 : Int) * 69093675366645278 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31408845490126750 rfl
  have hBridge5 : (rup q11EdgeS004G016082P05AtanRatio) = N3.frac (78012412737) 1099511627776 := root129_rup_cert (78012412737 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G016082P05AtanUp = N3.frac (78012412737) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (78012412737 : Int) * 1099511627776 = (78012412737 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G016082P05AtanRatio) = q11EdgeS004G016082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G016082P05AtanH0 : Rat := ((7747731809375956818244273111211101909377858171605314074577506104341401468459224751709551755413078234486573 : Rat) / (3465 * 2 ^ 340))
def q11EdgeS004G016082P05AtanH1 : Rat := ((8738396475405450516848840835851898930007615549659800764807702902910729252548247399067 : Rat) / (3465 * 2 ^ 272))
def q11EdgeS004G016082P05AtanH2 : Rat := ((17753909253695760704521293505856497616536964867238097908477090013 : Rat) / (3465 * 2 ^ 204))
def q11EdgeS004G016082P05AtanH3 : Rat := ((8590487968971832725193215392852631798954415 : Rat) / (693 * 2 ^ 136))
def q11EdgeS004G016082P05AtanH4 : Rat := ((3233254537815647653007 : Rat) / (99 * 2 ^ 68))
def q11EdgeS004G016082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G016082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G016082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G016082P05AtanP1 : Rat := ((1485824350803714601 : Rat) / (1 * 2 ^ 68))
def q11EdgeS004G016082P05AtanP2 : Rat := ((2207674001441279949878625859860589201 : Rat) / (1 * 2 ^ 136))
def q11EdgeS004G016082P05AtanP3 : Rat := ((3280215789977728673902893586966550821578979715306623801 : Rat) / (1 * 2 ^ 204))
def q11EdgeS004G016082P05AtanP4 : Rat := ((4873824496639752546213978827005867078208833703070221231690111090877818401 : Rat) / (1 * 2 ^ 272))
def q11EdgeS004G016082P05AtanP5 : Rat := ((7241647118651001421800074609968856951235507984544053040270594045240871646134404905910173001 : Rat) / (1 * 2 ^ 340))
def q11EdgeS004G016082P05AtanP6 : Rat := ((10759815628819214588944560953280960066733830835043300411755716977567806132154825285925920388924411585339687601 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS004G016082P05AtanH6_exact : hsum (-q11EdgeS004G016082P05AtanDown ^ 2) 6 0 = q11EdgeS004G016082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G016082P05AtanDown = N3.frac (1218943949) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1218943949 : Int) * (1218943949 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1485824350803714601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanDown) = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P05AtanDown ^ 2) = (q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanDown) := pow_two q11EdgeS004G016082P05AtanDown
  have hBridge8 : (q11EdgeS004G016082P05AtanDown ^ 2) = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P05AtanDown ^ 2)) = N3.frac (-1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G016082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G016082P05AtanH5_exact : hsum (-q11EdgeS004G016082P05AtanDown ^ 2) 5 1 = q11EdgeS004G016082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G016082P05AtanDown = N3.frac (1218943949) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1218943949 : Int) * (1218943949 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1485824350803714601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanDown) = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P05AtanDown ^ 2) = (q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanDown) := pow_two q11EdgeS004G016082P05AtanDown
  have hBridge8 : (q11EdgeS004G016082P05AtanDown ^ 2) = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P05AtanDown ^ 2)) = N3.frac (-1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1485824350803714601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P05AtanDown ^ 2)) * q11EdgeS004G016082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082P05AtanDown ^ 2)) * q11EdgeS004G016082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G016082P05AtanDown ^ 2)) * q11EdgeS004G016082P05AtanH6)) = q11EdgeS004G016082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P05AtanDown ^ 2) 5 0 q11EdgeS004G016082P05AtanH6 q11EdgeS004G016082P05AtanH5 q11EdgeS004G016082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_814f7ab23440de40 : q11EdgeS004G016082P05AtanH4 = N3.frac (3233254537815647653007) (((99 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS004G016082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P05AtanH4_exact : hsum (-q11EdgeS004G016082P05AtanDown ^ 2) 4 2 = q11EdgeS004G016082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G016082P05AtanDown = N3.frac (1218943949) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1218943949 : Int) * (1218943949 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1485824350803714601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanDown) = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P05AtanDown ^ 2) = (q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanDown) := pow_two q11EdgeS004G016082P05AtanDown
  have hBridge8 : (q11EdgeS004G016082P05AtanDown ^ 2) = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P05AtanDown ^ 2)) = N3.frac (-1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P05AtanH4 = N3.frac (3233254537815647653007) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_814f7ab23440de40
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1485824350803714601 : Int) * (1 : Int) * (((11 * 2 ^ 68 : Nat) : Int) : Int) = (-1485824350803714601 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P05AtanDown ^ 2)) * q11EdgeS004G016082P05AtanH5) = N3.frac (-1485824350803714601) (((11 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 68 : Nat) : Int) + (-1485824350803714601 : Int) * 9) * (((99 * 2 ^ 68 : Nat) : Int) : Int) = (3233254537815647653007 : Int) * 9 * ((11 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082P05AtanDown ^ 2)) * q11EdgeS004G016082P05AtanH5)) = N3.frac (3233254537815647653007) (((99 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3233254537815647653007 : Int) * ((99 * 2 ^ 68 : Nat) : Int) = (3233254537815647653007 : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G016082P05AtanDown ^ 2)) * q11EdgeS004G016082P05AtanH5)) = q11EdgeS004G016082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P05AtanDown ^ 2) 4 1 q11EdgeS004G016082P05AtanH5 q11EdgeS004G016082P05AtanH4 q11EdgeS004G016082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2fd832148b3aa64a : q11EdgeS004G016082P05AtanH3 = N3.frac (8590487968971832725193215392852631798954415) (((693 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS004G016082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P05AtanH3_exact : hsum (-q11EdgeS004G016082P05AtanDown ^ 2) 3 3 = q11EdgeS004G016082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G016082P05AtanDown = N3.frac (1218943949) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1218943949 : Int) * (1218943949 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1485824350803714601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanDown) = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P05AtanDown ^ 2) = (q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanDown) := pow_two q11EdgeS004G016082P05AtanDown
  have hBridge8 : (q11EdgeS004G016082P05AtanDown ^ 2) = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P05AtanDown ^ 2)) = N3.frac (-1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P05AtanH3 = N3.frac (8590487968971832725193215392852631798954415) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_2fd832148b3aa64a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P05AtanH4 = N3.frac (3233254537815647653007) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_814f7ab23440de40
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1485824350803714601 : Int) * (3233254537815647653007 : Int) * (((99 * 2 ^ 136 : Nat) : Int) : Int) = (-4804048324633098974650093985443107455207 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P05AtanDown ^ 2)) * q11EdgeS004G016082P05AtanH4) = N3.frac (-4804048324633098974650093985443107455207) (((99 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 136 : Nat) : Int) + (-4804048324633098974650093985443107455207 : Int) * 7) * (((693 * 2 ^ 136 : Nat) : Int) : Int) = (8590487968971832725193215392852631798954415 : Int) * 7 * ((99 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082P05AtanDown ^ 2)) * q11EdgeS004G016082P05AtanH4)) = N3.frac (8590487968971832725193215392852631798954415) (((693 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8590487968971832725193215392852631798954415 : Int) * ((693 * 2 ^ 136 : Nat) : Int) = (8590487968971832725193215392852631798954415 : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G016082P05AtanDown ^ 2)) * q11EdgeS004G016082P05AtanH4)) = q11EdgeS004G016082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P05AtanDown ^ 2) 3 2 q11EdgeS004G016082P05AtanH4 q11EdgeS004G016082P05AtanH3 q11EdgeS004G016082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_86f6ea65ad51d47f : q11EdgeS004G016082P05AtanH2 = N3.frac (17753909253695760704521293505856497616536964867238097908477090013) (((3465 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS004G016082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P05AtanH2_exact : hsum (-q11EdgeS004G016082P05AtanDown ^ 2) 2 4 = q11EdgeS004G016082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G016082P05AtanDown = N3.frac (1218943949) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1218943949 : Int) * (1218943949 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1485824350803714601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanDown) = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P05AtanDown ^ 2) = (q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanDown) := pow_two q11EdgeS004G016082P05AtanDown
  have hBridge8 : (q11EdgeS004G016082P05AtanDown ^ 2) = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P05AtanDown ^ 2)) = N3.frac (-1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P05AtanH2 = N3.frac (17753909253695760704521293505856497616536964867238097908477090013) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_86f6ea65ad51d47f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P05AtanH3 = N3.frac (8590487968971832725193215392852631798954415) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_2fd832148b3aa64a
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1485824350803714601 : Int) * (8590487968971832725193215392852631798954415 : Int) * (((693 * 2 ^ 204 : Nat) : Int) : Int) = (-12763956209584694137596434804462664045844385565101809868913415 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P05AtanDown ^ 2)) * q11EdgeS004G016082P05AtanH3) = N3.frac (-12763956209584694137596434804462664045844385565101809868913415) (((693 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 204 : Nat) : Int) + (-12763956209584694137596434804462664045844385565101809868913415 : Int) * 5) * (((3465 * 2 ^ 204 : Nat) : Int) : Int) = (17753909253695760704521293505856497616536964867238097908477090013 : Int) * 5 * ((693 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082P05AtanDown ^ 2)) * q11EdgeS004G016082P05AtanH3)) = N3.frac (17753909253695760704521293505856497616536964867238097908477090013) (((3465 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (17753909253695760704521293505856497616536964867238097908477090013 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) = (17753909253695760704521293505856497616536964867238097908477090013 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G016082P05AtanDown ^ 2)) * q11EdgeS004G016082P05AtanH3)) = q11EdgeS004G016082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P05AtanDown ^ 2) 2 3 q11EdgeS004G016082P05AtanH3 q11EdgeS004G016082P05AtanH2 q11EdgeS004G016082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_485012cfd6642467 : q11EdgeS004G016082P05AtanH1 = N3.frac (8738396475405450516848840835851898930007615549659800764807702902910729252548247399067) (((3465 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS004G016082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P05AtanH1_exact : hsum (-q11EdgeS004G016082P05AtanDown ^ 2) 1 5 = q11EdgeS004G016082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G016082P05AtanDown = N3.frac (1218943949) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1218943949 : Int) * (1218943949 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1485824350803714601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanDown) = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P05AtanDown ^ 2) = (q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanDown) := pow_two q11EdgeS004G016082P05AtanDown
  have hBridge8 : (q11EdgeS004G016082P05AtanDown ^ 2) = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P05AtanDown ^ 2)) = N3.frac (-1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P05AtanH1 = N3.frac (8738396475405450516848840835851898930007615549659800764807702902910729252548247399067) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_485012cfd6642467
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P05AtanH2 = N3.frac (17753909253695760704521293505856497616536964867238097908477090013) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_86f6ea65ad51d47f
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1485824350803714601 : Int) * (17753909253695760704521293505856497616536964867238097908477090013 : Int) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (-26379190691100564838575189074524262070430931219969340840122617590967815467439379813 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P05AtanDown ^ 2)) * q11EdgeS004G016082P05AtanH2) = N3.frac (-26379190691100564838575189074524262070430931219969340840122617590967815467439379813) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) + (-26379190691100564838575189074524262070430931219969340840122617590967815467439379813 : Int) * 3) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (8738396475405450516848840835851898930007615549659800764807702902910729252548247399067 : Int) * 3 * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082P05AtanDown ^ 2)) * q11EdgeS004G016082P05AtanH2)) = N3.frac (8738396475405450516848840835851898930007615549659800764807702902910729252548247399067) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8738396475405450516848840835851898930007615549659800764807702902910729252548247399067 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) = (8738396475405450516848840835851898930007615549659800764807702902910729252548247399067 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G016082P05AtanDown ^ 2)) * q11EdgeS004G016082P05AtanH2)) = q11EdgeS004G016082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P05AtanDown ^ 2) 1 4 q11EdgeS004G016082P05AtanH2 q11EdgeS004G016082P05AtanH1 q11EdgeS004G016082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6641eb4865bac0ac : q11EdgeS004G016082P05AtanH0 = N3.frac (7747731809375956818244273111211101909377858171605314074577506104341401468459224751709551755413078234486573) (((3465 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS004G016082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P05AtanH0_exact : hsum (-q11EdgeS004G016082P05AtanDown ^ 2) 0 6 = q11EdgeS004G016082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G016082P05AtanDown = N3.frac (1218943949) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1218943949 : Int) * (1218943949 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1485824350803714601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanDown) = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G016082P05AtanDown ^ 2) = (q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanDown) := pow_two q11EdgeS004G016082P05AtanDown
  have hBridge8 : (q11EdgeS004G016082P05AtanDown ^ 2) = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G016082P05AtanDown ^ 2)) = N3.frac (-1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G016082P05AtanH0 = N3.frac (7747731809375956818244273111211101909377858171605314074577506104341401468459224751709551755413078234486573) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_6641eb4865bac0ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G016082P05AtanH1 = N3.frac (8738396475405450516848840835851898930007615549659800764807702902910729252548247399067) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_485012cfd6642467
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1485824350803714601 : Int) * (8738396475405450516848840835851898930007615549659800764807702902910729252548247399067 : Int) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (-12983722270134771337264390958557514313643476312746563850956130498137365180032924035188758773040421677267 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G016082P05AtanDown ^ 2)) * q11EdgeS004G016082P05AtanH1) = N3.frac (-12983722270134771337264390958557514313643476312746563850956130498137365180032924035188758773040421677267) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) + (-12983722270134771337264390958557514313643476312746563850956130498137365180032924035188758773040421677267 : Int) * 1) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (7747731809375956818244273111211101909377858171605314074577506104341401468459224751709551755413078234486573 : Int) * 1 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082P05AtanDown ^ 2)) * q11EdgeS004G016082P05AtanH1)) = N3.frac (7747731809375956818244273111211101909377858171605314074577506104341401468459224751709551755413078234486573) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7747731809375956818244273111211101909377858171605314074577506104341401468459224751709551755413078234486573 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) = (7747731809375956818244273111211101909377858171605314074577506104341401468459224751709551755413078234486573 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G016082P05AtanDown ^ 2)) * q11EdgeS004G016082P05AtanH1)) = q11EdgeS004G016082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G016082P05AtanDown ^ 2) 0 5 q11EdgeS004G016082P05AtanH1 q11EdgeS004G016082P05AtanH0 q11EdgeS004G016082P05AtanH1_exact hBridge33
theorem q11EdgeS004G016082P05AtanP0_exact : (q11EdgeS004G016082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G016082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G016082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G016082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b4a1d10566bb1d1f : q11EdgeS004G016082P05AtanP1 = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS004G016082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P05AtanP1_exact : (q11EdgeS004G016082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G016082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G016082P05AtanP1 = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_b4a1d10566bb1d1f
  have hBridge2 : q11EdgeS004G016082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G016082P05AtanDown = N3.frac (1218943949) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1218943949 : Int) * (1218943949 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1485824350803714601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanDown) = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P05AtanDown ^ 2) = (q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanDown) := pow_two q11EdgeS004G016082P05AtanDown
  have hBridge10 : (q11EdgeS004G016082P05AtanDown ^ 2) = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1485824350803714601 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1485824350803714601 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P05AtanP0 * (q11EdgeS004G016082P05AtanDown ^ 2)) = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1485824350803714601 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (1485824350803714601 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P05AtanP0 * (q11EdgeS004G016082P05AtanDown ^ 2)) = q11EdgeS004G016082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P05AtanDown ^ 2) 0 q11EdgeS004G016082P05AtanP0 q11EdgeS004G016082P05AtanP1 q11EdgeS004G016082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9afd2a3c2e2c8930 : q11EdgeS004G016082P05AtanP2 = N3.frac (2207674001441279949878625859860589201) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS004G016082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P05AtanP2_exact : (q11EdgeS004G016082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G016082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G016082P05AtanP2 = N3.frac (2207674001441279949878625859860589201) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_9afd2a3c2e2c8930
  have hBridge2 : q11EdgeS004G016082P05AtanP1 = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_b4a1d10566bb1d1f
  have hBridge3 : q11EdgeS004G016082P05AtanDown = N3.frac (1218943949) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1218943949 : Int) * (1218943949 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1485824350803714601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanDown) = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P05AtanDown ^ 2) = (q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanDown) := pow_two q11EdgeS004G016082P05AtanDown
  have hBridge10 : (q11EdgeS004G016082P05AtanDown ^ 2) = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1485824350803714601 : Int) * (1485824350803714601 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (2207674001441279949878625859860589201 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P05AtanP1 * (q11EdgeS004G016082P05AtanDown ^ 2)) = N3.frac (2207674001441279949878625859860589201) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2207674001441279949878625859860589201 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (2207674001441279949878625859860589201 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P05AtanP1 * (q11EdgeS004G016082P05AtanDown ^ 2)) = q11EdgeS004G016082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P05AtanDown ^ 2) 1 q11EdgeS004G016082P05AtanP1 q11EdgeS004G016082P05AtanP2 q11EdgeS004G016082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_25c000b7922bf0a6 : q11EdgeS004G016082P05AtanP3 = N3.frac (3280215789977728673902893586966550821578979715306623801) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS004G016082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P05AtanP3_exact : (q11EdgeS004G016082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G016082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G016082P05AtanP3 = N3.frac (3280215789977728673902893586966550821578979715306623801) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_25c000b7922bf0a6
  have hBridge2 : q11EdgeS004G016082P05AtanP2 = N3.frac (2207674001441279949878625859860589201) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_9afd2a3c2e2c8930
  have hBridge3 : q11EdgeS004G016082P05AtanDown = N3.frac (1218943949) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1218943949 : Int) * (1218943949 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1485824350803714601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanDown) = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P05AtanDown ^ 2) = (q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanDown) := pow_two q11EdgeS004G016082P05AtanDown
  have hBridge10 : (q11EdgeS004G016082P05AtanDown ^ 2) = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2207674001441279949878625859860589201 : Int) * (1485824350803714601 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (3280215789977728673902893586966550821578979715306623801 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P05AtanP2 * (q11EdgeS004G016082P05AtanDown ^ 2)) = N3.frac (3280215789977728673902893586966550821578979715306623801) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3280215789977728673902893586966550821578979715306623801 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (3280215789977728673902893586966550821578979715306623801 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P05AtanP2 * (q11EdgeS004G016082P05AtanDown ^ 2)) = q11EdgeS004G016082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P05AtanDown ^ 2) 2 q11EdgeS004G016082P05AtanP2 q11EdgeS004G016082P05AtanP3 q11EdgeS004G016082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bf0c625adc006c9d : q11EdgeS004G016082P05AtanP4 = N3.frac (4873824496639752546213978827005867078208833703070221231690111090877818401) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS004G016082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P05AtanP4_exact : (q11EdgeS004G016082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G016082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G016082P05AtanP4 = N3.frac (4873824496639752546213978827005867078208833703070221231690111090877818401) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_bf0c625adc006c9d
  have hBridge2 : q11EdgeS004G016082P05AtanP3 = N3.frac (3280215789977728673902893586966550821578979715306623801) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_25c000b7922bf0a6
  have hBridge3 : q11EdgeS004G016082P05AtanDown = N3.frac (1218943949) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1218943949 : Int) * (1218943949 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1485824350803714601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanDown) = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P05AtanDown ^ 2) = (q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanDown) := pow_two q11EdgeS004G016082P05AtanDown
  have hBridge10 : (q11EdgeS004G016082P05AtanDown ^ 2) = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3280215789977728673902893586966550821578979715306623801 : Int) * (1485824350803714601 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (4873824496639752546213978827005867078208833703070221231690111090877818401 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P05AtanP3 * (q11EdgeS004G016082P05AtanDown ^ 2)) = N3.frac (4873824496639752546213978827005867078208833703070221231690111090877818401) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4873824496639752546213978827005867078208833703070221231690111090877818401 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (4873824496639752546213978827005867078208833703070221231690111090877818401 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P05AtanP3 * (q11EdgeS004G016082P05AtanDown ^ 2)) = q11EdgeS004G016082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P05AtanDown ^ 2) 3 q11EdgeS004G016082P05AtanP3 q11EdgeS004G016082P05AtanP4 q11EdgeS004G016082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_516f34cf2b211998 : q11EdgeS004G016082P05AtanP5 = N3.frac (7241647118651001421800074609968856951235507984544053040270594045240871646134404905910173001) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS004G016082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P05AtanP5_exact : (q11EdgeS004G016082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G016082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G016082P05AtanP5 = N3.frac (7241647118651001421800074609968856951235507984544053040270594045240871646134404905910173001) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_516f34cf2b211998
  have hBridge2 : q11EdgeS004G016082P05AtanP4 = N3.frac (4873824496639752546213978827005867078208833703070221231690111090877818401) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_bf0c625adc006c9d
  have hBridge3 : q11EdgeS004G016082P05AtanDown = N3.frac (1218943949) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1218943949 : Int) * (1218943949 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1485824350803714601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanDown) = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P05AtanDown ^ 2) = (q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanDown) := pow_two q11EdgeS004G016082P05AtanDown
  have hBridge10 : (q11EdgeS004G016082P05AtanDown ^ 2) = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4873824496639752546213978827005867078208833703070221231690111090877818401 : Int) * (1485824350803714601 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (7241647118651001421800074609968856951235507984544053040270594045240871646134404905910173001 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P05AtanP4 * (q11EdgeS004G016082P05AtanDown ^ 2)) = N3.frac (7241647118651001421800074609968856951235507984544053040270594045240871646134404905910173001) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7241647118651001421800074609968856951235507984544053040270594045240871646134404905910173001 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (7241647118651001421800074609968856951235507984544053040270594045240871646134404905910173001 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P05AtanP4 * (q11EdgeS004G016082P05AtanDown ^ 2)) = q11EdgeS004G016082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P05AtanDown ^ 2) 4 q11EdgeS004G016082P05AtanP4 q11EdgeS004G016082P05AtanP5 q11EdgeS004G016082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_39aa5abf8b3cfd03 : q11EdgeS004G016082P05AtanP6 = N3.frac (10759815628819214588944560953280960066733830835043300411755716977567806132154825285925920388924411585339687601) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS004G016082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P05AtanP6_exact : (q11EdgeS004G016082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G016082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G016082P05AtanP6 = N3.frac (10759815628819214588944560953280960066733830835043300411755716977567806132154825285925920388924411585339687601) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_39aa5abf8b3cfd03
  have hBridge2 : q11EdgeS004G016082P05AtanP5 = N3.frac (7241647118651001421800074609968856951235507984544053040270594045240871646134404905910173001) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_516f34cf2b211998
  have hBridge3 : q11EdgeS004G016082P05AtanDown = N3.frac (1218943949) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1218943949 : Int) * (1218943949 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (1485824350803714601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanDown) = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G016082P05AtanDown ^ 2) = (q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanDown) := pow_two q11EdgeS004G016082P05AtanDown
  have hBridge10 : (q11EdgeS004G016082P05AtanDown ^ 2) = N3.frac (1485824350803714601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7241647118651001421800074609968856951235507984544053040270594045240871646134404905910173001 : Int) * (1485824350803714601 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (10759815628819214588944560953280960066733830835043300411755716977567806132154825285925920388924411585339687601 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G016082P05AtanP5 * (q11EdgeS004G016082P05AtanDown ^ 2)) = N3.frac (10759815628819214588944560953280960066733830835043300411755716977567806132154825285925920388924411585339687601) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10759815628819214588944560953280960066733830835043300411755716977567806132154825285925920388924411585339687601 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (10759815628819214588944560953280960066733830835043300411755716977567806132154825285925920388924411585339687601 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G016082P05AtanP5 * (q11EdgeS004G016082P05AtanDown ^ 2)) = q11EdgeS004G016082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G016082P05AtanDown ^ 2) 5 q11EdgeS004G016082P05AtanP5 q11EdgeS004G016082P05AtanP6 q11EdgeS004G016082P05AtanP5_exact hBridge19
def q11EdgeS004G016082P05AtanSeries : QI := ⟨((36236093559185311978123078579206947526655599460357928833635233213660345722830087136492804248432484300857618524656741413683718608559710171 : Rat) / (45045 * 2 ^ 442)), ((36236093559650672652348998785235803259676554451915589096353482168144129924650535447550731121745844881568589681632036370903292021601296421 : Rat) / (45045 * 2 ^ 442))⟩
def q11EdgeS004G016082P05AtanShifted : QI := ⟨((26075752829962223962351627906055014746803674349630957884834507000856211813503958874433799824064848418551983626455403593930881002648248919340851850619627 : Rat) / (4295825958251953125 * 2 ^ 442)), ((5215150566001320842937578116888478395614194147790291741459010135070740119343457762476655456599307502399066654177321545951045880403955443396251806916049 : Rat) / (859165191650390625 * 2 ^ 442))⟩
def q11EdgeS004G016082P05AtanPositive : QI := ⟨((10111760384312356687835736910972668661876258817209027412859146838583726239860338912570824420604333056694424990743526522706321154211249578619350726943279 : Rat) / (859165191650390625 * 2 ^ 442)), ((50558801921606163691758882597257892621409742168577991803594743312846400563820794525625446469785589545254997346435869888604776410853081706153247031448853 : Rat) / (4295825958251953125 * 2 ^ 442))⟩
def q11EdgeS004G016082P05AtanValue : QI := ⟨((1139440991375 : Rat) / 1099511627776), ((1139440991377 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b8d5f6578803e609 : q11EdgeS004G016082P05AtanSeries.lo = N3.frac (36236093559185311978123078579206947526655599460357928833635233213660345722830087136492804248432484300857618524656741413683718608559710171) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G016082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aba2c0e0e2ce7c85 : q11EdgeS004G016082P05AtanSeries.hi = N3.frac (36236093559650672652348998785235803259676554451915589096353482168144129924650535447550731121745844881568589681632036370903292021601296421) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G016082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P05AtanSeries_exact : atser q11EdgeS004G016082P05AtanRatio = q11EdgeS004G016082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G016082P05AtanRatio q11EdgeS004G016082P05AtanDown q11EdgeS004G016082P05AtanUp q11EdgeS004G016082P05AtanH0 q11EdgeS004G016082P05AtanP6 q11EdgeS004G016082P05AtanSeries
    q11EdgeS004G016082P05AtanDown_exact q11EdgeS004G016082P05AtanUp_exact q11EdgeS004G016082P05AtanH0_exact q11EdgeS004G016082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P05AtanDown = N3.frac (1218943949) (17179869184) := rfl
  have hBridge5 : q11EdgeS004G016082P05AtanUp = N3.frac (78012412737) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G016082P05AtanH0 = N3.frac (7747731809375956818244273111211101909377858171605314074577506104341401468459224751709551755413078234486573) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_6641eb4865bac0ac
  have hBridge7 : q11EdgeS004G016082P05AtanP6 = N3.frac (10759815628819214588944560953280960066733830835043300411755716977567806132154825285925920388924411585339687601) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_39aa5abf8b3cfd03
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt10 : (0 : Int) * 17179869184 ≤ (1218943949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1218943949 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G016082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1218943949 : Int) * (7747731809375956818244273111211101909377858171605314074577506104341401468459224751709551755413078234486573 : Int) * (((3465 * 2 ^ 374 : Nat) : Int) : Int) = (9444050807513644029684149512814176734058486572858501207450785797397513950158086364327385517763099709391011280096777 : Int) * 17179869184 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanH0) = N3.frac (9444050807513644029684149512814176734058486572858501207450785797397513950158086364327385517763099709391011280096777) (((3465 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1218943949 : Int) * (10759815628819214588944560953280960066733830835043300411755716977567806132154825285925920388924411585339687601 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (13115612153104811638126494870463497970255839289965648189898839675962846021995218613431595520335138120335309310789276349 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanP6) = N3.frac (13115612153104811638126494870463497970255839289965648189898839675962846021995218613431595520335138120335309310789276349) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (13115612153104811638126494870463497970255839289965648189898839675962846021995218613431595520335138120335309310789276349 : Int) * 1 * (((13 * 2 ^ 442 : Nat) : Int) : Int) = (13115612153104811638126494870463497970255839289965648189898839675962846021995218613431595520335138120335309310789276349 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanP6) / (13 : Rat)) = N3.frac (13115612153104811638126494870463497970255839289965648189898839675962846021995218613431595520335138120335309310789276349) (((13 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((9444050807513644029684149512814176734058486572858501207450785797397513950158086364327385517763099709391011280096777 : Int) * ((13 * 2 ^ 442 : Nat) : Int) - (13115612153104811638126494870463497970255839289965648189898839675962846021995218613431595520335138120335309310789276349 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (36236093559185311978123078579206947526655599460357928833635233213660345722830087136492804248432484300857618524656741413683718608559710171 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanH0) - ((q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanP6) / (13 : Rat))) = N3.frac (36236093559185311978123078579206947526655599460357928833635233213660345722830087136492804248432484300857618524656741413683718608559710171) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((9444050807513644029684149512814176734058486572858501207450785797397513950158086364327385517763099709391011280096777 : Int) * ((13 * 2 ^ 442 : Nat) : Int) + (13115612153104811638126494870463497970255839289965648189898839675962846021995218613431595520335138120335309310789276349 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (36236093559185402869315299595551599743265051772398862706601512675602301721789041559015736675297475381814574447163915337377242378244808741 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanH0) + ((q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanP6) / (13 : Rat))) = N3.frac (36236093559185402869315299595551599743265051772398862706601512675602301721789041559015736675297475381814574447163915337377242378244808741) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((78012412737 : Int) * 17179869184 - (1218943949 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge43 : (q11EdgeS004G016082P05AtanUp - q11EdgeS004G016082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((36236093559185402869315299595551599743265051772398862706601512675602301721789041559015736675297475381814574447163915337377242378244808741 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 442 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (36236093559650672652348998785235803259676554451915589096353482168144129924650535447550731121745844881568589681632036370903292021601296421 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanH0) + ((q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G016082P05AtanUp - q11EdgeS004G016082P05AtanDown)) = N3.frac (36236093559650672652348998785235803259676554451915589096353482168144129924650535447550731121745844881568589681632036370903292021601296421) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G016082P05AtanSeries.lo = N3.frac (36236093559185311978123078579206947526655599460357928833635233213660345722830087136492804248432484300857618524656741413683718608559710171) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_b8d5f6578803e609
  have hBridge52 : q11EdgeS004G016082P05AtanSeries.hi = N3.frac (36236093559650672652348998785235803259676554451915589096353482168144129924650535447550731121745844881568589681632036370903292021601296421) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_aba2c0e0e2ce7c85
  have hInt53 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (36236093559185311978123078579206947526655599460357928833635233213660345722830087136492804248432484300857618524656741413683718608559710171 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (36236093559185311978123078579206947526655599460357928833635233213660345722830087136492804248432484300857618524656741413683718608559710171 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanH0) - ((q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanP6) / (13 : Rat))) = q11EdgeS004G016082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (36236093559650672652348998785235803259676554451915589096353482168144129924650535447550731121745844881568589681632036370903292021601296421 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (36236093559650672652348998785235803259676554451915589096353482168144129924650535447550731121745844881568589681632036370903292021601296421 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanH0) + ((q11EdgeS004G016082P05AtanDown * q11EdgeS004G016082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G016082P05AtanUp - q11EdgeS004G016082P05AtanDown)) = q11EdgeS004G016082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_112a3ca7e6dcf08e : q11EdgeS004G016082P05AtanShifted.lo = N3.frac (26075752829962223962351627906055014746803674349630957884834507000856211813503958874433799824064848418551983626455403593930881002648248919340851850619627) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G016082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fa2f71ec6348fb9b : q11EdgeS004G016082P05AtanShifted.hi = N3.frac (5215150566001320842937578116888478395614194147790291741459010135070740119343457762476655456599307502399066654177321545951045880403955443396251806916049) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G016082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P05AtanShifted_exact : atanS q11EdgeS004G016082P05AtanReduced = q11EdgeS004G016082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G016082P05AtanReduced q11EdgeS004G016082P05AtanRatio q11EdgeS004G016082P05AtanIndex q11EdgeS004G016082P05AtanSeries q11EdgeS004G016082P05AtanShifted
    q11EdgeS004G016082P05AtanIndex_exact q11EdgeS004G016082P05AtanRatio_exact q11EdgeS004G016082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G016082P05AtanSeries.lo = N3.frac (36236093559185311978123078579206947526655599460357928833635233213660345722830087136492804248432484300857618524656741413683718608559710171) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_b8d5f6578803e609
  have hBridge9 : q11EdgeS004G016082P05AtanSeries.hi = N3.frac (36236093559650672652348998785235803259676554451915589096353482168144129924650535447550731121745844881568589681632036370903292021601296421) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_aba2c0e0e2ce7c85
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) + (36236093559185311978123078579206947526655599460357928833635233213660345722830087136492804248432484300857618524656741413683718608559710171 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) = (26075752829962223962351627906055014746803674349630957884834507000856211813503958874433799824064848418551983626455403593930881002648248919340851850619627 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G016082P05AtanSeries.lo) = N3.frac (26075752829962223962351627906055014746803674349630957884834507000856211813503958874433799824064848418551983626455403593930881002648248919340851850619627) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) + (36236093559650672652348998785235803259676554451915589096353482168144129924650535447550731121745844881568589681632036370903292021601296421 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) = (5215150566001320842937578116888478395614194147790291741459010135070740119343457762476655456599307502399066654177321545951045880403955443396251806916049 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G016082P05AtanSeries.hi) = N3.frac (5215150566001320842937578116888478395614194147790291741459010135070740119343457762476655456599307502399066654177321545951045880403955443396251806916049) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G016082P05AtanShifted.lo = N3.frac (26075752829962223962351627906055014746803674349630957884834507000856211813503958874433799824064848418551983626455403593930881002648248919340851850619627) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_112a3ca7e6dcf08e
  have hBridge21 : q11EdgeS004G016082P05AtanShifted.hi = N3.frac (5215150566001320842937578116888478395614194147790291741459010135070740119343457762476655456599307502399066654177321545951045880403955443396251806916049) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_fa2f71ec6348fb9b
  have hInt22 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (26075752829962223962351627906055014746803674349630957884834507000856211813503958874433799824064848418551983626455403593930881002648248919340851850619627 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) = (26075752829962223962351627906055014746803674349630957884834507000856211813503958874433799824064848418551983626455403593930881002648248919340851850619627 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G016082P05AtanSeries.lo) = q11EdgeS004G016082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (5215150566001320842937578116888478395614194147790291741459010135070740119343457762476655456599307502399066654177321545951045880403955443396251806916049 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) = (5215150566001320842937578116888478395614194147790291741459010135070740119343457762476655456599307502399066654177321545951045880403955443396251806916049 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G016082P05AtanSeries.hi) = q11EdgeS004G016082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G016082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_20f12b31508ce9c5 : q11EdgeS004G016082P05AtanPositive.lo = N3.frac (10111760384312356687835736910972668661876258817209027412859146838583726239860338912570824420604333056694424990743526522706321154211249578619350726943279) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G016082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c405b6aa09e810f6 : q11EdgeS004G016082P05AtanPositive.hi = N3.frac (50558801921606163691758882597257892621409742168577991803594743312846400563820794525625446469785589545254997346435869888604776410853081706153247031448853) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS004G016082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G016082P05AtanPositive_exact : atanP q11EdgeS004G016082P05AtanMagnitude = q11EdgeS004G016082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G016082P05AtanMagnitude q11EdgeS004G016082P05AtanReduced q11EdgeS004G016082P05AtanShifted q11EdgeS004G016082P05AtanPositive
    q11EdgeS004G016082P05AtanReduced_exact q11EdgeS004G016082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P05AtanMagnitude = N3.frac (26657004968478889) (15779665429687500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15779665429687500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15779665429687499 rfl
  have hInt7 : (1 : Int) * 15779665429687500 < (26657004968478889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10877339538791388 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G016082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G016082P05AtanShifted.lo = N3.frac (26075752829962223962351627906055014746803674349630957884834507000856211813503958874433799824064848418551983626455403593930881002648248919340851850619627) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_112a3ca7e6dcf08e
  have hBridge24 : q11EdgeS004G016082P05AtanShifted.hi = N3.frac (5215150566001320842937578116888478395614194147790291741459010135070740119343457762476655456599307502399066654177321545951045880403955443396251806916049) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_fa2f71ec6348fb9b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) - (5215150566001320842937578116888478395614194147790291741459010135070740119343457762476655456599307502399066654177321545951045880403955443396251806916049 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) = (10111760384312356687835736910972668661876258817209027412859146838583726239860338912570824420604333056694424990743526522706321154211249578619350726943279 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082P05AtanShifted.hi) = N3.frac (10111760384312356687835736910972668661876258817209027412859146838583726239860338912570824420604333056694424990743526522706321154211249578619350726943279) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) - (26075752829962223962351627906055014746803674349630957884834507000856211813503958874433799824064848418551983626455403593930881002648248919340851850619627 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) = (50558801921606163691758882597257892621409742168577991803594743312846400563820794525625446469785589545254997346435869888604776410853081706153247031448853 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082P05AtanShifted.lo) = N3.frac (50558801921606163691758882597257892621409742168577991803594743312846400563820794525625446469785589545254997346435869888604776410853081706153247031448853) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G016082P05AtanPositive.lo = N3.frac (10111760384312356687835736910972668661876258817209027412859146838583726239860338912570824420604333056694424990743526522706321154211249578619350726943279) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_20f12b31508ce9c5
  have hBridge46 : q11EdgeS004G016082P05AtanPositive.hi = N3.frac (50558801921606163691758882597257892621409742168577991803594743312846400563820794525625446469785589545254997346435869888604776410853081706153247031448853) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_c405b6aa09e810f6
  have hInt47 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (10111760384312356687835736910972668661876258817209027412859146838583726239860338912570824420604333056694424990743526522706321154211249578619350726943279 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) = (10111760384312356687835736910972668661876258817209027412859146838583726239860338912570824420604333056694424990743526522706321154211249578619350726943279 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G016082P05AtanShifted.hi) = q11EdgeS004G016082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (50558801921606163691758882597257892621409742168577991803594743312846400563820794525625446469785589545254997346435869888604776410853081706153247031448853 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) = (50558801921606163691758882597257892621409742168577991803594743312846400563820794525625446469785589545254997346435869888604776410853081706153247031448853 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G016082P05AtanShifted.lo) = q11EdgeS004G016082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G016082P05AtanValue_exact : atanI q11EdgeS004G016082P05AtanArgument = q11EdgeS004G016082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G016082P05AtanArgument q11EdgeS004G016082P05AtanMagnitude q11EdgeS004G016082P05AtanPositive q11EdgeS004G016082P05AtanValue
    q11EdgeS004G016082P05AtanMagnitude_exact q11EdgeS004G016082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P05AtanArgument = N3.frac (26657004968478889) (15779665429687500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15779665429687500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15779665429687499 rfl
  have hInt7 : (0 : Int) * 15779665429687500 ≤ (26657004968478889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26657004968478889 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G016082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G016082P05AtanPositive.lo = N3.frac (10111760384312356687835736910972668661876258817209027412859146838583726239860338912570824420604333056694424990743526522706321154211249578619350726943279) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_20f12b31508ce9c5
  have hBridge10 : q11EdgeS004G016082P05AtanPositive.hi = N3.frac (50558801921606163691758882597257892621409742168577991803594743312846400563820794525625446469785589545254997346435869888604776410853081706153247031448853) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_c405b6aa09e810f6
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1139440991375 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) ≤ (10111760384312356687835736910972668661876258817209027412859146838583726239860338912570824420604333056694424990743526522706321154211249578619350726943279 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6004703764660993462268699874854171408175411656250971071253223698793356866748391483297383078675458142399854597031400942851890243556404473653594112917504 rfl
  have hInt13 : (10111760384312356687835736910972668661876258817209027412859146838583726239860338912570824420604333056694424990743526522706321154211249578619350726943279 : Int) * 1099511627776 < ((1139440991375 : Int)+1) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3752710795625889768177367853639985265363206160960252180977577294080519446541015250283526852805867427553035019980819673791558267317195526346405887082495 rfl
  have hBridge14 : (rdn q11EdgeS004G016082P05AtanPositive.lo) = N3.frac (1139440991375) 1099511627776 := root129_rdn_cert (1139440991375 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1139440991377 : Int)-1) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) < (50558801921606163691758882597257892621409742168577991803594743312846400563820794525625446469785589545254997346435869888604776410853081706153247031448853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30033049777434124736792731630099961317989076602008373730763007056698102276454778304477164322435835256755820537196421299470320388115958856168225718140927 rfl
  have hInt17 : (50558801921606163691758882597257892621409742168577991803594743312846400563820794525625446469785589545254997346435869888604776410853081706153247031448853 : Int) * 1099511627776 ≤ (1139440991377 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18754023024000291415437607012370822049704012484047742530390997907671279289992255363427385334970792593008627547864681783746922166252041143831774281859072 rfl
  have hBridge18 : (rup q11EdgeS004G016082P05AtanPositive.hi) = N3.frac (1139440991377) 1099511627776 := root129_rup_cert (1139440991377 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G016082P05AtanValue.lo = N3.frac (1139440991375) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G016082P05AtanValue.hi = N3.frac (1139440991377) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1139440991375 : Int) * 1099511627776 = (1139440991375 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G016082P05AtanPositive.lo) = q11EdgeS004G016082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1139440991377 : Int) * 1099511627776 = (1139440991377 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G016082P05AtanPositive.hi) = q11EdgeS004G016082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G016082P05 : EV := ⟨⟨((-32988799783 : Rat) / 1099511627776), ((-8247199945 : Rat) / 274877906944)⟩, ⟨((796665312175 : Rat) / 2199023255552), ((796665312177 : Rat) / 2199023255552)⟩, ⟨((1139440991375 : Rat) / 1099511627776), ((1139440991377 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G016082P05AtU_exact : edge q11EdgeS004G016082P05U q11EdgeS004G016082Y = q11EdgeS004G016082P05 := by
  refine q11Edge082_exact q11EdgeS004G016082P05U q11EdgeS004G016082Y q11EdgeS004G016082P05LogArgument q11EdgeS004G016082P05AtanArgument q11EdgeS004G016082P05LogValue q11EdgeS004G016082P05AtanValue q11EdgeS004G016082P05
    q11EdgeS004G016082P05LogArgument_exact q11EdgeS004G016082P05AtanArgument_exact q11EdgeS004G016082P05LogValue_exact q11EdgeS004G016082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G016082P05U = N3.frac (26657004968478889) (21562885464305000) := rfl
  have hBridge5 : q11EdgeS004G016082Y = N3.frac (6311866171875) (8625154185722) := rfl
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
  have hInt17 : 0 < (21562885464305000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21562885464304999 rfl
  have hInt18 : (0 : Int) * 21562885464305000 ≤ (26657004968478889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26657004968478889 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G016082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (8625154185722 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8625154185721 rfl
  have hInt22 : (0 : Int) * 8625154185722 ≤ (6311866171875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6311866171875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G016082P05LogValue.lo = N3.frac (796665312175) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G016082P05LogValue.hi = N3.frac (796665312177) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (796665312175 : Int) * (2199023255552 : Int) = (796665312175 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P05LogValue.lo) = N3.frac (796665312175) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (796665312177 : Int) * (2199023255552 : Int) = (796665312177 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P05LogValue.hi) = N3.frac (796665312177) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G016082P05AtanValue.lo = N3.frac (1139440991375) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G016082P05AtanValue.hi = N3.frac (1139440991377) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((796665312175 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1402357943377 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1402357943377) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (47417286592810880189071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (26657004968478889 : Int) * (-1402357943377 : Int) * (47417286592810880189071360000 : Int) = (-37382662664186525490081868153 : Int) * 21562885464305000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P05LogValue.lo) - (1 : Rat))) = N3.frac (-37382662664186525490081868153) (47417286592810880189071360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6311866171875 : Int) * (1139440991375 : Int) * (9483457318562176037814272 : Int) = (7191999048307576142578125 : Int) * 8625154185722 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G016082Y * q11EdgeS004G016082P05AtanValue.lo) = N3.frac (7191999048307576142578125) (9483457318562176037814272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (47417286592810880189071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (47417286592810880189071360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-37382662664186525490081868153 : Int) * 9483457318562176037814272 + (7191999048307576142578125 : Int) * 47417286592810880189071360000) * (47417286592810880189071360000 : Int) = (-1422667422648644777191243153 : Int) * 47417286592810880189071360000 * 9483457318562176037814272 := rfl
  have hBridge57 : ((q11EdgeS004G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P05AtanValue.lo)) = N3.frac (-1422667422648644777191243153) (47417286592810880189071360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((796665312177 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1402357943375 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1402357943375) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (21562885464305000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (379338292742487041512570880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (26657004968478889 : Int) * (-1402357943375 : Int) * (379338292742487041512570880 : Int) = (-299061301313065691841159283 : Int) * 21562885464305000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P05LogValue.hi) - (1 : Rat))) = N3.frac (-299061301313065691841159283) (379338292742487041512570880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8625154185722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6311866171875 : Int) * (1139440991377 : Int) * (9483457318562176037814272 : Int) = (7191999048320199874921875 : Int) * 8625154185722 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G016082Y * q11EdgeS004G016082P05AtanValue.hi) = N3.frac (7191999048320199874921875) (9483457318562176037814272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (379338292742487041512570880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9483457318562176037814272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (379338292742487041512570880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-299061301313065691841159283 : Int) * 9483457318562176037814272 + (7191999048320199874921875 : Int) * 379338292742487041512570880) * (379338292742487041512570880 : Int) = (-11381339380257696844284283 : Int) * 379338292742487041512570880 * 9483457318562176037814272 := rfl
  have hBridge77 : ((q11EdgeS004G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P05AtanValue.hi)) = N3.frac (-11381339380257696844284283) (379338292742487041512570880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (47417286592810880189071360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-32988799783 : Int) * 47417286592810880189071360000 ≤ (-1422667422648644777191243153 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3070385451331683331470262272 rfl
  have hInt80 : (-1422667422648644777191243153 : Int) * 1099511627776 < ((-32988799783 : Int)+1) * 47417286592810880189071360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44346901141479196857601097727 rfl
  have hBridge81 : (rdn ((q11EdgeS004G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P05AtanValue.lo))) = N3.frac (-32988799783) 1099511627776 := root129_rdn_cert (-32988799783 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (379338292742487041512570880 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-32988799780 : Int)-1) * 379338292742487041512570880 < (-11381339380257696844284283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 290039108833485751867932671 rfl
  have hInt84 : (-11381339380257696844284283 : Int) * 1099511627776 ≤ (-32988799780 : Int) * 379338292742487041512570880 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89299183909001289644638208 rfl
  have hBridge85 : (rup ((q11EdgeS004G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P05AtanValue.hi))) = N3.frac (-32988799780) 1099511627776 := root129_rup_cert (-32988799780 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G016082P05.g.lo = N3.frac (-32988799783) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-32988799783 : Int) * 1099511627776 = (-32988799783 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P05AtanValue.lo))) = q11EdgeS004G016082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G016082P05.g.hi = N3.frac (-8247199945) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-32988799780 : Int) * 274877906944 = (-8247199945 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G016082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G016082Y * q11EdgeS004G016082P05AtanValue.hi))) = q11EdgeS004G016082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G016082P05.l.lo = N3.frac (796665312175) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (796665312175 : Int) * 2199023255552 = (796665312175 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P05LogValue.lo) = q11EdgeS004G016082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G016082P05.l.hi = N3.frac (796665312177) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (796665312177 : Int) * 2199023255552 = (796665312177 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G016082P05LogValue.hi) = q11EdgeS004G016082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G016082P05.a.lo = N3.frac (1139440991375) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1139440991375 : Int) * 1099511627776 = (1139440991375 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G016082P05AtanValue.lo = q11EdgeS004G016082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G016082P05.a.hi = N3.frac (1139440991377) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1139440991377 : Int) * 1099511627776 = (1139440991377 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G016082P05AtanValue.hi = q11EdgeS004G016082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G016082P05_exact : edge (q11EdgeS004G016082X - pinnedEdge 5) q11EdgeS004G016082Y = q11EdgeS004G016082P05 := by
  rw [q11EdgeS004G016082P05U_exact]
  exact q11EdgeS004G016082P05AtU_exact

end Li2Lean.P0.Q11Data
end
